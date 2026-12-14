"""Local, cue-synchronous English narration. See README.md for the voice assets."""
import argparse, hashlib, json, sys
from pathlib import Path
import numpy as np
import soundfile as sf
from kokoro_onnx import Kokoro

ROOT=Path(__file__).resolve().parent
CACHE=ROOT/"build"/"speech"
RATE=24000
STYLE={"bm_george":0.72,"bm_lewis":0.28}
WEIGHTS={"kokoro-v1.0.onnx":"7d5df8ecf7d4b1878015a32686053fd0eebe2bc377234608764cc0ef3636a6c5",
         "voices-v1.0.bin":"bca610b8308e8d99f32e6fe4197e7ec01679264efed0cac9140fe9c29f1fbf7d"}
def read(name):
    return json.loads((ROOT/name).read_text(encoding="utf8"))

def sha(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f,"sha256").hexdigest()

def voiced(x):
    # Preserve unvoiced consonants and short breaths at either end.
    activity=np.flatnonzero(np.abs(x)>.002)
    assert activity.size>0
    a=max(0,activity[0]-int(.048*RATE))
    b=min(len(x),activity[-1]+int(.085*RATE))
    y=x[a:b].copy()
    ramp=np.sin(np.linspace(0,np.pi/2,int(.006*RATE)))**2
    y[:len(ramp)]*=ramp
    y[-len(ramp):]*=ramp[::-1]
    return y

def main(home,trial):
    CACHE.mkdir(parents=True,exist_ok=True)
    files=[home/k for k in WEIGHTS]
    for p in files:
        if sha(p)!=WEIGHTS[p.name]:raise ValueError(p)
    k=Kokoro(*map(str,files))
    voice=sum(k.get_voice_style(s)*v for s,v in STYLE.items())
    score=read("pronunciation.json")
    timeline=read("timing.json")
    rows=[(line,*times) for ch in timeline for line,times in zip(ch["lines"],ch["cues"],strict=True)]
    assert len(rows)==len(score)
    mix=np.zeros(round(RATE*timeline[-1]["end"]/24),dtype=np.float32)
    report=[]
    too_long=[]
    for n,((line,a,b),pron) in enumerate(zip(rows,score,strict=True),1):
        if trial and n not in (4,12,18,28,33,36):continue
        assert line==pron["caption"],(n,line)
        ipa=pron["ipa"]
        def speak(speed):
            key=hashlib.sha256(json.dumps([ipa,speed,STYLE,WEIGHTS]).encode()).hexdigest()[:16]
            file=CACHE/f"{n:02d}-{key}.npy"
            if not file.exists():
                x,sr=k.create(ipa,voice=voice,speed=speed,lang="en-gb",is_phonemes=True,trim=False)
                assert sr==RATE and np.isfinite(x).all()
                np.save(file,x,allow_pickle=False)
            return voiced(np.load(file,allow_pickle=False))
        # Fit speech to the existing figures without cutting or stretching the waveform.
        speed=1.0
        x=speak(speed)
        slot=b-a
        if len(x)/RATE < slot*.70:
            speed=.945
            x=speak(speed)
        for _ in range(4):
            if len(x)/RATE<=slot-.14:break
            speed=round(min(1.19,speed*len(x)/RATE/(slot-.23)),3)
            x=speak(speed)
        dur=len(x)/RATE
        print(n,"%.3f s in %.3f, %.3fx"%(dur,slot,speed),flush=True)
        if dur>slot-.045:
            too_long.append(f"Shorten cue {n} by {dur-slot+.14:.2f}s")
            continue
        # Match speech levels per line. Leave headroom for AAC encoding.
        rms=float(np.sqrt(np.mean(x**2)))
        gain=min(0.85/float(np.max(np.abs(x))),.089/rms)
        x*=gain
        pos=round((a+min(.24,(slot-dur)*.32))*RATE)
        end=pos+len(x)
        assert end<=round(b*RATE)
        mix[pos:end]=x
        report.append(dict(cue=n,start_sample=pos,end_sample=end,seconds=round(dur,4),
                           speed=speed,gain_db=round(20*np.log10(gain),3)))
        if trial:sf.write(CACHE/f"test{n}.wav",x,RATE)
    if too_long:raise ValueError(", ".join(too_long))
    if trial:return
    master=ROOT/"voice.flac"
    sf.write(master,mix,RATE,subtype="PCM_24")
    doc=dict(engine="Kokoro ONNX",language="en-GB",style=STYLE,weights_sha256=WEIGHTS,
             master_sha256=sha(master),pronunciation_sha256=sha(ROOT/"pronunciation.json"),
             timing_sha256=sha(ROOT/"timing.json"),sample_rate=RATE,samples=len(mix),cues=report)
    (ROOT/"speech.json").write_text(json.dumps(doc,indent=2)+"\n",encoding="utf8",newline="\n")
    print(len(report),"cues,",sum(r["seconds"] for r in report),"spoken seconds",sha(master))

if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--models",type=Path,default=Path(sys.executable).resolve().parents[1])
    cli.add_argument("--sample",action="store_true")
    opt=cli.parse_args()
    main(opt.models,opt.sample)
