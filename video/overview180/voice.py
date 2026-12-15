"""Offline narration. Each spoken cue has its own model-derived duration."""
import sys, math, json, argparse, re, hashlib
from pathlib import Path
import numpy as np
import soundfile as sf
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parent))
from narrate import Kokoro, sha, voiced, RATE, WEIGHTS
from pronounce import phonemize, EspeakWrapper, espeakng_loader, DEFAULT_VOCAB
OUT=ROOT/'build'/'voice'
OUT.mkdir(exist_ok=True,parents=True)
STYLES=[{'af_heart':.65,'af_sarah':.35},{'am_michael':.62,'am_fenrir':.23,'am_eric':.15}]
STYLE=0
SPEED=1.0

def put(path,text):
    path.write_text(text.rstrip()+'\n',encoding='utf8',newline='\n')

def read_script():
    result=[]
    for b in (ROOT/'cues.txt').read_text('utf8').strip().split('\n\n'):
        header,*lines=b.splitlines()
        t,title=header.split(' | ')
        result.append((int(t),title,lines))
    assert [r[0] for r in result]==[0,16,43,70,102,140,160,174]
    return result

def ipa(lines):
    EspeakWrapper.set_library(espeakng_loader.get_library_path())
    EspeakWrapper.set_data_path(espeakng_loader.get_data_path())
    spoken=[s.replace('exponent p ', 'exponent pee ').replace('3.3%', 'three point three percent').replace('25%', 'twenty five percent')
              .replace('B to C','Bee to See').replace('of B.', 'of Bee.') for s in lines]
    assert not any(re.search('[0-9%]',x) for x in spoken)
    sounds=phonemize(spoken,language='en-us',preserve_punctuation=True,with_stress=True,strip=True)
    output={}
    for text,p in zip(lines,sounds,strict=True):
        if 'can close' in text:p=p.replace('klˈoʊs','klˈoʊz')
        output[text]=''.join(c for c in p if c in DEFAULT_VOCAB).strip()
    return output

def generate(voice_id,lines,readings,models):
    files=[models/f for f in WEIGHTS]
    for file in files:assert sha(file)==WEIGHTS[file.name],file
    k=Kokoro(*map(str,files))
    style=STYLES[voice_id]
    blend=sum(w*k.get_voice_style(v) for v,w in style.items())
    for line in lines:
        p=readings[line]
        key=hashlib.sha256(str((p,style,SPEED,WEIGHTS)).encode()).hexdigest()[:24]
        path=OUT/(key+'.npy')
        if not path.exists():
            x,rate=k.create(p,voice=blend,lang='en-us',speed=SPEED,is_phonemes=True,trim=False)
            assert rate==RATE and np.isfinite(x).all()
            np.save(path,x,allow_pickle=False)
        y=voiced(np.load(path,allow_pickle=False))
        y*=min(.83/abs(y).max(),.083/np.sqrt(np.mean(y*y)))
        print(round(len(y)/RATE,2),line,flush=True)
        yield y

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--models',type=Path,default=Path(sys.executable).resolve().parents[1])
    p.add_argument('--audition',action='store_true')
    p.add_argument('--score',action='store_true')
    args=p.parse_args()
    blocks=read_script()
    lines=[t for _,_,rows in blocks for t in rows]
    score=ROOT/'phonemes.json'
    if args.score or args.audition:
        readings=ipa(lines)
        if args.score:put(score,json.dumps(readings,ensure_ascii=False,indent=2))
    else:readings=json.loads(score.read_text('utf8'))
    assert set(readings)==set(lines)
    if args.audition:
        for v in range(len(STYLES)):
            voices=list(generate(v,[lines[0],lines[1]],readings,args.models))
            sf.write(OUT/f'trial{v}.wav',np.concatenate([voices[0],np.zeros(6400),voices[1]]),RATE)
        return
    samples=list(generate(STYLE,lines,readings,args.models))
    assemble(blocks,samples)

def assemble(blocks,samples):
    track=np.zeros(200*RATE,dtype=np.float32)
    cues=[]; n=0; bad=[]
    for j,(sec,title,lines) in enumerate(blocks):
        end=blocks[j+1][0] if j+1<len(blocks) else 200
        audio=samples[n:n+len(lines)]
        n+=len(lines)
        frames=[max(math.ceil(len(y)/1000)+5, math.ceil(len(line)*24/19)+2) for line,y in zip(lines,audio)]
        slack=(end-sec)*24-sum(frames)
        print('ACT',j,'seconds',end-sec,'speech',round(sum(map(len,audio))/RATE,2),'spare frames',slack)
        if slack<0:bad.append(j);continue
        head=sec*24
        for i,(line,y,f) in enumerate(zip(lines,audio,frames)):
            dur=f+round((i+1)*slack/len(lines))-round(i*slack/len(lines))
            a=head*1000+round((dur*1000-len(y))*.33)
            b=a+len(y)
            track[a:b]=y
            cues.append(dict(text=line,shot=j,part=i,frame=head,end=head+dur,in_sample=a,out_sample=b))
            head+=dur
        assert head==end*24
    if bad:raise ValueError(('Tight shots',bad))
    def time(f,sep='.'):
        return '00:%02d:%02d%s%03d'%(f//1440,f//24%60,sep,round(f%24*1000/24))
    def wrap(line):
        if len(line)<=45:return line
        spaces=[i for i,c in enumerate(line) if c==' ']
        split=min(spaces,key=lambda i:abs(i-len(line)/2)-(6 if line[i-1] in ',.?' else 0))
        return line[:split]+'\n'+line[split+1:]
    for ext in ['vtt','srt']:
        vtt=ext=='vtt'
        tc=lambda i:time(i,'.' if vtt else ',')
        rows=[f"{i+1}\n{tc(c['frame']+1)} --> {tc(c['end']-1)}\n{wrap(c['text'])}" for i,c in enumerate(cues)]
        put(ROOT/('English.'+ext),('WEBVTT\n\n' if vtt else '')+'\n\n'.join(rows))
    doc=['# When Can Markets Crash Without News?']
    for sec,title,lines in blocks:
        doc.extend(['## '+time(sec*24)[3:8]+'  '+title,' '.join(lines)])
    put(ROOT/'Narration.md','\n\n'.join(doc))
    sf.write(ROOT/'voice.flac',track,RATE,subtype='PCM_24')
    data=dict(fps=24,frames=4800,rate=RATE,style=STYLES[STYLE],speed=SPEED,voice_sha=sha(ROOT/'voice.flac'),
              chapters=[dict(start=t,title=title) for t,title,_ in blocks],cues=cues)
    put(ROOT/'timing.json',json.dumps(data,indent=2,ensure_ascii=False))

if __name__=='__main__':main()
