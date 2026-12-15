"""Produce a local UK reading at normal speed. Cut picture to the measured speech."""
import sys, json, argparse, textwrap, re, math, hashlib
from pathlib import Path
import numpy as np
import soundfile as sf
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from narrate import Kokoro, voiced, STYLE, RATE, WEIGHTS, sha
CACHE=HERE.parents[1]/'build'/'series'
CACHE.mkdir(exist_ok=True,parents=True)
def load(p):
    return json.loads(p.read_text(encoding='utf8'))
def write(p,v):
    p.write_text(json.dumps(v,ensure_ascii=False,indent=2)+'\n',encoding='utf8',newline='\n')
def score():
    from pronounce import EspeakWrapper,espeakng_loader,phonemize,DEFAULT_VOCAB
    EspeakWrapper.set_data_path(espeakng_loader.get_data_path())
    EspeakWrapper.set_library(espeakng_loader.get_library_path())
    lines=[s for ep in load(HERE/'script.json') for scene in ep for s in scene]
    def spoken(s):
        for token,value in [('exponent p ', 'exponent pee '),('of B to buy C.', 'of Bee to buy See.'),('3.3%','three point three percent'),('3.77','three point seven seven'),
            ('0.9','zero point nine'),('1.18','one point one eight'),('56.25%','fifty six and a quarter percent'),('25%','twenty five percent'),
            ('75%','seventy five percent'),
            ('Obizhaeva','Obee zhayeva'),('Gennotte','Zhenott'),('B’s',"Bee's"),('Asset A is','Asset Ay is')]:
            s=s.replace(token,value)
        assert not re.search('[0-9%]',s),s
        return s
    readings=[spoken(s) for s in lines]
    phon=phonemize(readings,language='en-gb',preserve_punctuation=True,with_stress=True,strip=True)
    out={}
    for s,p in zip(lines,phon,strict=True):
        if 'can close' in s:p=p.replace('klˈəʊs','klˈəʊz')
        elif 'close' in s:p=p.replace('klˈəʊz','klˈəʊs')
        p=p.replace('ˈasɛt ˈaɪ','ˈasɛt ˈeɪ')
        out[s]=''.join(c for c in p if c in DEFAULT_VOCAB).strip()
    write(HERE/'phonemes.json',out)
    print(len(out),'UK readings')
def timecode(f):
    seconds,ms=divmod(round(f*1000/24),1000)
    return f'00:{seconds//60:02}:{seconds%60:02}.{ms:03}'
def wrap(line):
    if len(line)<=48:return line
    opts=[s for s,c in enumerate(line) if c==' ']
    n=min(opts,key=lambda n:abs(len(line)/2-n))
    return line[:n]+'\n'+line[n+1:]
def render(i,k,style):
    e=f'{i:02d}'
    out=HERE/e
    out.mkdir(exist_ok=True)
    ipa=load(HERE/'phonemes.json')
    units=[]
    for j,scene in enumerate(load(HERE/'script.json')[i]):
        for m,line in enumerate(scene):
            key=hashlib.sha256((ipa[line]+str(STYLE)+str(WEIGHTS)).encode()).hexdigest()[:20]
            path=CACHE/(key+'.npy')
            if not path.exists():
                x,sr=k.create(ipa[line],voice=style,speed=1.,lang='en-gb',is_phonemes=True,trim=False)
                assert sr==RATE and np.isfinite(x).all()
                np.save(path,x,allow_pickle=False)
            x=voiced(np.load(path,allow_pickle=False))
            x*=min(.85/max(abs(x)),.086/np.sqrt(np.mean(x*x)))
            f=math.ceil(max(len(x)/1000+8,24*len(line)/17+4,49))
            units.append([j,m,line,x,f+(6 if m==len(scene)-1 else 0)])
    # Distribute reading pauses. Never time-warp or cut an utterance.
    total=sum(u[-1] for u in units)
    target=max(total,24*60)
    extra=target-total
    end=0
    cues=[]
    chunks=[]
    audio=np.zeros(target*1000,dtype=np.float32)
    for n,(scene,m,line,x,dur) in enumerate(units):
        f=dur+round(extra*(n+1)/len(units))-round(extra*n/len(units))
        if not m:chunks.append(end)
        start=end
        end+=f
        pos=start*1000+min(10000,round((f*1000-len(x))*.29))
        audio[pos:pos+len(x)]=x
        cues.append(dict(scene=scene,text=line,frame=start,end=end,begin_sample=pos,end_sample=pos+len(x)))
        print(e,scene,round(len(x)/RATE,2),line)
    assert end==target
    lines=['{}\n{} --> {}\n{}\n'.format(n+1,timecode(c['frame']+2),timecode(c['end']-2),wrap(c['text'])) for n,c in enumerate(cues)]
    srt='\n'.join(lines)
    (out/'English.srt').write_text(re.sub(r'(\d\d)\.(\d\d\d)',r'\1,\2',srt),encoding='utf8',newline='\n')
    (out/'English.vtt').write_text('WEBVTT\n\n'+srt,encoding='utf8',newline='\n')
    voice=CACHE/(e+'.flac')
    sf.write(voice,audio,RATE,subtype='PCM_24')
    write(out/'timing.json',dict(starts=chunks,frames=end,cues=cues,master_sha256=sha(voice)))
    print('EP'+e,round(end/24,3),'s',end,'frames',chunks)
    assert 1200<=end<=1680
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--score',action='store_true')
    p.add_argument('--episode',type=int)
    p.add_argument('--all',action='store_true')
    p.add_argument('--models',type=Path,default=Path(sys.executable).resolve().parents[1])
    a=p.parse_args()
    if a.score:score()
    if a.all or a.episode is not None:
        files=[a.models/name for name in WEIGHTS]
        for file in files:assert sha(file)==WEIGHTS[file.name]
        k=Kokoro(*map(str,files))
        style=sum(k.get_voice_style(name)*v for name,v in STYLE.items())
        for i in (range(9) if a.all else [a.episode]):render(i,k,style)
