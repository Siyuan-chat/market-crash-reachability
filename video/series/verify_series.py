"""Inspect shipped media and provenance. --seal is for the producer after an encode."""
from pathlib import Path
import argparse, hashlib, json, math, re
import av
import numpy as np
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
B=ROOT/'build/series'
SITE='https://siyuan-chat.github.io/market-crash-reachability/'
PAPER='https://github.com/Siyuan-chat/market-crash-reachability/blob/main/paper/'
def read(p):
    return json.loads(p.read_text(encoding='utf8'))
def write(p,v):
    p.write_text(json.dumps(v,indent=2,ensure_ascii=False)+'\n',encoding='utf8',newline='\n')
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
def stamp(frame):
    s,ms=divmod(round(frame*1000/24),1000)
    return f'00:{s//60:02d}:{s%60:02d}.{ms:03d}'
def transcript(ep,t,refs,lines):
    e=ep['id']
    loc=lines[ep['paper_label']]
    url=SITE+'?episode='+e
    out=['# '+ep['title'],f"EP{e} · {ep['section']} · {ep['section_title']}",
         f"[Watch this episode]({url}#series) · [Read the paper]({PAPER}{loc})"]
    for j,shot in enumerate(ep['shots']):
        f=t['starts'][j]
        sec=round(f/24,3)
        out.append('## '+stamp(f)[3:8]+' · '+shot['heading'])
        out.append(' '.join(x['text'] for x in t['cues'] if x['scene']==j))
        urls=[f"[Play this scene]({url}&at={sec:g}#series)"]
        for k in shot['source_refs']:
            r=refs[k]
            urls.append(f"[{r['short']}]({r['url']}) ({r['role']})")
        out.append(' · '.join(urls))
    out.extend(['### Earlier work',ep['earlier_work'],'### In this paper',ep['in_this_paper']])
    out.append(' · '.join(f"[Source {n+1}]({PAPER}{lines[k]})" for n,k in enumerate(ep['evidence_labels'])))
    return '\n\n'.join(out)+'\n'
def references():
    tex={f'{file}#L{n}':line
         for file in ('paper.tex','supplement.tex')
         for n,line in enumerate((ROOT/'paper'/file).read_text('utf8').splitlines(),1)}
    labels={k:i for i,s in tex.items() for k in re.findall(r'\\label\{([^}]+)\}',s)}
    refs=read(HERE/'references.json')
    assert len(refs)==len({r['id'] for r in refs})
    for r in refs:
        assert all(r.get(k) for k in 'id authors year short title venue url evidence_location episode_ids role claim connection'.split())
        lines=[i for i,s in tex.items() if any(r['bibkey'] in t.split(',') for t in re.findall(r'\\cite\{([^}]+)\}',s))]
        assert r['connection_line'] in tex
        assert r['url'].startswith('https://')
        assert lines==r['paper_locations'] and bool(lines)==r['cited_in_paper'],(r['id'],lines)
        if r['id'] in ('KimRhee1997','BucciEtAl2019'):
            assert not lines and r['role']=='Further reading'
    return {r['id']:r for r in refs},labels
def captions(ep,t,script):
    vtt=(HERE/ep['captions']).read_text('utf8')
    srt=(HERE/ep['srt']).read_text('utf8')
    assert vtt=='WEBVTT\n\n'+re.sub(r'(\d\d:\d\d:\d\d),(\d{3})',r'\1.\2',srt)
    cues=t['cues']
    assert [r['text'] for r in cues]==sum(script,[])
    assert t['starts']==[next(r['frame'] for r in cues if r['scene']==j) for j in range(5)]
    last=0
    for i,(r,block) in enumerate(zip(cues,srt.strip().split('\n\n'),strict=True),1):
        a,b,*lines=block.splitlines()
        f,g=r['frame'],r['end']
        assert int(a)==i and f==last and g>f+4 and len(lines)<=2 and max(map(len,lines))<=51
        assert b.replace(',','.')==stamp(f+2)+' --> '+stamp(g-2)
        assert (f+2)*1000<=r['begin_sample']<r['end_sample']<=(g-2)*1000
        assert ' '.join(lines)==r['text'] and len(r['text'])*24/(g-f-4)<=17.001
        last=g
    assert last==t['frames']
def inspect(ep,t,deep=False,compare=False):
    fn=HERE/ep['mp4']
    raw=fn.read_bytes()
    assert 0<raw.index(b'moov')<raw.index(b'mdat')
    count=t['frames']
    with av.open(str(fn)) as movie:
        assert len(movie.streams.video)==len(movie.streams.audio)==1
        v=movie.streams.video[0]
        a=movie.streams.audio[0]
        assert movie.metadata['title']==ep['title']
        assert (v.width,v.height,v.average_rate,v.pix_fmt,v.name)==(1920,1080,24,'yuv420p','h264')
        cc=v.codec_context
        assert (cc.colorspace,cc.color_trc,cc.color_primaries)==(1,1,1)
        assert v.frames==count and 50<=count/24<=70
        assert v.duration*v.time_base==count/24 and abs(a.duration*a.time_base-count/24)<.001
        assert a.name=='aac' and a.rate==48000 and a.metadata['language']=='eng' and a.channels==1
    if not deep:return
    from PIL import Image
    B.mkdir(exist_ok=True,parents=True)
    if compare:from art import draw,Canvas
    sheet=Image.new('RGB',(1440,810))
    starts=t['starts']+[count]
    if compare:c=Canvas()
    errors=[]
    dense=[3,2,3,3,2,3,2,2,2][int(ep['id'])]
    indices=[0,round(.19*starts[1]),round(.87*starts[1]),(starts[1]+starts[2])//2,
             count//2,round(.16*starts[dense]+.84*starts[dense+1]),round(.24*starts[3]+.76*starts[4]),
             round(.75*starts[4]+.25*count),count-1]
    assert len(set(indices))==9
    with av.open(str(fn)) as movie:
        n=0
        for f in movie.decode(video=0):
            assert f.pts*f.time_base*24==n
            if n in indices:
                m=indices.index(n)
                j=max(k for k,x in enumerate(starts) if x<=n)
                actual=f.to_ndarray(format='rgb24')
                if compare:
                    draw(c,int(ep['id']),j,(n-starts[j])/(starts[j+1]-starts[j]-1))
                    err=float(np.abs(actual.astype('int16')-np.asarray(c.image())).mean())
                    assert err<2,(ep['id'],n,err)
                    errors.append(err)
                sheet.paste(Image.fromarray(actual).resize((480,270),Image.Resampling.LANCZOS),(480*(m%3),270*(m//3)))
            n+=1
        assert n==count
    sheet.save(B/(ep['id']+'-decoded.jpg'),quality=94)
    with av.open(str(fn)) as m:
        audio=np.concatenate([fr.to_ndarray().ravel() for fr in m.decode(audio=0)])[:count*2000]
    assert len(audio)==count*2000 and np.max(np.abs(audio))<.985
    master=B/(ep['id']+'.flac')
    if compare:
        assert master.exists()
        assert sha(master)==t['master_sha256']
        with av.open(str(master)) as m:
            ref=np.concatenate([fr.to_ndarray().ravel() for fr in m.decode(audio=0)])
    else:ref=None
    rms=[]
    correlation=[]
    for r in t['cues']:
        l,h=r['begin_sample'],r['end_sample']
        x=audio[2*l:2*h:2]
        rms.append(float(np.sqrt(np.mean(x*x))))
        if ref is not None:correlation.append(float(np.corrcoef(x,ref[l:h])[0,1]))
    assert min(rms)>.009 and (not correlation or min(correlation)>.78),(min(rms),min(correlation))
    return dict(decoded=n,shot_samples=indices,maximum_rgb_mae=round(max(errors),5) if errors else None,sample_peak=round(float(np.max(abs(audio))),5),
                minimum_cue_rms=round(min(rms),5),minimum_master_correlation=round(min(correlation),5) if correlation else None)
def validate(seal=False,deep=False,only=None,compare=False):
    if not __debug__:raise RuntimeError('Enable assertions')
    eps=read(HERE/'manifest.json')
    assert [ep['id'] for ep in eps]==[f'{j:02d}' for j in range(9)]
    assert [ep['section'] for ep in eps]==['Prologue']+['§'+str(j) for j in range(1,9)]
    refs,lines=references()
    scripts=read(HERE/'script.json')
    report=[]
    for r in refs.values():assert set(r['episode_ids'])=={ep['id'] for ep in eps if r['id'] in ep['source_refs']}
    for i,ep in enumerate(eps):
        e=ep['id']
        if only and e!=only:continue
        assert ep['paper_page']==[21,1,3,6,9,12,16,18,20][i]
        assert ep['paper_label']==['app:scope','sec:intro','sec:model','sec:path','sec:examples','sec:unified','sec:robustness-summary','sec:distance','sec:discussion'][i]
        assert all(k in lines for k in ep['evidence_labels'])
        assert set(ep['source_refs'])=={s for shot in ep['shots'] for s in shot['source_refs']}<=set(refs)
        keys=['mp4','poster','captions','srt','timing','transcript']
        assert [ep[k] for k in keys]==[e+'/'+n for n in ['film.mp4','poster.jpg','English.vtt','English.srt','timing.json','transcript.md']]
        t=read(HERE/ep['timing'])
        captions(ep,t,scripts[i])
        txt=transcript(ep,t,refs,lines)
        if seal:(HERE/ep['transcript']).write_text(txt,encoding='utf8',newline='\n')
        assert (HERE/ep['transcript']).read_text('utf8')==txt
        decoded=inspect(ep,t,deep,compare or seal)
        hashes={key:sha(HERE/ep[key]) for key in keys}
        fields=dict(sha256=hashes['mp4'],file_hashes=hashes,duration_seconds=t['frames']/24,frame_count=t['frames'])
        if seal:ep.update(fields)
        assert all(ep[k]==v for k,v in fields.items())
        report.append(dict(id=e,sha256=ep['sha256'],frames=t['frames'],seconds=t['frames']/24,cues=len(t['cues']),media=decoded))
        print('PASS EP'+e,t['frames'],'frames',len(t['cues']),'captions',flush=True)
    if seal:
        assert not only and deep
        write(HERE/'manifest.json',eps)
        write(HERE/'verification.json',dict(overview=sha(VIDEO_FILE),paper=sha(ROOT/'paper/paper.pdf'),
            manifest=sha(HERE/'manifest.json'),references=sha(HERE/'references.json'),
            format='H.264 1920x1080 CFR 24 yuv420p BT.709 faststart / AAC en-GB 48 kHz',episodes=report))
    elif not only:
        sealed=read(HERE/'verification.json')
        assert sealed['manifest']==sha(HERE/'manifest.json') and sealed['references']==sha(HERE/'references.json')
        assert sealed['overview']==sha(VIDEO_FILE) and sealed['paper']==sha(ROOT/'paper/paper.pdf')
        assert [row['sha256'] for row in sealed['episodes']]==[ep['sha256'] for ep in eps]
    return eps
VIDEO_FILE=HERE.parent/'When-Can-Markets-Crash-Without-News.mp4'
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--seal',action='store_true')
    p.add_argument('--quick',action='store_true')
    p.add_argument('--compare',action='store_true',help='also compare fresh art and local voice masters')
    a=p.parse_args()
    if a.quick and (a.compare or a.seal):p.error('quick inspection cannot compare or seal a production')
    validate(a.seal,not a.quick,compare=a.compare)
