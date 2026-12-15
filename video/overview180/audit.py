"""Decode the exported film, test chapter seek positions, captions, rendered math and voice alignment."""
from make import *
from scipy.signal import correlate
from PIL import ImageSequence
import re

def sound():
    def data(source):
        cmd=[FF,'-v','error','-i',str(source),'-map','0:a:0','-ac','1','-ar','24000','-f','f32le','pipe:1']
        return np.frombuffer(subprocess.check_output(cmd),'<f4')
    dry=data(ROOT/'voice.flac')
    wet=data(OUT)
    assert len(dry)==4800000 and abs(len(wet)-len(dry))<1024
    with av.open(str(OUT)) as f:
        a=f.streams.audio[0]
        assert len(f.streams.audio)==1 and a.name=='aac' and a.rate==48000 and a.channels==1
        assert a.duration*a.time_base==200 and a.metadata['language']=='eng'
    loud=subprocess.run([FF,'-nostats','-hide_banner','-i',str(OUT),'-map','0:a:0','-af',
       'loudnorm=I=-17:LRA=9:TP=-2:print_format=json','-f','null','-'],capture_output=True,check=True).stderr.decode('utf8','replace')
    levels=json.loads(loud[loud.rindex('{'):loud.rindex('}')+1])
    assert -19<=float(levels['input_i'])<=-15 and float(levels['input_tp'])<=-1
    vtt=(ROOT/'English.vtt').read_text('utf8').strip().split('\n\n')[1:]
    lines=[s for s in (ROOT/'Narration.md').read_text('utf8').splitlines() if s and not s.startswith('#')]
    cues=SCORE['cues']
    assert ' '.join(lines)==' '.join(i['text'] for i in cues)
    assert set(json.loads((ROOT/'phonemes.json').read_text('utf8')))=={i['text'] for i in cues}
    assert len(CAPTIONS)==len(vtt)==len(cues)
    lags=[];coeff=[];speed=[];energy=[];intervals=[]
    def rms(z):return np.sqrt(np.mean(z[:len(z)//480*480].reshape(-1,480)**2,axis=1))
    for i,(q,sub,v) in enumerate(zip(cues,CAPTIONS,vtt)):
        assert q['frame']==(cues[i-1]['end'] if i else 0)
        a,b=q['in_sample'],q['out_sample']
        assert (q['frame']+1)*1000<=a<b<=(q['end']-1)*1000
        assert sub.replace(',','.',2)==v
        parts=sub.splitlines()
        assert int(parts[0])==i+1 and len(parts)<=4
        assert ' '.join(parts[2:])==q['text']
        def ms(s):
            a,b,c,d=map(int,re.split('[:,]',s))
            return 3600000*a+60000*b+c*1000+d
        lo,hi=map(ms,parts[1].split(' --> '))
        assert [lo,hi]==[round((q['frame']+1)*1000/24),round((q['end']-1)*1000/24)]
        speed.append(1000*len(q['text'])/(hi-lo))
        x,y=dry[a:b],wet[a:b]
        peak=np.argmax(correlate(y,x,method='fft'))-len(x)+1
        lags.append(abs(int(peak))/24)
        coeff.append(float(np.corrcoef(rms(x),rms(y))[0,1]))
        energy.append(float(10*np.log10(np.mean(y*y))))
        intervals.append([lo,hi])
    assert cues[-1]['end']==4800 and max(lags)<12 and min(coeff)>.94
    assert min(energy)>-31 and max(energy)<-10 and max(speed)<20,(min(energy),max(energy),max(speed))
    print('PASS narration and captions',len(cues),'cues',levels['input_i'],'LUFS',levels['input_tp'],'dBTP',flush=True)
    return dict(codec='AAC 48 kHz mono',voice=SCORE['style'],cues=len(cues),words=sum(len(s.split()) for s in lines),
        minimum_envelope_correlation=min(coeff),max_lag_ms=max(lags),loudness_lufs=float(levels['input_i']),
        peak_dbtp=float(levels['input_tp']),max_chars_per_second=max(speed),speech_rms_db=[min(energy),max(energy)])

def media():
    with Image.open(ROOT/'Cover.png') as f:
        assert f.size==(1920,1080) and f.getpixel((5,5))==(0,0,0)
    with Image.open(ROOT/'Preview.gif') as f:
        assert f.info['loop']==0 and f.n_frames>=80
        gif=dict(size=f.size,frames=f.n_frames,ms=sum(g.info['duration'] for g in ImageSequence.Iterator(f)))
    raw=OUT.read_bytes()
    assert 0<raw.index(b'moov')<raw.index(b'mdat') and len(raw)<100000000
    chosen=set(round(t*24) for t in [1.4,7.85,12.63,19.95,24.48,26.54,28.45,30.9,35.6,40.4,46,
       50.66,53.55,55.33,58.82,61.98,65.37,68.70,72.89,76.24,79.14,82.46,85.64,90.06,94.18,96.95,100.14,
       103.8,106.94,109.48,114.64,118.2,120.99,124,127.75,130.30,134,139.26,142,147,151.9,153.65,156.55,162,167,173.2,176.55,
       179.14,184.4,188.9,192.0,194.71,198.57])
    chosen.update((q['frame']+q['end'])//2 for q in SCORE['cues'])
    c=Stage()
    plates={}; errors=[];lumas=[];seen=[]
    sheet=Image.new('RGB',(1440,270*5))
    contacts=[12,20.63,36,55,62,68,89.8,94.0,101,116,124,134,151.42,173,198.68]
    contacts=[round(t*24) for t in contacts]
    chosen.update(contacts)
    with av.open(str(OUT)) as f:
        s=f.streams.video[0]
        assert (s.width,s.height,s.average_rate,s.name,s.pix_fmt)==(1920,1080,24,'h264','yuv420p')
        assert f.metadata['title']=='When Can Markets Crash Without News?'
        assert s.duration*s.time_base==200
        assert (s.codec_context.colorspace,s.codec_context.color_primaries,s.codec_context.color_trc)==(1,1,1)
        assert len(f.chapters())==8
        for j,ch in enumerate(f.chapters()):
            assert ch['start']*ch['time_base']==TIMES[j] and ch['end']*ch['time_base']==TIMES[j+1]
            assert ch['metadata']['title']==NAMES[j]
        s.thread_type='AUTO'
        count=0
        for k,fr in enumerate(f.decode(video=0)):
            count+=1
            assert fr.pts*fr.time_base*24==k
            y=np.frombuffer(fr.planes[0],np.uint8).reshape(-1,fr.planes[0].line_size)[:1080,:1920]
            assert np.max(y[:10,:10])<28 and np.max(y[::6,::6])>25
            if k not in chosen:continue
            draw(c,k,validate=True)
            assert not c.overflow
            image=fr.to_image()
            if k in contacts:
                ix=contacts.index(k)
                sheet.paste(image.resize((480,270),Image.Resampling.LANCZOS),(ix%3*480,ix//3*270))
            ref=np.asarray(c.image().convert('L')).astype('float32')
            obs=np.asarray(image.convert('L')).astype('float32')
            errors.append(float(abs(obs-ref).mean()))
            assert errors[-1]<2.1,(k,errors[-1])
            for key,(x1,y1,x2,y2) in c.formula_boxes:
                refbox=ref[y1:y2,x1:x2]
                if refbox.max()<108:continue
                outbox=obs[y1:y2,x1:x2]
                r=float(np.corrcoef(refbox.ravel(),outbox.ravel())[0,1])
                if key not in plates or plates[key]['correlation']<r:
                    plates[key]=dict(frame=k,box=[x1,y1,x2,y2],correlation=r)
            seen.append(k)
    assert count==4800 and len(seen)==len(chosen)
    sheet.save(BUILD/'decoded.jpg',quality=94,subsampling=0)
    assert set(plates)==set(layers.catalog()['pages']),set(layers.catalog()['pages'])-set(plates)
    assert min(a['correlation'] for a in plates.values())>.97
    print('PASS',count,'frames,',len(seen),'source vs decoded frames,',len(plates),'equations, 8 chapters',flush=True)
    return dict(format='H.264 1920x1080 BT.709 24 fps, faststart',frames=count,duration=200,chapters=SCORE['chapters'],
                reference_frames=seen,max_mean_absolute_luma_error=max(errors),formulas=plates,gif=gif)
if __name__=='__main__':
    result=dict(audio=sound(),video=media())
    fresh=report()
    assert fresh==json.loads((ROOT/'model-checks.json').read_text('utf8'))
    result['model_report']=digest(ROOT/'model-checks.json')
    result['files']={f.name:dict(bytes=f.stat().st_size,sha256=digest(f))
        for f in sorted(ROOT.iterdir()) if f.is_file() and f.suffix in ['.mp4','.gif','.srt','.vtt','.flac','.tex','.pdf','.png','.md','.txt','.py']}
    result['status']='PASS'
    metadata(ROOT/'verification.json',result)
    print('PASS',digest(OUT),flush=True)
