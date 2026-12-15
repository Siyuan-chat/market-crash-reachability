"""Render the 200-second film at 24 fps. Segment files are private restart points."""
import os, argparse, subprocess, time, datetime, concurrent.futures
os.environ['OPENBLAS_NUM_THREADS']='1'
from scenes import *
from imageio_ffmpeg import get_ffmpeg_exe
import av
from PIL import Image
FF=get_ffmpeg_exe()
OUT=ROOT/'When-Can-Markets-Crash-Without-News.mp4'
DUR=200
TIMES=[c['start'] for c in SCORE['chapters']]+[DUR]
NAMES=[c['title'] for c in SCORE['chapters']]
assert TIMES==[0,16,43,70,102,140,160,174,200]
def identity():
    files=[ROOT/name for name in ['scenes.py','numbers180.py','make.py','timing.json','Equations.pdf','English.srt']]
    return {p.name:digest(p) for p in files+[ROOT.parent/'threshold.py']}
def metadata(path,data):
    path.write_text(json.dumps(data,indent=2,ensure_ascii=False)+'\n',encoding='utf8',newline='\n')
def render(j,pilot=False):
    a,b=TIMES[j]*24,TIMES[j+1]*24
    if pilot:a,b=3600,3672
    name='pilot' if pilot else f'shot-{j}'
    tmp=BUILD/(name+'.part.mp4')
    out=BUILD/(name+'.mp4')
    args=[FF,'-v','error','-y','-f','rawvideo','-pix_fmt','bgra','-s:v','1920x1080','-framerate','24','-i','pipe:0',
          '-an','-c:v','libx264','-preset','veryfast','-crf','15','-threads','3','-g','48',
          '-vf','scale=out_color_matrix=bt709:out_range=tv,format=yuv420p,setsar=1','-colorspace','bt709',
          '-color_trc','bt709','-color_primaries','bt709','-video_track_timescale','24000',str(tmp)]
    c=Stage()
    t=time.monotonic()
    info=dict(inputs=identity(),status='started',command=args,frames=b-a,start=datetime.datetime.now().astimezone().isoformat(),
              worker=os.getpid(),output=out.name,stop='Close the raw frame stream',resume='python make.py --only '+str(j))
    record=BUILD/(name+'.json')
    with subprocess.Popen(args,stdin=subprocess.PIPE) as encoder:
        info['encoder']=encoder.pid
        metadata(record,info)
        try:
            for n in range(a,b):
                try:
                    frame=draw(c,n,validate=True)
                    assert not c.overflow,c.overflow
                except Exception:
                    info.update(status='failed',frame=n)
                    metadata(record,info)
                    c.image().save(BUILD/f'frame-{n}.png')
                    print('ERROR',n,'frame at',n/24,flush=True)
                    raise
                encoder.stdin.write(frame)
        finally:encoder.stdin.close()
        assert not encoder.wait()
    with av.open(str(tmp)) as f:
        v=f.streams.video[0]
        assert (v.width,v.height,v.frames,v.average_rate)==(1920,1080,b-a,24)
    tmp.replace(out)
    info.update(status='complete',elapsed=round(time.monotonic()-t,2),sha256=digest(out),plates=c.plates_used)
    metadata(record,info)
    print(name,info['frames'],'frames',info['elapsed'],'s',flush=True)
    if pilot:
        trial=BUILD/'pilot-test.mp4'
        subprocess.run([FF,'-v','error','-y','-i',str(out),'-ss',f'{a/24:.8f}','-i',str(ROOT/'voice.flac'),
                        '-t','3','-map','0:v','-map','1:a','-c:v','copy','-c:a','aac','-ar','48000','-movflags','+faststart',str(trial)],check=True)
        with av.open(str(trial)) as f:
            assert len(list(f.decode(video=0)))==72 and len(f.streams.audio)==1
        print('PASS 3 s A/V sample',flush=True)
def join():
    assert digest(ROOT/'voice.flac')==SCORE['voice_sha']
    meta=[';FFMETADATA1','title=When Can Markets Crash Without News?']
    segments=[]
    for j,title in enumerate(NAMES):
        rec=json.loads((BUILD/f'shot-{j}.json').read_text('utf8'))
        assert rec['status']=='complete' and rec['inputs']==identity()
        assert rec['sha256']==digest(BUILD/rec['output'])
        segments.append("file '"+rec['output']+"'")
        meta+=['[CHAPTER]','TIMEBASE=1/1000',f'START={TIMES[j]*1000}',f'END={TIMES[j+1]*1000}','title='+title]
    (BUILD/'concat.txt').write_text('\n'.join(segments)+'\n',encoding='ascii',newline='\n')
    (BUILD/'chapters.txt').write_text('\n'.join(meta)+'\n',encoding='ascii',newline='\n')
    tmp=BUILD/'final.mp4'
    subprocess.run([FF,'-v','error','-y','-f','concat','-safe','0','-i',str(BUILD/'concat.txt'),
        '-i',str(ROOT/'voice.flac'),'-f','ffmetadata','-i',str(BUILD/'chapters.txt'),
        '-map','0:v','-map','1:a','-map_metadata','2','-map_chapters','2','-c:v','copy',
        '-bsf:v','h264_metadata=colour_primaries=1:transfer_characteristics=1:matrix_coefficients=1',
        '-color_primaries','bt709','-color_trc','bt709','-colorspace','bt709',
        '-af','highpass=f=55,loudnorm=I=-17:LRA=9:TP=-2,aresample=48000,apad=whole_dur=200,atrim=end=200',
        '-ar','48000','-ac','1','-c:a','aac','-b:a','144k','-metadata:s:a:0','language=eng',
        '-movflags','+faststart',str(tmp)],check=True)
    tmp.replace(OUT)
    print('Export',OUT.name,OUT.stat().st_size,'bytes',flush=True)
def cover():
    c=Stage()
    draw(c,round(12.25*24),subs=False,validate=True)
    c.mid(960,965,'The impact exponent, trading limits and the distance to crisis',46,TEXT)
    c.image().save(ROOT/'Cover.png',optimize=True)
def preview():
    c=Stage()
    frames=[]
    for a,b in [(47.56,50.96),(51.13,54.0),(110.96,117.6),(117.64,127.0),(127.0,130.6),(143.5,149.7),(150.8,154.22),(155.3,159.5)]:
        for t in np.linspace(a,b,19 if a!=117.64 else 37):
            draw(c,round(t*24),subs=False)
            im=c.image().crop((0,0,1920,905)).resize((720,339),Image.Resampling.LANCZOS)
            frames.append(im.quantize(colors=96,method=Image.Quantize.MEDIANCUT,dither=Image.Dither.NONE))
    frames[0].save(ROOT/'Preview.gif',save_all=True,append_images=frames[1:],duration=[90]*(len(frames)-1)+[700],
                  optimize=True,loop=0,disposal=1)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--only',type=int,choices=range(len(NAMES)))
    p.add_argument('--pilot',action='store_true')
    p.add_argument('--workers',type=int,default=3)
    p.add_argument('--join',action='store_true')
    p.add_argument('--assets',action='store_true')
    a=p.parse_args()
    if a.pilot:render(4,True)
    elif a.only is not None:render(a.only)
    elif a.join:join()
    elif a.assets:cover();preview()
    else:
        def one(i):
            return subprocess.run([sys.executable,'-B',str(ROOT/'make.py'),'--only',str(i)],check=True)
        with concurrent.futures.ThreadPoolExecutor(max_workers=a.workers) as pool:list(pool.map(one,range(len(NAMES))))
        join(); cover(); preview()
