"""Encode the five independent scenes of a film, using a measured English master."""
import argparse,os,sys,subprocess,hashlib
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
os.environ['OPENBLAS_NUM_THREADS']='1'
from art import *
import av
from imageio_ffmpeg import get_ffmpeg_exe
from PIL import Image
FF=get_ffmpeg_exe()
def render(i,proof=False):
    e=f'{i:02d}'
    dest=HERE/e
    t=read(dest/'timing.json')
    audio=B/(e+'.flac')
    assert hashlib.sha256(audio.read_bytes()).hexdigest()==t['master_sha256']
    c=Canvas()
    starts=t['starts']+[t['frames']]
    if proof:
        contact=Image.new('RGB',(1350,1265))
        for j in range(5):
            for m,u in enumerate([.155,.535,.92]):
                draw(c,i,j,u)
                contact.paste(c.image().resize((450,253),Image.Resampling.LANCZOS),(450*m,253*j))
        contact.save(B/(e+'-proof.jpg'),quality=93)
        return
    fn=B/(e+'.mp4')
    cmd=[FF,'-v','error','-y','-f','rawvideo','-pixel_format','bgra','-video_size','1920x1080',
         '-framerate','24','-i','pipe:0','-i',str(audio),'-c:v','libx264','-threads','3',
         '-preset','veryfast','-crf','16','-vf','scale=out_color_matrix=bt709:out_range=tv,format=yuv420p,setsar=1',
         '-colorspace','bt709','-color_trc','bt709','-color_primaries','bt709','-video_track_timescale','24000',
         '-af','highpass=f=55,loudnorm=I=-18:LRA=9:TP=-2,aresample=48000,apad=whole_dur='+str(2000*t['frames'])+',atrim=end_sample='+str(2000*t['frames']),
         '-ar','48000','-ac','1','-c:a','aac','-b:a','144k','-metadata:s:a:0','language=eng',
         '-metadata','title='+META[i]['title'],'-movflags','+faststart',str(fn)]
    with subprocess.Popen(cmd,stdin=subprocess.PIPE) as proc:
        try:
            for j,(start,end) in enumerate(zip(starts,starts[1:])):
                for n in range(start,end):
                    frame=draw(c,i,j,(n-start)/(end-start-1))
                    if j and n-start<6:c.rect(0,202,1920,745,BG,.7*(1-(n-start)/6))
                    if j<4 and end-n<6:c.rect(0,202,1920,745,BG,.7*(1-(end-n)/6))
                    proc.stdin.write(c.frame())
                print(e,j,end,'frames',flush=True)
        finally:proc.stdin.close()
        if proc.wait():raise ValueError(e)
    with av.open(str(fn)) as f:
        assert f.streams.video[0].frames==t['frames']
    draw(c,i,[1,2,2,3,4,2,1,4,3][i],[.83,.94,.96,.94,.23,.81,.85,.95,.94][i])
    c.image().resize((960,540),Image.Resampling.LANCZOS).save(dest/'poster.jpg',quality=92)
    from colour import finish
    finish(fn,dest/'film.mp4')
    print('PASS EP'+e,(dest/'film.mp4').stat().st_size,'bytes',flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    group=p.add_mutually_exclusive_group(required=True)
    group.add_argument('--episode',type=int,choices=range(9))
    group.add_argument('--all',action='store_true')
    p.add_argument('--proof',action='store_true')
    p.add_argument('--workers',type=int,default=3)
    o=p.parse_args()
    if o.all and not o.proof:
        def child(n):
            subprocess.run([sys.executable,'-B',str(Path(__file__).resolve()),'--episode',str(n)],check=True)
        with ThreadPoolExecutor(max_workers=o.workers) as ex:list(ex.map(child,range(9)))
    else:
        for n in (range(9) if o.all else [o.episode]):render(n,o.proof)
