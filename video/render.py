"""1080p scene rendering, poster, and final MP4 assembly. See README.md."""
import os
os.environ["OPENBLAS_NUM_THREADS"]="1"
import argparse, subprocess, time, datetime, hashlib, json
from concurrent.futures import ThreadPoolExecutor
import sys
from imageio_ffmpeg import get_ffmpeg_exe
import av
from film import *

B=ROOT/"build"/"short"
B.mkdir(exist_ok=True)
OUT=ROOT/"When-Can-Markets-Crash-Without-News.mp4"
FF=get_ffmpeg_exe()
SCENES="title paired local holdings aggregate common radial partial cycles breadth tent final outlook".split()
DURATION=TIMING[-1]["end"]/FPS


def draw(c,i,t,sub=True,transition=True):
    b=Beat(i,t)
    c.begin()
    globals()[SCENES[i]](c,b)
    if sub:
        active=[]
        for phrase,(start,end) in zip(TIMING[i]["lines"],TIMING[i]["cues"],strict=True):
            if start<=b.sec<end:
                active=wrap(phrase).splitlines()
        c.caption(active)
    # Cross the same dark field between chapters. A full first frame makes
    # browser-generated thumbnails legible even before the animation starts.
    if transition:
        opacity=min(ease(t/.17) if i else 1,ease((b.duration-t)/(.42 if i==11 else .18)))
        if opacity<1: c.rect(0,0,W,H,BG,1-opacity)
    if c.overflow: raise ValueError((i,t,c.overflow))
    return c.frame()


def path(i):
    return B/f"{i:02d}-{SCENES[i]}.mp4"


def render(pair):
    i,limit=pair
    start=time.perf_counter()
    target=path(i) if limit is None else B/"sample.mp4"
    pending=target.with_suffix(".part.mp4")
    c=Canvas()
    n=TIMING[i]["end"]-TIMING[i]["start"] if limit is None else limit
    cmd=[FF,"-hide_banner","-v","error","-y","-f","rawvideo","-pixel_format","bgra","-video_size","1920x1080",
         "-framerate",str(FPS),"-i","pipe:0","-an","-c:v","libx264","-threads","3","-preset","veryfast",
         "-crf","15","-vf","scale=out_color_matrix=bt709:out_range=tv,format=yuv420p,setsar=1",
         "-colorspace","bt709","-color_trc","bt709","-color_primaries","bt709","-video_track_timescale","24000",str(pending)]
    with subprocess.Popen(cmd,stdin=subprocess.PIPE) as encoder:
        info=dict(scene=i,start=datetime.datetime.now().astimezone().isoformat(),worker=os.getpid(),
                  encoder=encoder.pid,command=cmd,frames=n,output=target.name,
                  inputs={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in ROOT.iterdir() if p.suffix in [".py",".txt",".json",".pdf",".tex"]},
                  restart=f"python render.py --scenes {i}",exit="close raw video input and wait for encoder")
        def store():
            (B/(target.stem+".json")).write_text(json.dumps(info,indent=2),encoding="utf8")
        store()
        try:
            for k in range(n):
                encoder.stdin.write(draw(c,i,k/FPS))
        finally:
            encoder.stdin.close()
        if encoder.wait(): raise RuntimeError(f"ffmpeg failed on {i}")
    with av.open(str(pending)) as f:
        v=f.streams.video[0]
        assert (v.width,v.height,v.frames,v.average_rate)==(1920,1080,n,24)
    pending.replace(target)
    info.update(plates=c.plates_used,elapsed=round(time.perf_counter()-start,2),status="complete",bytes=target.stat().st_size)
    store()
    print(i,target.name,n,"frames",info["elapsed"],"s",flush=True)


def cover():
    c=Canvas()
    c.begin()
    title(c,Beat(0,5.7),cover=True)
    assert not c.overflow
    c.image().save(ROOT/"Cover.png",optimize=True)


def sheet(indices,name):
    c=Canvas()
    sheet=Image.new("RGB",(1440,270*len(indices)))
    for row,i in enumerate(indices):
        b=Beat(i,0)
        for j,r in enumerate([.19,.56,.89]):
            draw(c,i,b.duration*r,True,False)
            sheet.paste(c.image().resize((480,270),Image.Resampling.LANCZOS),(480*j,270*row))
    sheet.save(B/name,quality=94)


def join():
    for i,row in enumerate(TIMING):
        with av.open(str(path(i))) as f:
            assert f.streams.video[0].frames==row["end"]-row["start"]
    (B/"concat.txt").write_text("".join("file '"+path(i).name+"'\n" for i in range(len(SCENES))),encoding="ascii")
    lines=[";FFMETADATA1","title=When Can Markets Crash Without News?"]
    for r in TIMING:
        lines.extend(["[CHAPTER]","TIMEBASE=1/24","START="+str(r["start"]),"END="+str(r["end"]),"title="+r["title"]])
    (B/"chapters.txt").write_text("\n".join(lines)+"\n",encoding="utf8")
    voice=ROOT/"voice.flac"
    audit=json.loads((ROOT/"speech.json").read_text(encoding="utf8"))
    assert audit["timing_sha256"]==hashlib.sha256((ROOT/"timing.json").read_bytes()).hexdigest()
    assert audit["master_sha256"]==hashlib.sha256(voice.read_bytes()).hexdigest()
    assert audit["samples"]==DURATION*audit["sample_rate"]
    target=B/"assembly.mp4"
    subprocess.run([FF,"-v","error","-y","-f","concat","-safe","0","-i",str(B/"concat.txt"),
                    "-i",str(voice),"-f","ffmetadata","-i",str(B/"chapters.txt"),
                    "-map","0:v","-map","1:a","-map_metadata","2","-map_chapters","2","-c:v","copy",
                    "-af","highpass=f=55,loudnorm=I=-18:LRA=9:TP=-2,aresample=48000,apad=whole_dur=188,atrim=end=188",
                    "-ar","48000","-ac","1","-c:a","aac","-b:a","144k","-metadata:s:a:0","language=eng",
                    "-movflags","+faststart",str(target)],check=True)
    target.replace(OUT)
    print(OUT.name,OUT.stat().st_size,"bytes",round(DURATION,3),"seconds")


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--scenes",nargs="+",type=int)
    p.add_argument("--workers",type=int,default=3)
    p.add_argument("--sample",action="store_true")
    p.add_argument("--cover",action="store_true")
    p.add_argument("--sheet",action="store_true")
    p.add_argument("--join",action="store_true")
    p.add_argument("--all",action="store_true")
    opt=p.parse_args()
    indices=opt.scenes or list(range(len(SCENES)))
    if opt.cover or opt.all: cover()
    if opt.sheet: sheet(indices,"sheet.jpg")
    elif opt.sample: render((indices[0],96))
    elif opt.scenes or opt.all:
        if opt.workers == 1:
            for i in indices:
                render((i,None))
        else:
            def process(i):
                subprocess.run([sys.executable,"-B",str(Path(__file__).resolve()),"--workers","1","--scenes",str(i)],check=True)
            with ThreadPoolExecutor(max_workers=opt.workers) as pool:
                list(pool.map(process,indices))
    if opt.join or opt.all: join()
