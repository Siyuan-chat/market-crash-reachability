"""Validate the export and the manuscript computations without writing into the paper tree."""
import argparse, subprocess, os, sys, re, io, json, hashlib, textwrap
from fractions import Fraction as Q
from pathlib import Path
from PIL import Image,ImageSequence
import av
import numpy as np
import srt
from render import FF, B, OUT, ROOT, TIMING, FPS, DURATION, Canvas, draw
from film import BIG,TRI,LARGE,BOUNDS,share_amounts
from script import wrap
import model, global_paths, bounds, flow_curves

REPO=ROOT.parent
SOURCE=REPO/"paper"
from witness import run_first, FIRST, SHA_FIRST
SHA_TEX="6033569ed1bfbce1204ffb3c5df76f23d7f4b7fabc9d1d58fd6f04b9cc22fa17"
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def execute(args):
    call=subprocess.run(args,cwd=REPO,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
                        encoding="utf8",errors="replace",env=dict(os.environ,PYTHONUTF8="1",PYTHONDONTWRITEBYTECODE="1"))
    if call.returncode:
        raise RuntimeError(str(args)+"\n"+call.stdout)
    return call.stdout.strip().splitlines()


def repo_checks():
    assert sha(SOURCE/"paper.tex")==SHA_TEX
    checks={}
    for rel in ["checks/release.py","paper/verify_manuscript.py","paper/verify_global_constructions.py"]:
        result=execute([sys.executable,"-B",rel])
        print(rel,result[-1],flush=True)
        checks[rel]=result
    checks["scientific_source_sha256"]=SHA_TEX
    return checks


def check_math(aux):
    model.verify()
    argument=bounds.review()
    argument['continuous_orders']=flow_curves.check()
    # Both sizes in the film, plus the half-size demonstration. Agreement with
    # the paper's independent clock integration does not prove a finite-size rule.
    checks=[]
    for z in [BIG,model.Z,model.Z/2]:
        for rev in [False,True]:
            trial=model.triangle(rev,z,100)
            loss,J=model._reference["run"](trial["edges"],z,1.,1.)
            diff=float(np.max(np.abs(trial["loss"][-1]-loss)))
            assert diff<1e-12 and np.max(abs(trial["X"][-1]))<1e-14
            np.testing.assert_allclose(trial["area"][-1],(-1 if rev else 1)*z*z,atol=1e-14,rtol=0)
            assert np.min((-1 if rev else 1)*trial["loss"][-1])>0
            checks.append(dict(z=z,reverse=rev,max_RK4_difference=diff,log_bp=trial["bp"][-1].tolist(),
                               simple_percent_change=((trial["price"][-1]-1)*100).tolist()))
    r=np.exp(-BIG)
    jump=1-r
    prices=LARGE[0]["price"][:201:100,1]
    np.testing.assert_allclose(prices,[1,1+jump,1-jump**2],rtol=0,atol=1e-14)
    assert LARGE[0]["X"][200,1]==0 and np.all(TRI[0]["bp"][-1]>model.DELTA*model.BP)
    for k in [0,3,5,7,8,9]:
        row=BOUNDS[k]
        assert np.floor(row["lower"]*1000)/1000<=row["lower_raw"]<=row["upper"]
    assert BOUNDS[8]["lower"]==BOUNDS[8]["closure"]==BOUNDS[8]["upper"]==model.Z
    print("PASS 20-cent price decomposition, original and half-size executions",flush=True)
    global_paths._check(False)
    one,cert,saved=run_first(aux)
    band=global_paths.rolling()
    two=global_paths._check_interval(band)
    assert list(map(float,cert["c_root_bracket"]))==band["root_bracket"]
    assert Q(two["left_ledger"][0])>0>Q(two["right_ledger"][1])
    limits=band["certified_bounds"]
    assert limits==saved
    assert float(cert["max_paired_turnover_certified_upper"])==limits["M_lt"]==float(two["limits"]["turnover_lt"])
    assert float(cert["max_gross_share_rate_certified_upper"])==limits["rate_lt"]==float(two["limits"]["gross_rate_lt"])
    assert float(cert["geometric_index_strict_upper"])==limits["G_lt"]
    assert Q(two["total_amount"][1])<Q(str(limits["M_lt"]))
    assert Q(two["gross_share_rate_upper"])<Q(str(limits["rate_lt"]))
    assert Q(9,16)*Q(123,100)<Q(str(limits["G_lt"]))**2
    print("Both internally developed interval checkers passed.",flush=True)
    report=dict(derivations=argument,checker_1=dict(commit=FIRST,sha256=SHA_FIRST,result=one[:-1]),
                checker_2={k:two[k] for k in ("parameters","left_ledger","right_ledger","total_amount",
                           "gross_share_rate_upper","target_inventory_upper","compensator_inventory_upper","limits")},
                replay_tolerance=1e-13,rolling_limits=limits,
                normalized_triangle=dict(p=1,K=1,z=model.Z,M=9*model.Z,delta=model.DELTA),
                distance=model.distance())
    for reverse in (False,True):
        d=model.triangle(reverse,samples=100)
        report["reverse" if reverse else "forward"]={k:d[k][-1].tolist() for k in ("X","A","area","price","bp")}
    for name,d in [("halving",global_paths.halving()),("severe",global_paths.severe()),("rolling",band)]:
        report[name]={k:d[k] for k in ("p","K","M","T","terminal","ledger_max","max_sales","crisis","G","evidence")}
    report.update(transfer_checks=checks,first_two_trades=dict(z=BIG,retention=r,immediate_impact=jump,buy_left=r*jump,B_prices=prices.tolist(),price_change=prices[-1]-1))
    from scipy.integrate import quad
    shares=share_amounts(BIG)
    reference=(quad(lambda x:1/(2-np.exp(-x)),0,BIG)[0],
               quad(lambda x:np.exp(x)/prices[1],0,BIG)[0])
    np.testing.assert_allclose(shares,reference,atol=1e-13,rtol=0)
    assert shares[0]<shares[1] and LARGE[0]["X"][2*100,1]==0
    path=flow_curves.overlap(False,model.Z)
    assert round(path["bp"][-1,1],1)==2.4 and round(TRI[0]["bp"][-1,1],1)==3.8
    assert 10*(1-.7)**2<1 and np.max(np.abs(TRI[0]["X"][-1]))<1e-14
    report["explanation"]=dict(bought=shares[0],sold=shares[1],B_log_bp_overlapping=path["bp"][-1,1],
                               B_log_bp_sequential=TRI[0]["bp"][-1,1],all_down_seventy_Q_max=10*(1-.7)**2)
    return report


def captions():
    words=[line for row in TIMING for line in row["lines"]]
    timings=[pair for row in TIMING for pair in row["cues"]]
    assert json.loads((ROOT/"timing.json").read_text(encoding="utf8"))==TIMING
    cues=list(srt.parse((ROOT/"English.srt").read_text(encoding="utf8")))
    script=(ROOT/"Narration.md").read_text(encoding="utf8")
    assert len(words)==len(cues)==len(timings)
    prev=0
    speeds=[]
    for n,(cue,line,(a,b)) in enumerate(zip(cues,words,timings),1):
        assert cue.index==n and cue.content==wrap(line) and line in script
        assert len(cue.content.splitlines())<=2 and max(map(len,cue.content.splitlines()))<=57
        assert (cue.start.total_seconds(),cue.end.total_seconds())==(a,b)
        assert prev<a<b<DURATION
        speeds.append(len(line)/(b-a))
        prev=b
    assert max(speeds)<16
    narrator=json.loads((ROOT/"speech.json").read_text(encoding="utf8"))
    score=json.loads((ROOT/"pronunciation.json").read_text(encoding="utf8"))
    assert [row["caption"] for row in score]==words
    assert narrator["timing_sha256"]==sha(ROOT/"timing.json")
    assert narrator["pronunciation_sha256"]==sha(ROOT/"pronunciation.json")
    assert narrator["master_sha256"]==sha(ROOT/"voice.flac")
    assert len(narrator["cues"])==len(cues)
    rate=narrator["sample_rate"]
    assert rate==24000 and narrator["samples"]==rate*DURATION
    with av.open(str(OUT)) as f:
        assert len(f.streams.audio)==1 and f.duration==round(DURATION*1e6)
        stream=f.streams.audio[0]
        assert stream.name=="aac" and stream.rate==48000 and stream.channels==1
        assert stream.metadata["language"]=="eng" and stream.start_time==0
        assert abs(float(stream.duration*stream.time_base)-DURATION)<.001
        assert not (set(f.metadata)&{"artist","author","album","comment"})
        meta=[f.metadata,*[s.metadata for s in f.streams],*[c["metadata"] for c in f.chapters()]]
        assert not any(re.search(r"Siyuan|\b[Vv]\d{2}|\bR\d\b|Final edition",s,re.I) for s in
                       [script,json.dumps(meta),*( (ROOT/p).read_text(encoding="utf8")
                          for p in ["film.py","preview.py","timing.json","English.srt","pronunciation.json"])])
    def decode(path):
        data=subprocess.check_output([FF,"-v","error","-xerror","-i",str(path),"-map","0:a:0",
                                      "-ar",str(rate),"-ac","1","-f","f32le","pipe:1"])
        return np.frombuffer(data,dtype="<f4")
    dry=decode(ROOT/"voice.flac")
    wet=decode(OUT)
    assert len(dry)==rate*DURATION and abs(len(wet)-len(dry))<=512
    assert np.isfinite(wet).all() and np.max(abs(wet))<1
    levels=[]
    offsets=[]
    match=[]
    mask=np.zeros(len(dry),dtype=bool)
    from scipy.signal import correlate
    for i,((a,b),entry) in enumerate(zip(timings,narrator["cues"],strict=True),1):
        start,end=entry["start_sample"],entry["end_sample"]
        assert entry["cue"]==i and a*rate<=start<end<=b*rate
        mask[start:end]=True
        x=dry[start:end]
        y=wet[start:end]
        rms=float(np.sqrt(np.mean(y*y)))
        levels.append(round(20*np.log10(rms+1.e-10),2))
        assert -31<levels[-1]<-11 and len(x)>rate*1.5
        # A 20-ms sliding RMS envelope survives the high pass and AAC compression.
        def envelope(z):
            return np.sqrt(np.mean(z[:len(z)//480*480].reshape(-1,480)**2,axis=1))
        match.append(round(float(np.corrcoef(envelope(x),envelope(y))[0,1]),5))
        # Independent test of the decoded waveform's lag against the dry recording.
        c=correlate(y,x,mode="full",method="fft")
        offsets.append(int(np.argmax(c)-len(x)+1))
        assert match[-1]>.94 and abs(offsets[-1])<rate*.012,(i,match[-1],offsets[-1])
    assert np.max(abs(dry[~mask]))==0
    stats="\n".join(execute([FF,"-hide_banner","-nostats","-i",str(OUT),"-map","0:a:0",
                  "-af","loudnorm=I=-18:TP=-2:LRA=9:print_format=json","-f","null","-"]))
    meter=json.loads(stats[stats.rindex("{"):stats.rindex("}")+1])
    integrated=float(meter["input_i"])
    peak=float(meter["input_tp"])
    assert -19.5<=integrated<=-16.5 and peak<=-1.0,(integrated,peak)
    print("PASS narrated export",len(cues),"cues",integrated,"LUFS",peak,"dBTP",flush=True)
    return dict(cues=len(words),words=sum(len(s.split()) for s in words),
                maximum_characters_per_second=round(max(speeds),2),soundtracks=1,
                srt="On-screen captions, text, IPA score and cue slots agree",
                audio=dict(codec="AAC mono 48 kHz",language="English",engine=narrator["engine"],
                           voice=narrator["style"],seconds=DURATION,integrated_lufs=integrated,
                           true_peak_dbtp=peak,loudness_range_lu=float(meter["input_lra"]),
                           min_envelope_correlation=min(match),rms_dbfs_range=[min(levels),max(levels)],
                           max_waveform_lag_ms=round(max(map(abs,offsets))*1000/rate,3),
                           slots_with_speech=len(match),clean_title_metadata=True))


def geometry():
    folder=B/"3d"
    record=json.loads((folder/"reopened.json").read_text(encoding="utf8"))
    log=json.loads((folder/"render.json").read_text(encoding="utf8"))
    assert log["status"]=="PASS" and not log["test"]
    assert record["sha256"]==sha(ROOT/"Ten-assets.blend")
    assert record["frames"]==609 and record["price_samples"]==6090 and record["max_price_difference"]<1e-6
    for name,digest in log["inputs"].items():assert sha(ROOT/name)==digest
    for k in range(1,610):
        with Image.open(folder/f"{k:04d}.png") as im:
            assert im.size==(1440,640) and im.mode=="RGBA"
            im.verify()
    print("PASS Blender frames and reopened scene",flush=True)
    return record


def visual():
    with Image.open(ROOT/"Preview.gif") as g:
        assert g.size==(832,468) and g.info["loop"]==0
        ms=0
        for frame in ImageSequence.Iterator(g):
            frame.load()
            assert frame.convert("RGB").getpixel((5,5))==(0,0,0)
            ms+=frame.info["duration"]
        assert ms==9600 and g.n_frames>=80
        preview=dict(frames=g.n_frames,duration_ms=ms,width=832,height=468,loop=True)
    with Image.open(ROOT/"Cover.png") as pic:
        assert pic.size==(1920,1080)
        pic.load()
        assert pic.convert("RGB").getpixel((5,5))==(0,0,0)
    raw=OUT.read_bytes()
    assert 0<raw.index(b"moov")<raw.index(b"mdat")
    assert OUT.stat().st_size<100_000_000
    canvas=Canvas()
    samples={}
    sheets=[Image.new('RGB',(1440,h*270)) for h in (5,8)]
    for i,row in enumerate(TIMING):
        for j,r in enumerate([.16,.53,.88]):
            samples[row["start"]+int((row["end"]-row["start"])*r)]=(i,j)
    import math_source
    from latex_layer import catalog
    assert (ROOT/"Equations.tex").read_text(encoding="ascii")==math_source.source()
    plates=catalog()
    spots=[(1,6.8),(1,9.4),(1,13.47),(1,15.37),(2,18.2),(3,5.92),(4,7.35),(4,15.16),
           (5,7.2),(5,14.25),(6,12.46),(6,21.13),(6,24.42),(7,8.14),(8,3.62),(8,8.38),(8,15.65),
           (9,3.08),(9,6.85),(9,8.42),(9,13.61),(10,8.38),(10,16.3),(11,4.27),(11,12.93)]
    math_frames={TIMING[i]["start"]+round(t*FPS):i for i,t in spots}
    seen={}
    # The encoder and verification pass use the same PDF bytes. Decode
    # at least one fully visible instance of every plate and compare its ink.
    from render import path
    logged=set()
    for i in range(len(TIMING)):
        log=json.loads(path(i).with_suffix(".json").read_text(encoding="utf8"))
        assert log["status"]=="complete"
        for name in ("Equations.tex","Equations.pdf","latex_layer.py","film.py","canvas.py"):
            assert log["inputs"][name]==sha(ROOT/name),name
        logged.update(log["plates"])
    assert logged==set(plates["pages"])
    errors=[]
    corners=[]
    with av.open(str(OUT)) as f:
        s=f.streams.video[0]
        assert (s.width,s.height,s.average_rate,s.name,s.pix_fmt)==(1920,1080,24,"h264","yuv420p")
        assert f.metadata["title"]=="When Can Markets Crash Without News?"
        assert len(f.chapters())==len(TIMING)==13
        for ch,row in zip(f.chapters(),TIMING):
            assert ch["start"]*ch["time_base"]==Q(row["start"],FPS)
            assert ch["end"]*ch["time_base"]==Q(row["end"],FPS)
            assert ch["metadata"]["title"]==row["title"]
        s.thread_type="AUTO"
        count=0
        for k,frame in enumerate(f.decode(video=0)):
            assert frame.pts*frame.time_base==Q(k,FPS) and not frame.is_corrupt
            assert (frame.width,frame.height)==(1920,1080)
            y=np.frombuffer(frame.planes[0],dtype=np.uint8,count=frame.planes[0].line_size*12)
            corners.append(int(y[0]))
            assert np.max(abs(y.astype(int)-16))<=1,k
            if k in math_frames:
                scene=math_frames[k]
                canvas.plates_used.clear()
                reference=draw(canvas,scene,(k-TIMING[scene]["start"])/FPS)[:,:,2::-1]
                pixels=frame.to_ndarray(format="rgb24")
                if scene==5:
                    Image.fromarray(pixels).save(B/"latex-common.png")
                for key,item in canvas.plates_used.items():
                    left,top,right,bot=item["box"]
                    sl=np.s_[top:bot,left:right]
                    # Compare decoded luminance to avoid chroma subsampling
                    # penalizing a thin aqua or gold subscript.
                    weights=np.array([.2126,.7152,.0722])
                    expected_y=reference[sl]@weights
                    actual_y=pixels[sl]@weights
                    corr=float(np.corrcoef(expected_y.ravel(),actual_y.ravel())[0,1])
                    assert np.count_nonzero(expected_y>75)>=12 and corr>.965,(key,k,corr)
                    if key not in seen:
                        seen[key]=dict(page=plates["pages"][key]["page"],frame=k,
                                       luminance_correlation=round(corr,6),**item)
            if k in samples:
                i,j=samples[k]
                t=(k-TIMING[i]["start"])/FPS
                expected=draw(canvas,i,t)[:,:,2::-1]
                actual=frame.to_ndarray(format="rgb24")
                diff=np.abs(expected.astype(np.int16)-actual)
                mae=round(float(diff.mean()),3)
                assert mae<5,(k,mae)
                errors.append(mae)
                thumb=Image.fromarray(actual).resize((480,270),Image.Resampling.LANCZOS)
                sheets[int(i>=5)].paste(thumb,(480*j,270*(i if i<5 else i-5)))
            count+=1
        assert count==TIMING[-1]["end"]==s.frames and len(errors)==3*len(TIMING) and count==4512
    assert set(seen)==logged,logged-set(seen)
    print("PASS pdfLaTeX",len(seen),"elements checked in the decoded film",flush=True)
    math_report=dict(engine=plates["engine"],pdfium=plates["pdfium"],font="Latin Modern Sans with LaTeX math symbols",
        sampled_frames=len(math_frames),elements=len(seen),tex_sha256=plates["tex_sha256"],pdf_sha256=plates["pdf_sha256"],
        minimum_luminance_correlation=min(m["luminance_correlation"] for m in seen.values()),samples=seen)
    assert canvas.fonts=={"Segoe UI","Segoe UI Semibold"}
    for i,sheet in enumerate(sheets): sheet.save(B/f"review{i}.jpg",quality=95)
    print(count,"frames decoded, max sampled RGB MAE",max(errors),flush=True)
    return dict(format="H.264 1920x1080 yuv420p, 24 fps CFR, faststart",frames=count,chapters=len(TIMING),
                seconds=count/FPS,decoded_samples=len(errors),max_mean_absolute_RGB_difference=max(errors),
                math_typesetting=math_report,cover="1920 x 1080 PNG",preview=preview,fonts=sorted(canvas.fonts),background="#000000",
                black_corner_luma_range=[min(corners),max(corners)])


if __name__=="__main__":
    if not __debug__: raise RuntimeError("Assertions required")
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--aux",type=Path,default=Path(sys.executable),help="optional mpmath interpreter")
    p.add_argument("--mode",choices=["all","media","math","repo"],default="all")
    o=p.parse_args()
    checks={}
    if o.mode in ["all","media"]:
        checks["captions"]=captions()
        checks["blender"]=geometry()
        checks["picture"]=visual()
        checks["assets"]={q.name:dict(sha256=sha(q),bytes=q.stat().st_size) for q in
                          (OUT,ROOT/"Equations.tex",ROOT/"Equations.pdf",ROOT/"math_source.py",ROOT/"compile_math.py",ROOT/"latex_layer.py",
                           ROOT/"English.srt",ROOT/"Narration.md",ROOT/"Cover.png",ROOT/"Preview.gif",ROOT/"Ten-assets.blend",
                           ROOT/"voice.flac",ROOT/"speech.json",ROOT/"pronunciation.json",ROOT/"timing.json",ROOT/"story.txt")}
    if o.mode in ["all","math"]: checks["math"]=check_math(str(o.aux.resolve()))
    if o.mode in ["all","repo"]: checks["repository"]=repo_checks()
    dest=ROOT/"verification.json" if o.mode=="all" else B/(o.mode+"-checks.json")
    dest.write_text(json.dumps(checks,indent=2,ensure_ascii=False)+"\n",encoding="utf8",newline="\n")
    print("PASS",dest.name)
