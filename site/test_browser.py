"""Optional end-to-end checks of the generated tree. Temporary Chrome profile, loopback only."""
from contextlib import contextmanager
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import json
from pathlib import Path
import re
import mimetypes
import threading
import time
from urllib.parse import urlsplit, unquote
from playwright.sync_api import sync_playwright

ROOT = Path(__file__).resolve().parents[1]
DIST = ROOT / "build/pages"
REPORT = ROOT / "build/acceptance"
PROJECT = "/market-crash-reachability/"
episodes = json.loads((ROOT / "video/series/manifest.json").read_text("utf8"))
results = {}
errors = []


class Static(BaseHTTPRequestHandler):
    def log_message(self, *args):
        pass

    def do_GET(self):
        path = unquote(urlsplit(self.path).path)
        mode, sep, sub = path.lstrip("/").partition("/")
        if mode in ("slow", "missing"):
            path = "/" + sub
        if path == "/favicon.ico":
            self.send_response(204)
            self.end_headers()
            return
        file = (DIST / (path.removeprefix(PROJECT) or "index.html")).resolve()
        if not path.startswith(PROJECT) or not file.is_relative_to(DIST) or not file.is_file():
            self.send_error(404)
            return
        if file.suffix == ".mp4":
            if mode == "missing":
                self.send_error(404)
                return
            if mode == "slow":
                time.sleep(0.7)
        size = file.stat().st_size
        r = re.fullmatch(r"bytes=(\d+)-(\d*)", self.headers.get("Range", ""))
        start, end = (int(r[1]), min(size - 1, int(r[2] or size - 1))) if r else (0, size - 1)
        if not 0 <= start <= end < size:
            self.send_error(416)
            return
        self.send_response(206 if r else 200)
        mime = {".js":"text/javascript", ".vtt":"text/vtt", ".bib":"text/plain", ".mp4":"video/mp4"}
        self.send_header("Content-Type", mime.get(file.suffix) or mimetypes.guess_type(file)[0] or "application/octet-stream")
        self.send_header("Accept-Ranges", "bytes")
        self.send_header("Content-Length", str(end-start+1))
        if r:
            self.send_header("Content-Range", f"bytes {start}-{end}/{size}")
        self.end_headers()
        try:
            with file.open("rb") as stream:
                stream.seek(start)
                self.wfile.write(stream.read(end-start+1))
        except (BrokenPipeError, ConnectionResetError, ConnectionAbortedError):
            pass


@contextmanager
def origin():
    with ThreadingHTTPServer(("127.0.0.1", 0), Static) as server:
        thread = threading.Thread(target=server.serve_forever,daemon=True)
        thread.start()
        try:
            yield f"http://127.0.0.1:{server.server_port}"
        finally:
            server.shutdown()
            thread.join()


def fresh(browser, width=1440, height=900, scripts=True, fault=False):
    p = browser.new_page(viewport=dict(width=width, height=height), reduced_motion="reduce",
                         has_touch=width<=390, java_script_enabled=scripts)
    p.set_default_timeout(5500)
    p.on("pageerror", lambda e: errors.append(str(e)))
    p.on("response", lambda r: errors.append([r.status,r.url]) if r.status>=400 and "/missing/" not in r.url else None)
    if not fault:
        p.on("console",lambda e: errors.append(e.text) if e.type=="error" else None)
    return p


def capture(p, name):
    p.screenshot(path=REPORT/(name+".png"), animations="disabled")


def width_check(p):
    w,doc,over = p.evaluate("""() => [innerWidth,document.documentElement.scrollWidth,
    [...document.querySelectorAll('main>*')].filter(n=>n.getBoundingClientRect().right>innerWidth+1)
      .map(n=>n.id || n.className)]""")
    assert doc<=w and not over, (p.url,doc,w,over)


def layouts(browser, base):
    for w,h in [(1440,900),(1280,800),(390,844),(360,800),(320,720)]:
        p=fresh(browser,w,h)
        downloads=[]
        p.on("request",lambda r: downloads.append(r.url) if ".mp4" in r.url else None)
        p.goto(base)
        capture(p,"home-"+str(w))
        width_check(p)
        assert not downloads, downloads
        assert p.locator(".actions a").last.bounding_box()["y"]<h
        assert p.is_visible("#demo") and not p.is_visible("#study") and not p.is_visible("video")
        assert p.locator(".movies a[data-episode]").count()==9
        assert p.locator(".drawer[open]").count()==0
        chart=p.locator("#demo svg").bounding_box()
        assert chart["y"]+chart["height"] <= h
        words,height=p.evaluate("""() => [document.body.innerText.match(/[A-Za-z]+(?:[-’'][A-Za-z]+)*/g).length,
                                           document.documentElement.scrollHeight]""")
        assert words<240 and height < (3000 if w<=390 else 2000), (w,words,height)
        results.setdefault("landing",{})[w]=dict(words=words,height=height,plot_bottom=round(chart["y"]+chart["height"]))
        if w in (1440,390):
            p.screenshot(path=REPORT/f"landing-{w}.png", full_page=True)
        p.keyboard.press("Tab")
        assert p.locator(".skip").evaluate("e=>e===document.activeElement && getComputedStyle(e).outlineStyle!=='none'")
        for asset,expected in [("A",["−3.58%","+0.12%"]),("C",["−0.12%","+3.58%"]),("B",["−1.69%","+1.69%"])]:
            p.click(f"[data-asset='{asset}']")
            assert p.locator("#demo .val b").all_text_contents()==expected
            assert p.locator("#run").get_attribute("href").endswith("asset="+asset+"#trades")
            assert p.locator("#demo polyline").evaluate_all("ls=>ls.every(l=>l.points.length===541)")
        p.click("[data-asset='C']")
        paths=p.locator("#demo polyline").evaluate_all("ls=>ls.map(l=>l.getAttribute('points'))")
        p.click("#run")
        assert p.get_by_role("radio",name="Plot asset C").is_checked()
        assert p.locator("#trades polyline").evaluate_all("ls=>ls.map(l=>l.getAttribute('points'))")==paths
        p.goto(base+"#experiments")
        assert p.is_visible("#experiments[open]")
        p.click("#experiments a[href='#trades']")
        assert p.locator(".rx-trades tbody tr").count()==3
        p.locator("#trades").screenshot(path=REPORT/f"trades-{w}.png")
        if w<=390:
            p.locator('[data-method=sequential]').tap()
            p.locator('[data-cents="2"]').tap()
            p.locator(".rx-trades tbody label").nth(2).tap()
            assert p.inner_text("#rx-forward").strip()=="−3.47 bp"
        for target in ['#results','#bound','#framework','#distance','#open','#resources']:
            p.goto(base+target)
            assert p.is_visible(target)
            width_check(p)
            if w in (1440,390):
                p.locator(target).screenshot(path=REPORT/(target[1:]+f"-{w}.png"))
        p.goto(base+"#framework")
        for row in p.locator("details.theory summary").all():
            row.click()
        width_check(p)
        p.goto(base+"?episode=00#series")
        width_check(p)
        assert p.is_visible("#caption-box") == (w<=390)
        assert p.locator(".film-key:visible").count()==1
        if w in (1440,390):
            capture(p,"player-"+str(w))
            p.goto(base+"#prior-work")
            p.locator("#prior-work").screenshot(path=REPORT/f"prior-{w}.png")
        for item in ["derivations","transcript","sources","episode-03"]:
            p.goto(base+item+".html")
            width_check(p)
        p.goto((REPORT/"README.html").as_uri())
        capture(p,"readme-"+str(w))
        width_check(p)
        assert p.locator("video").count()==1 and p.locator("math").count()==38
        assert p.locator('a[href*="episode="]').count()>=9
        assert p.locator("img").evaluate_all("t=>t.every(i=>i.naturalWidth>0 || i.loading==='lazy')")
        p.close()
        print("Checked layouts",w,h,flush=True)
    results["widths"]=[1440,1280,390,360,320]

def experiments(browser,base):
    p=fresh(browser)
    p.goto(base+"#trades")
    assert p.get_by_role("radio",name="Plot asset B").is_checked()
    cases=[("overlap",20,"3.58 1.69 0.12"),("overlap",2,"3.48 2.40 2.91"),
           ("sequential",20,"4.01 2.56 0.39"),("sequential",2,"4.07 3.77 3.47")]
    observations=[]
    for method,z,values in cases:
        chosen=p.locator("[name=rx-asset]:checked").input_value()
        p.click(f"[data-method={method}]")
        p.click(f'[data-cents="{z}"]')
        assert chosen==p.locator("[name=rx-asset]:checked").input_value()
        values=values.split()
        for i,asset in enumerate("ABC"):
            p.get_by_role("radio",name="Plot asset "+asset).check()
            units="%" if z==20 else " bp"
            f,r="−"+values[i]+units,"+"+values[-1-i]+units
            assert p.locator(".rx-trades tbody tr").nth(i).locator("td").all_inner_texts()==[f,r,"0¢"]
            assert [p.inner_text("#rx-"+name) for name in ("forward","reverse")]==[f,r]
            assert p.inner_text("#rx-selected").startswith(asset+" ·")
            assert ("time" in p.inner_text("#rx-clock"))==(method=="overlap")
            lines=p.locator(".rx-trades polyline").evaluate_all("""ls=>ls.map(n=>[
              n.points.length,getComputedStyle(n).stroke,getComputedStyle(n).strokeDasharray,n.points[540].y])""")
            assert lines[0][:3]==[541,"rgb(101, 229, 195)","none"] and lines[1][:3]==[541,"rgb(255, 193, 108)","7px, 5px"],lines
            assert lines[0][3]>0>lines[1][3]
            p.press("#rx-cursor","Home")
            assert p.inner_text("#rx-position")=="0%"
            p.press("#rx-cursor","End")
            assert p.inner_text("#rx-forward")==f
            observations.append([method,z,asset,f,r])
    results["trade_results"]=observations
    p.goto(base+"?episode=03#series")
    p.locator("#notes-03 a[href*='schedule=sequential']").click()
    assert p.inner_text("#rx-forward")=="−3.77 bp" and "3.77 log bp" in p.inner_text("#rx-loss")
    assert p.get_by_role("radio",name="Plot asset B").is_checked()
    assert p.inner_text("#rx-mode").endswith("Sequential orders")
    p.locator("#trades").screenshot(path=REPORT/"sequential-B.png")
    results["replay"]="EP03 to B, sequential 2-cent orders"
    p.goto(base+"#bound")
    print("Checked 12 settings, 24 paths, endpoints, keys and axes",flush=True)
    for n,elasticity,target,word in [(10,0,50,"Reached"),(10,0,60,"Unresolved"),(10,0,70,"Excluded"),
                  (4,0,50,"Not excluded"),(4,0,51,"Excluded"),(10,1,90,"Not excluded"),
                  (10,1,91,"Excluded"),(25,1.5,99.83,"Not excluded"),(25,1.5,99.84,"Not excluded"),
                  (25,1.5,99.85,"Excluded"),(25,1.5,100,"Excluded"), (100,1.9,100,"Excluded")]:
        for label,x in zip("npd",[n,elasticity,target]):
            p.fill("#rx-"+label,str(x))
        assert p.inner_text("#rx-verdict").startswith(word),(n,elasticity,target)
        if target==99.84:p.locator("#bound").screenshot(path=REPORT/"threshold.png")
        assert p.is_visible("#rx-preset")== (n==10 and elasticity==0)
    # Supply strings to exercise the real input path without rounding in Python.
    for n, elasticity, target, word, explanation in [
        (10, "0", "50.000000000000001", "Unresolved", "cannot establish"),
        (10, "0", "5e1", "Reached", "halving endpoint"),
        (25, "1.5", "9.9840000000000001e1", "Excluded", "below 1"),
        (25, "1.5", "99.840000000000001", "Excluded", "below 1"),
        (25, "1.499999999999999999", "99.84", "Excluded", "below 1"),
        (100, "1.875", "99.999999999999991", "Excluded", "0.9869163"),
        (100, "1.9", "99.999999999999999", "Not excluded", "1.995262"),
        (100, "1.9", "99.999999999999999999", "Not excluded", "does not force"),
        (100, "1.9", "1e2", "Excluded", "Q = 0"),
    ]:
        for label,x in zip("npd", (n,elasticity,target)):
            p.fill("#rx-"+label,str(x))
        assert p.is_visible("#rx-bound-result")
        assert p.inner_text("#rx-verdict").startswith(word),(n,elasticity,target)
        assert explanation in p.inner_text("#rx-comparison"), (target, p.inner_text("#rx-comparison"))
    p.fill("#rx-d", "100.0000000000000001")
    assert p.is_visible("#rx-invalid") and not p.is_visible("#rx-bound-result")
    p.fill("#rx-d", "50")
    p.fill("#rx-p","2")
    assert p.is_visible("#rx-invalid") and not p.is_visible("#rx-bound-result")
    p.click("#rx-reset")
    assert p.inner_text("#rx-verdict").startswith("Reached")
    results["bounds"]="21 scenarios, invalid target, invalid exponent and reset"
    p.goto(base+"#network")
    for i in range(5):
        p.select_option("#rx-preset-graph",index=i)
        assert p.inner_text("#rx-sign").startswith("Zero" if i==0 else "Positive")
        if i>=3:
            p.press("#rx-k","End")
            assert p.inner_text("#rx-sign").startswith("Zero")
            p.press("#rx-k","ArrowLeft")
            assert p.inner_text("#rx-sign").startswith("Positive")
    p.locator("#network").screenshot(path=REPORT/"network.png")
    p.select_option("#rx-preset-graph",index=0)
    p.locator("#rx-edges input").press("Space")
    assert p.inner_text("#rx-sign").startswith("No edges")
    results["networks"]="5 presets, partial and full, empty graph"
    p.goto(base+"#distance")
    assert p.input_value("#rx-leg")=="8"
    p.press("#rx-leg","Home")
    for i,low in enumerate([2.8282,5.9536,5.9536,4.7887,4.7887,2.8183,2.9319,2.9319,2,0]):
        if i:p.click("#rx-next")
        assert p.inner_text("#rx-lo")==f"{low:.4f}¢"
        assert p.inner_text("#rx-hi")==f"{18-2*i:.4f}¢"
        assert ("Exact" in p.inner_text("#rx-remaining"))==(i>=8)
    p.click("#rx-prev")
    assert p.inner_text("#rx-remaining").endswith("2¢")
    results["distance_prefixes"]=10
    p.goto(base+"#cite")
    with p.expect_download() as download:
        p.click('#resources a[download][href="paper.bib"]')
    assert download.value.path().read_bytes()==(DIST/"paper.bib").read_bytes()
    # Check both the success and blocked paths without writing to the system clipboard.
    p.evaluate("""()=>Object.defineProperty(navigator,'clipboard',{value:{writeText:async s=>{window.copied=s}}})""")
    p.click("#copy-bib")
    assert p.evaluate("()=>window.copied").strip()==(DIST/"paper.bib").read_text().strip()
    p.evaluate("()=>navigator.clipboard.writeText=async()=>{throw Error('blocked')}")
    p.click("#copy-bib")
    assert "Select" in p.inner_text("#bib-status")
    results["bib"]="download bytes, clipboard payload via stub, refusal fallback"
    print("Checked ceiling, graph, prefixes, citation and fallback",flush=True)
    p.close()

def playback(browser, host):
    base=host+PROJECT
    p=fresh(browser)
    video=p.locator("video")
    def ready(t=0,playing=False):
        p.wait_for_function("""([t,play])=>{const v=document.querySelector("video")
          return v && !v.error && !v.seeking && v.readyState>=2 && v.videoWidth===1920 &&
          v.paused!==play && Math.abs(v.currentTime-t)<(play?2:.05)}""",arg=[t,playing])
    def select(e):
        assert p.locator("a[data-episode][aria-current=true]").get_attribute("data-episode")==e
        assert p.is_visible("#notes-"+e) and not p.is_visible(".chapters")
        assert p.locator("video track").count()==1
        assert video.get_attribute("src")==f"series/{e}/film.mp4?v={episodes[int(e)]['sha256'][:8]}"
        assert video.evaluate("v=>v.paused")
    for ep in episodes:
        e=ep["id"]
        p.goto(base+"?episode="+e+"#series")
        select(e)
        video.press("Space")
        ready(0,True)
        video.evaluate("v=>v.pause()")
        p.click("#below")
        p.wait_for_function("()=>document.querySelector('video').textTracks[0].cues?.length>0")
        assert video.evaluate("v=>v.duration")==60
        video.evaluate("v=>v.currentTime=29.5")
        ready(29.5)
        p.wait_for_function("""()=>{const v=document.querySelector("video");const t=v.textTracks[0];
           return t.mode==='hidden' && document.querySelector('#caption-box').textContent===(t.activeCues[0]?.text||'')}""")
        p.locator(".cinema > div").first.screenshot(path=REPORT/("captions-"+e+".png"))
        video.evaluate("v=>v.textTracks[0].mode='showing'")
        p.wait_for_selector("#caption-box", state="hidden")
        assert p.locator("#notes-"+e+" .sources a").count()==len(ep["source_refs"])
        if e=="05":
            assert p.locator('#notes-05 a:text-is("Source notes")').get_attribute("href")=="sources.html#BucciEtAl2019"
            assert p.locator('#notes-05 a:text-is("Paper evidence")').get_attribute("href")=="paper.html#thm:exact-critical"
    results["films"]=9
    print("Checked playback and captions for all nine episodes",flush=True)
    p.goto(base+"?episode=00&t=79#series")
    select("00")
    p.click("#below")
    p.click("#next")
    select("01")
    assert p.is_visible("#caption-box")
    p.click("#prev")
    select("00")
    p.click("#directory")
    assert p.is_visible("#episodes") and not p.is_visible("video")
    p.click("[data-episode='03']")
    ready(0,True)
    video.evaluate("v=>v.pause()")
    select("03")
    p.go_back()
    assert p.is_visible("#episodes") and not p.is_visible("video")
    p.go_back()
    select("00")
    p.go_forward()
    p.go_forward()
    select("03")
    p.reload()
    select("03")
    p.click("#overview")
    assert "?t=0#film" in p.url and p.is_visible(".chapters") and video.evaluate("v=>v.paused")
    p.goto(base+"?episode=0&t=79#film")
    ready(102)
    assert p.locator("[data-time='102']").get_attribute("aria-current")=="time"
    assert video.evaluate("v=>v.duration===200")
    for old, new in ((21,43), (48,70), (79,102), (113,160), (143,63), (160,174), (140,160), (154,174)):
        p.goto(base+f"?t={old}#film")
        ready(new)
        assert p.url.endswith(f"?t={new}" + ("&cut=200" if new==160 else "") + "#film")
    results["legacy_readme_links"]=8
    for t in [0,16,43,70,102,140,160,174]:
        p.click(f"[data-time='{t}']")
        ready(t,True)
        video.evaluate("v=>v.pause()")
        assert p.url.endswith(f"?t={t}" + ("&cut=200" if t in (140,160) else "") + "#film")
    p.click("#close")
    assert p.is_visible("#watch") and not p.is_visible("video")
    p.click("#watch")
    ready(0,True)
    p.keyboard.press("Escape")
    assert not p.is_visible("video") and video.evaluate("v=>v.paused")
    for fragment in ("halving","limits"):
        p.click(f"#findings a[href='#{fragment}']")
        assert p.is_visible("#"+fragment+" details[open]")
        p.go_back()
        assert p.is_visible("#findings")
    results["overview_buttons"]=8
    print("Checked history, #watch, chapter jumps and priority",flush=True)
    for source in ["transcript","derivations"]:
        p.goto(base+source+".html")
        links=p.locator("a.cue").evaluate_all("ls=>ls.map(a=>a.href)")
        assert len(links)==8
        for link in links:
            p.goto(link)
            second=int(link.split("?t=")[-1].split("#")[0].split("&")[0])
            if second:ready(second)
            else:assert video.evaluate("v=>v.paused && v.currentTime===0")
    results["overview_reading_links"]=16
    for ep in episodes:
        e=ep["id"]
        p.goto(base+"episode-"+e+".html")
        link=p.locator('a[href*="at="]').last
        target=float(link.get_attribute("href").split("at=")[-1].split("#")[0])
        link.click()
        ready(target)
        select(e)
        p.locator("#notes-"+e+" a[href^='sources.html#']").first.click()
        p.locator("section:target a[href*='episode="+e+"']").first.click()
        select(e)
    results["source_round_trips"]=9
    p.goto(host+"/slow"+PROJECT+"?episode=03&at=22#series")
    p.click("#next")
    select("04")
    video.press("Space")
    ready(0,True)
    p.goto(host+"/slow"+PROJECT+"?t=79#film")
    ready(102)
    results["slow_seeks"]=True
    p.goto((DIST/"index.html").as_uri()+"?episode=02#series")
    p.click("#next")
    select("03")
    video.press("Space")
    ready(0,True)
    video.evaluate("v=>{v.pause();v.textTracks[0].mode='showing'}")
    p.wait_for_function("()=>document.querySelector('video').textTracks[0].cues?.length>0")
    p.close()
    print("Checked both reading pages, literature links, slow loads and file playback",flush=True)
    missing=fresh(browser,fault=True)
    missing.goto(host+"/missing"+PROJECT+"?episode=03&at=2#series")
    missing.wait_for_selector("#media-status")
    assert missing.locator("#notes-03 a[download]").count()>=2
    missing.close()
    static=fresh(browser,scripts=False)
    static.goto(base)
    assert static.locator("video").count()==1 and static.locator(".movies a[download]").count()==9
    assert static.locator(".rx-trades tbody tr").count()==3
    assert static.is_visible("#demo polyline") and static.is_visible("video") and static.is_visible("#trades")
    assert static.locator("a[href='paper.html']").first.is_visible()
    assert static.locator("a[download][href='paper.pdf']").first.is_visible()
    static.close()
    results["fallbacks"]=["offline captions","missing film","disabled JavaScript"]


if __name__=="__main__":
    import sys
    REPORT.mkdir(exist_ok=True,parents=True)
    with origin() as site, sync_playwright() as pw:
        b=pw.chromium.launch(channel="chrome",headless=True)
        try:
            results["Chrome"]=b.version
            for fn in [experiments,playback,layouts]:
                if not sys.argv[1:] or fn.__name__ in sys.argv[1:]:
                    fn(b,site if fn==playback else site+PROJECT)
            assert not errors,errors[:8]
            results["errors"]=errors
            if not sys.argv[1:]:
                (REPORT/"browser.json").write_text(json.dumps(results,indent=2,ensure_ascii=False)+"\n",encoding="utf8")
            print("PASS",list(results))
        finally:
            b.close()
