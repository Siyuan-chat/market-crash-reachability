"""One source for the proof-led visual edit, narration manuscript and subtitles."""
import json
from pathlib import Path

ROOT=Path(__file__).resolve().parent
FPS=24

def wrap(text):
    if len(text)<=57:
        return text
    words=[i for i,ch in enumerate(text) if ch==' ' and max(i,len(text)-i-1)<=55]
    def penalty(i):
        return abs(len(text)-2*i)-(22 if text[i-1] in '.,?!' else 0)+(10 if text[:i].split()[-1].lower() in ['a','the','and','of','to','on','in','for','its','that'] else 0)
    i=min(words,key=penalty)
    return text[:i]+"\n"+text[i+1:]

def timeline():
    cues=[]
    tick=0
    for raw in (ROOT/"story.txt").read_text(encoding="utf8").splitlines():
        if raw.startswith("# "):
            cues.append(dict(title=raw[2:],start=tick,cues=[],lines=[]))
        elif raw.strip():
            n,line=raw.split("  ",1)
            stop=tick+int(n)*FPS
            row=cues[-1]
            row["lines"].append(line)
            row["cues"].append([round((tick+4)/FPS,3),round((stop-3)/FPS,3)])
            row["end"]=stop
            tick=stop
    assert tick==188*FPS
    return cues

def timecode(t,long=False):
    s,ms=divmod(round(t*1000),1000)
    m,s=divmod(s,60)
    return f"00:{m:02}:{s:02},{ms:03}" if long else f"{m:02}:{s:02}"

def write():
    data=timeline()
    copy=["# When Can Markets Crash Without News?","English narration"]
    subtitles=[]
    peak=0
    for row in data:
        copy.append(f"## {timecode(row['start']/FPS)}  {row['title']}")
        copy.append(' '.join(row["lines"]))
        for line,(a,b) in zip(row["lines"],row["cues"],strict=True):
            peak=max(peak,len(line)/(b-a))
            subtitles.append(f"{len(subtitles)+1}\n{timecode(a,True)} --> {timecode(b,True)}\n{wrap(line)}")
    for file,body in [("English.srt","\n\n".join(subtitles)+"\n"),("Narration.md","\n\n".join(copy)),
                      ("timing.json",json.dumps(data,indent=2,ensure_ascii=False))]:
        (ROOT/file).write_text(body+"\n",encoding="utf8",newline="\n")
    print("duration",data[-1]["end"]/FPS,"s",len(data),"chapters",len(subtitles),"captions, max",round(peak,2),"characters/s")
    print("Words",sum(len(s.split())for row in data for s in row["lines"]))
    print([r["start"]/FPS for r in data])

if __name__=="__main__":
    write()
