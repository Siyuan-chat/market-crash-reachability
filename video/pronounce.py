"""Create an editable UK English pronunciation score. No text is sent over the network."""
import json
from pathlib import Path
import espeakng_loader
from phonemizer import phonemize
from phonemizer.backend.espeak.wrapper import EspeakWrapper
from kokoro_onnx.config import DEFAULT_VOCAB

root=Path(__file__).resolve().parent

def expand(s):
    # Preserve the displayed precision. A is a ticker here, not an article.
    for token,spoken in [
        ("16%","sixteen percent"), ("20 cents","twenty cents"), ("asset A ","asset Ay "),
        ("B’s","Bee's"), ("1.18","one point one eight"),
        ("82%","eighty two percent"), ("3.3%","three point three percent"),
        ("90%","ninety percent"), ("25%","twenty five percent"),
        ("56%","fifty six percent"), ("1","one")
    ]:
        s=s.replace(token,spoken)
    assert not any(c.isdigit() for c in s)
    return s

if __name__=="__main__":
    EspeakWrapper.set_data_path(espeakng_loader.get_data_path())
    EspeakWrapper.set_library(espeakng_loader.get_library_path())
    cues=[line for ch in json.loads((root/"timing.json").read_text(encoding="utf8")) for line in ch["lines"]]
    texts=list(map(expand,cues))
    phones=phonemize(texts,language="en-gb",preserve_punctuation=True,with_stress=True,strip=True)
    score=[]
    for i,(line,spoken,p) in enumerate(zip(cues,texts,phones,strict=True),1):
        p=''.join(c for c in p if c in DEFAULT_VOCAB).strip()
        if "asset A " in line:
            p=p.replace("ˈasɛt ˈaɪ","ˈasɛt ˈeɪ")
        if "previous close." in line or "assets close" in line:
            p=p.replace("klˈəʊs","klˈəʊz")
        score.append(dict(caption=line,spoken=spoken,ipa=p))
    (root/"pronunciation.json").write_text(json.dumps(score,ensure_ascii=False,indent=2)+"\n",encoding="utf8",newline="\n")
    print(len(score),"pronunciations written")
