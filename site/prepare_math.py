"""Install the pinned KaTeX build dependency without a package manager or install hooks."""
import hashlib
from pathlib import Path
import re
import tarfile
from urllib.request import urlopen

BUILD = Path(__file__).resolve().parents[1] / 'build'
CACHE = BUILD / 'katex-0.16.22.tgz'
DIGEST = 'e9e0d167db3175481cbadaff38e8d90b130f6a3ddb451a47e43c577fd511f365'


def prepare():
    BUILD.mkdir(exist_ok=True)
    if not CACHE.exists():
        url = 'https://registry.npmjs.org/katex/-/' + CACHE.name
        with urlopen(url, timeout=60) as response:
            payload = response.read()
        if hashlib.sha256(payload).hexdigest() != DIGEST:
            raise ValueError('Unexpected KaTeX package')
        CACHE.write_bytes(payload)
    if hashlib.sha256(CACHE.read_bytes()).hexdigest() != DIGEST:
        raise ValueError('Invalid cached KaTeX package')
    target = BUILD / 'katex'
    (target / 'fonts').mkdir(exist_ok=True, parents=True)
    with tarfile.open(CACHE) as bundle:
        for item in bundle:
            if item.name == 'package/LICENSE':
                out = target / 'LICENSE.txt'
            elif re.fullmatch(r'package/dist/(katex\.min\.(js|css)|fonts/KaTeX_[A-Za-z0-9_-]+\.woff2)', item.name):
                out = target / item.name.removeprefix('package/dist/')
            else:
                continue
            if not item.isfile():
                raise ValueError(item.name)
            out.write_bytes(bundle.extractfile(item).read())
    print('Verified KaTeX 0.16.22 and extracted its renderer, fonts, stylesheet and license')


if __name__ == '__main__':
    prepare()
