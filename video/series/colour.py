"""Set the H.264 VUI and the MP4 colour box consistently, without transcoding."""
from pathlib import Path
import subprocess
from imageio_ffmpeg import get_ffmpeg_exe
import av
def finish(source,target):
    out=source.with_suffix('.709.mp4')
    subprocess.run([get_ffmpeg_exe(),'-y','-v','error','-i',str(source),'-c','copy',
        '-bsf:v','h264_metadata=colour_primaries=1:transfer_characteristics=1:matrix_coefficients=1',
        '-color_primaries','bt709','-color_trc','bt709','-colorspace','bt709','-movflags','+faststart',str(out)],check=True)
    with av.open(str(out)) as movie:
        v=movie.streams.video[0].codec_context
        assert (v.colorspace,v.color_trc,v.color_primaries)==(1,1,1)
    out.replace(target)
if __name__=='__main__':
    import sys
    root=Path(__file__).resolve().parent
    for e in sys.argv[1:]:
        assert e in [f'{i:02d}' for i in range(9)]
        f=root/e/'film.mp4'
        tmp=root.parents[1]/'build'/'series'/(e+'.original.mp4')
        import shutil
        shutil.copyfile(f,tmp)
        finish(tmp,f)
        print('PASS EP'+e)
