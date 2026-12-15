"""Reuse isolated Cycles layers or render the supplied keyframes with Blender 4.5.3."""
from pathlib import Path
import hashlib, json,sys,shutil
HERE=Path(__file__).resolve().parent
video=HERE.parent
dest=video.parent/'build'/'series'/'columns'
dest.mkdir(exist_ok=True,parents=True)
scene=video/'Ten-assets.blend'
report=json.loads((video/'verification.json').read_text('utf8'))
digest=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert digest(scene)==report['assets'][scene.name]['sha256']
reuse='--reuse' in sys.argv
if reuse:
    from PIL import Image
    cache=video/'build'/'short'/'3d'
    record=json.loads((cache/'render.json').read_text('utf8'))
    assert record['status']=='PASS' and not record['test']
    assert json.loads((cache/'reopened.json').read_text('utf8'))==report['blender']
    for name,h in record['inputs'].items():assert digest(video/name)==h
else:
    import bpy
    bpy.ops.wm.open_mainfile(filepath=str(scene),use_scripts=False,load_ui=False)
    project=bpy.context.scene
    assert project.frame_start==1 and project.frame_end==609
for n in range(1,610):
    path=dest/f'{n:04d}.png'
    if reuse:
        orig=cache/path.name
        with Image.open(orig) as im:
            assert im.size==(1440,640) and im.mode=='RGBA'
            im.verify()
        shutil.copyfile(orig,path)
    else:
        project.frame_set(n)
        project.render.filepath=str(path)
        bpy.ops.render.render(write_still=True)
print('PASS 609 isolated column layers')
