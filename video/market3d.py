"""Blender 4.5 / Cycles animated price sculptures for the 180-second film.

Run with bpy in a separate interpreter. Blender's bundled NumPy need not
match Manim's. Each motion frame is driven by model evaluations. No GUI.
"""
from pathlib import Path
import os, sys, math, time, hashlib, json, argparse
import bpy
import numpy as np
from mathutils import Vector
import global_paths

ROOT=Path(__file__).resolve().parent
CACHE=ROOT/"build"/"short"/"3d"
CACHE.mkdir(exist_ok=True,parents=True)
RATE=24
WIDTH,HEIGHT=1440,640
UNIT=135
BASE=582
PITCH=math.radians(14)
LIFT=164
HEIGHTS={"Halving":LIFT,"Nine":LIFT,"Bands":310}
FPS=24
mint="#50E2C7"
amber="#FFB358"
OUT=ROOT/"Ten-assets.blend"

def tracks():
    """Slow down the brief changes of direction in the two radial trials.
    The rolling session clock remains affine in time inside each session.
    """
    rows=[]
    for label,d,count in [("Halving",global_paths.halving(),191),
                          ("Nine",global_paths.severe(),107),
                          ("Bands",global_paths.rolling(),311)]:
        values=np.array(d["prices"])
        dates=np.array(d["t"])
        if label=="Bands":
            m=dates/40
            progress=np.r_[np.linspace(0,.5,167),np.linspace(.5,1,145)[1:]]
        else:
            displacement=np.r_[0.,np.cumsum(np.max(np.abs(np.diff(values,axis=0)),axis=1))]
            m=.34*dates/dates[-1]+.66*displacement/displacement[-1]
            progress=np.linspace(0,1,count)
        assert len(progress)==count
        times=np.interp(progress,m,dates)
        samples=np.column_stack([np.interp(times,dates,col) for col in values.T])
        assert samples.min()>0 and np.allclose(samples[-1],d["terminal"])
        if label=="Bands":
            assert np.allclose(samples[166,:5],.75)
        rows.append(dict(name=label,prices=samples,times=times))
    return rows


def color(hexcode,f=1):
    def channel(s):
        u=int(s,16)/255
        return (u/12.92 if u<=.04045 else ((u+.055)/1.055)**2.4)*f
    return [channel(hexcode[i:i+2]) for i in (1,3,5)]+[1]


def setup(samples):
    bpy.ops.wm.read_factory_settings(use_empty=True)
    scene=bpy.context.scene
    scene.name="Ten prices"
    scene.render.engine="CYCLES"
    scene.cycles.device="CPU"
    scene.cycles.samples=samples
    scene.cycles.max_bounces=0
    scene.cycles.use_denoising=False
    scene.cycles.use_adaptive_sampling=False
    scene.cycles.seed=11
    scene.render.threads_mode="FIXED"
    scene.render.threads=8
    scene.render.use_persistent_data=True
    scene.render.resolution_x=WIDTH
    scene.render.resolution_y=HEIGHT
    scene.render.resolution_percentage=100
    scene.render.fps=FPS
    scene.render.film_transparent=True
    scene.render.image_settings.file_format="PNG"
    scene.render.image_settings.color_mode="RGBA"
    scene.render.image_settings.compression=8
    scene.render.dither_intensity=0
    scene.view_settings.view_transform="Standard"
    scene.world=bpy.data.worlds.new("Black")
    scene.world.color=(0,0,0)
    camera=bpy.data.cameras.new("Fixed orthographic camera")
    obj=bpy.data.objects.new(camera.name,camera)
    scene.collection.objects.link(obj)
    camera.type="ORTHO"
    camera.ortho_scale=WIDTH/UNIT
    obj.rotation_euler=(math.pi/2-PITCH,0,0)
    obj.location=(0,-26*math.cos(PITCH),26*math.sin(PITCH)+(BASE-HEIGHT/2)/(UNIT*math.cos(PITCH)))
    scene.camera=obj
    return scene


def material(name):
    """View-independent emissive facets keep equal heights comparable."""
    mat=bpy.data.materials.new(name)
    mat.use_nodes=True
    tree=mat.node_tree
    tree.nodes.clear()
    output=tree.nodes.new("ShaderNodeOutputMaterial")
    emission=tree.nodes.new("ShaderNodeEmission")
    tree.links.new(emission.outputs[0],output.inputs[0])
    emission.location=(-225,0)
    return mat,emission.inputs[0]


def animate(scene,sets):
    # All bases lie on the same plane. Orthographic height is linear in price.
    # The small bevel is part of the unit mesh, keeping the original endpoints.
    bars=[]
    mats={}
    for i in range(10):
        group="Targets" if i<5 else ("Middle" if i<9 else "Tenth")
        if group not in mats:
            mats[group]=[material(group+" "+n) for n in ("Front","Side","Top","Edge")]
        bpy.ops.mesh.primitive_cube_add(size=1)
        ob=bpy.context.object
        ob.name="Asset "+str(i+1).zfill(2)
        for v in ob.data.vertices:
            v.co.x*=.644
            v.co.y*=.484
            v.co.z+=.5
        for mat,plug in mats[group]: ob.data.materials.append(mat)
        for face in ob.data.polygons:
            face.material_index=2 if face.normal.z>.5 else (1 if abs(face.normal.x)>.5 else 0)
        # Front and side edges have different luminance under a fixed stylized light.
        ob.location=(i-4.5,0,0)
        ob.rotation_euler.z=math.radians(-26)
        bevel=ob.modifiers.new("Fine rim","BEVEL")
        bevel.width=.009
        bevel.segments=2
        bevel.material=3
        bars.append(ob)
    frame=1
    lookup={}
    for d in sets:
        name=d["name"]
        scene.timeline_markers.new(name,frame=frame)
        lookup[name]=dict(first=frame,count=len(d["prices"]),pixels_per_unit=HEIGHTS[name],times=d["times"].tolist())
        for group,slots in mats.items():
            gold=(name=="Bands" and group!="Targets") or (name=="Nine" and group=="Tenth")
            col=amber if gold else mint
            for j,(_,plug) in enumerate(slots):
                plug.default_value=color(col,[.62,.235,1.15,.96][j])
                plug.keyframe_insert("default_value",frame=frame)
        for row in d["prices"]:
            for index,ob in enumerate(bars):
                ob.scale.z=float(row[index])*HEIGHTS[name]/(UNIT*math.cos(PITCH))
                ob.keyframe_insert("scale",index=2,frame=frame)
            frame+=1
    for ob in bars:
        for curve in ob.animation_data.action.fcurves:
            for key in curve.keyframe_points: key.interpolation="LINEAR"
    for slots in mats.values():
        for mat,_ in slots:
            for curve in mat.node_tree.animation_data.action.fcurves:
                for key in curve.keyframe_points: key.interpolation="CONSTANT"
    scene.frame_start=1
    scene.frame_end=frame-1
    total=0
    max_err=0
    for d in sets:
        for row in d["prices"]:
            total+=1
            scene.frame_set(total)
            actual=np.array([ob.scale.z*UNIT*math.cos(PITCH)/HEIGHTS[d["name"]] for ob in bars])
            max_err=max(max_err,float(np.max(np.abs(row-actual))))
    assert max_err<1e-6
    print("Geometry matches",total*10,"model samples. Max abs error",max_err,flush=True)
    scene.frame_set(1)
    return lookup,max_err


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--test",action="store_true")
    parser.add_argument("--samples",type=int,default=5)
    parser.add_argument("--resume",action="store_true")
    args=parser.parse_args()
    start=time.time()
    scene=setup(args.samples)
    sets=tracks()
    lookup,err=animate(scene,sets)
    count=scene.frame_end
    details=dict(pid=os.getpid(),argv=sys.argv,start=time.strftime("%Y-%m-%dT%H:%M:%S%z"),
                 engine="Blender "+bpy.app.version_string+" / Cycles CPU",
                 samples=args.samples,frames=count,tracks=lookup,max_height_error=err,
                 inputs={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in (Path(__file__),ROOT/"global_paths.py")},
                 resume="market3d.py --resume with same inputs",exit="normal exit after final PNG",test=args.test)
    log=CACHE/("sample.json" if args.test else "render.json")
    log.write_text(json.dumps(details,indent=2),encoding="utf8")
    if not args.test:
        scene.render.filepath="//build/short/3d/"
        bpy.context.preferences.filepaths.save_version=0
        bpy.ops.wm.save_as_mainfile(filepath=str(OUT),compress=True)
    frames=[1,71,191,298,465,609] if args.test else range(1,count+1)
    for k in frames:
        png=CACHE/f"{k:04d}.png"
        if args.resume and png.is_file() and png.stat().st_size>1024: continue
        scene.frame_set(k)
        scene.render.filepath=str(png)
        bpy.ops.render.render(write_still=True)
        if k%24==0 or args.test:
            print("Cycles",k,round(time.time()-start,2),flush=True)
    details.update(seconds=round(time.time()-start,2),status="PASS")
    log.write_text(json.dumps(details,indent=2),encoding="utf8")
    print("PASS",len(frames),"frames",details["seconds"],"seconds",flush=True)

if __name__=="__main__":
    main()
