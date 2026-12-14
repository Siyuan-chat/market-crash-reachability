"""Reopen the saved Blender scene and verify all ten animated price tracks."""
import hashlib, json
import bpy
from market3d import OUT,ROOT,CACHE,tracks,HEIGHTS,UNIT,PITCH,math,np

def validate():
    bpy.ops.wm.open_mainfile(filepath=str(OUT),load_ui=False,use_scripts=False)
    scene=bpy.context.scene
    assert scene.camera.data.type=="ORTHO" and scene.render.fps==24
    assert scene.render.engine=="CYCLES"
    bars=[scene.objects[f"Asset {i:02}"] for i in range(1,11)]
    assert all(ob.type=="MESH" and ob.animation_data for ob in bars)
    index=0
    errors=[]
    summary={}
    for series in tracks():
        name=series["name"]
        data=series["prices"]
        assert scene.timeline_markers[name].frame==index+1
        for prices in data:
            index+=1
            scene.frame_set(index)
            heights=np.array([ob.scale.z*UNIT*math.cos(PITCH)/HEIGHTS[name] for ob in bars])
            errors.append(float(np.max(np.abs(heights-prices))))
        summary[name]=dict(frames=len(data),close=data[-1].tolist())
    assert scene.frame_start==1 and scene.frame_end==index==609
    assert max(errors)<1e-6
    evidence=dict(sha256=hashlib.sha256(OUT.read_bytes()).hexdigest(),engine="Blender "+bpy.app.version_string,
                  camera=scene.camera.data.type,frames=index,price_samples=10*index,series=summary,
                  max_price_difference=max(errors))
    (CACHE/"reopened.json").write_text(json.dumps(evidence,indent=2)+"\n",encoding="utf8")
    print("PASS",evidence["engine"],index,"frames",10*index,"prices",max(errors))
if __name__=="__main__":
    validate()
