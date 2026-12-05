"""Small Blender helpers shared by scene.py and robots.py: meshes, materials,
lights, look rotations, two-bone IK and Poly Haven loaders."""

import math
import os

import bpy
import bmesh
from mathutils import Matrix, Vector


def smooth(x):
    x = max(0.0, min(1.0, x))
    return x * x * (3 - 2 * x)


def lerp(a, b, k):
    return a + (b - a) * k


def vlerp(a, b, k):
    return Vector(a).lerp(Vector(b), k)


def ramp(t, t0, t1):
    return smooth((t - t0) / (t1 - t0)) if t1 > t0 else float(t >= t0)


def pulse(t, a, b, fade=0.25):
    """1 inside [a, b], easing in and out over `fade`."""
    return ramp(t, a - fade, a) * (1 - ramp(t, b, b + fade))


def link(obj, coll=None):
    (coll or bpy.context.scene.collection).objects.link(obj)
    return obj


def mesh_obj(name, bm, mat=None, smooth_shade=False):
    me = bpy.data.meshes.new(name)
    bm.to_mesh(me)
    bm.free()
    ob = link(bpy.data.objects.new(name, me))
    if mat:
        ob.data.materials.append(mat)
    if smooth_shade:
        for p in ob.data.polygons:
            p.use_smooth = True
    return ob


def bevel(ob, width, segments=3, angle=40):
    m = ob.modifiers.new("bevel", "BEVEL")
    m.width = width
    m.segments = segments
    m.limit_method = "ANGLE"
    m.angle_limit = math.radians(angle)
    m.harden_normals = False
    ob.data.polygons.foreach_set("use_smooth", [True] * len(ob.data.polygons))
    if hasattr(ob.data, "set_sharp_from_angle"):
        ob.data.set_sharp_from_angle(angle=math.radians(angle))
    return ob


def box(name, size, loc, mat=None, bev=0.0, seg=3):
    bm = bmesh.new()
    bmesh.ops.create_cube(bm, size=1.0)
    bmesh.ops.scale(bm, vec=size, verts=bm.verts)
    ob = mesh_obj(name, bm, mat)
    ob.location = loc
    if bev:
        bevel(ob, bev, seg)
    return ob


def sphere(name, r, loc, mat=None, seg=48, rings=24, scale=(1, 1, 1)):
    bm = bmesh.new()
    bmesh.ops.create_uvsphere(bm, u_segments=seg, v_segments=rings, radius=r)
    ob = mesh_obj(name, bm, mat, smooth_shade=True)
    ob.location = loc
    ob.scale = scale
    return ob


def cylinder(name, r, depth, loc, mat=None, seg=40, rot=(0, 0, 0), r2=None, bev=0.0):
    bm = bmesh.new()
    bmesh.ops.create_cone(bm, cap_ends=True, segments=seg, radius1=r, radius2=r if r2 is None else r2, depth=depth)
    ob = mesh_obj(name, bm, mat, smooth_shade=True)
    ob.location = loc
    ob.rotation_euler = rot
    if bev:
        bevel(ob, bev, 2, angle=50)
    return ob


def segment(name, r0, r1, length, mat, seg=32):
    """A tapered rod from the origin along +Z: an arm or a leg segment."""
    bm = bmesh.new()
    bmesh.ops.create_cone(bm, cap_ends=True, segments=seg, radius1=r0, radius2=r1, depth=length)
    bmesh.ops.translate(bm, vec=(0, 0, length / 2), verts=bm.verts)
    ob = mesh_obj(name, bm, mat, smooth_shade=True)
    bevel(ob, min(r0, r1) * 0.35, 2, angle=50)
    return ob


def torus(name, R, r, loc, mat=None, rot=(0, 0, 0), seg=64, mseg=16):
    bm = bmesh.new()
    for i in range(seg):
        a = 2 * math.pi * i / seg
        for j in range(mseg):
            b = 2 * math.pi * j / mseg
            bm.verts.new(((R + r * math.cos(b)) * math.cos(a), (R + r * math.cos(b)) * math.sin(a), r * math.sin(b)))
    bm.verts.ensure_lookup_table()
    for i in range(seg):
        for j in range(mseg):
            a = i * mseg + j
            b = ((i + 1) % seg) * mseg + j
            c = ((i + 1) % seg) * mseg + (j + 1) % mseg
            d = i * mseg + (j + 1) % mseg
            bm.faces.new((bm.verts[a], bm.verts[b], bm.verts[c], bm.verts[d]))
    ob = mesh_obj(name, bm, mat, smooth_shade=True)
    ob.location = loc
    ob.rotation_euler = rot
    return ob


def plane(name, w, h, mat=None, loc=(0, 0, 0)):
    """A w x h plane in XZ facing -Y, with 0..1 UVs (u along +X, v along +Z)."""
    me = bpy.data.meshes.new(name)
    me.from_pydata([(-w / 2, 0, -h / 2), (w / 2, 0, -h / 2), (w / 2, 0, h / 2), (-w / 2, 0, h / 2)], [], [(0, 1, 2, 3)])
    uv = me.uv_layers.new(name="UVMap")
    for i, c in enumerate([(0, 0), (1, 0), (1, 1), (0, 1)]):
        uv.data[i].uv = c
    ob = link(bpy.data.objects.new(name, me))
    if mat:
        me.materials.append(mat)
    ob.location = loc
    return ob


def empty(name, loc=(0, 0, 0)):
    ob = link(bpy.data.objects.new(name, None))
    ob.location = loc
    ob.empty_display_size = 0.05
    return ob


def parent(child, par):
    child.parent = par
    child.matrix_parent_inverse = Matrix.Identity(4)
    return child


def text_obj(name, body, size, mat, font_path, align="CENTER", extrude=0.0):
    cu = bpy.data.curves.new(name, "FONT")
    cu.body = body
    cu.size = size
    cu.align_x = align
    cu.align_y = "CENTER"
    cu.extrude = extrude
    if font_path and os.path.exists(font_path):
        cu.font = bpy.data.fonts.load(font_path, check_existing=True)
    ob = link(bpy.data.objects.new(name, cu))
    ob.data.materials.append(mat)
    return ob


# ---------------------------------------------------------------- materials

def nodes_mat(name):
    m = bpy.data.materials.new(name)
    m.use_nodes = True
    nt = m.node_tree
    nt.nodes.clear()
    out = nt.nodes.new("ShaderNodeOutputMaterial")
    return m, nt, out


def principled(name, color, rough=0.5, metal=0.0, coat=0.0, emit=None, strength=0.0, spec=0.5):
    m, nt, out = nodes_mat(name)
    b = nt.nodes.new("ShaderNodeBsdfPrincipled")
    b.inputs["Base Color"].default_value = (*color, 1)
    b.inputs["Roughness"].default_value = rough
    b.inputs["Metallic"].default_value = metal
    if "Specular IOR Level" in b.inputs:
        b.inputs["Specular IOR Level"].default_value = spec
    if coat:
        b.inputs["Coat Weight"].default_value = coat
        b.inputs["Coat Roughness"].default_value = 0.08
    if emit:
        b.inputs["Emission Color"].default_value = (*emit, 1)
        b.inputs["Emission Strength"].default_value = strength
    nt.links.new(b.outputs[0], out.inputs[0])
    return m


def noise_rough(m, scale=30.0, lo=0.25, hi=0.55, bump=0.08):
    """Break up a principled material's roughness with noise and add a faint bump."""
    nt = m.node_tree
    b = nt.nodes["Principled BSDF"]
    n = nt.nodes.new("ShaderNodeTexNoise")
    n.inputs["Scale"].default_value = scale
    n.inputs["Detail"].default_value = 8.0
    mr = nt.nodes.new("ShaderNodeMapRange")
    mr.inputs["To Min"].default_value = lo
    mr.inputs["To Max"].default_value = hi
    nt.links.new(n.outputs["Fac"], mr.inputs["Value"])
    nt.links.new(mr.outputs["Result"], b.inputs["Roughness"])
    if bump:
        bp = nt.nodes.new("ShaderNodeBump")
        bp.inputs["Strength"].default_value = bump
        nt.links.new(n.outputs["Fac"], bp.inputs["Height"])
        nt.links.new(bp.outputs["Normal"], b.inputs["Normal"])
    return m


def emissive(name, color, strength, by_object=False, blend=False):
    """Pure emission. by_object: colour from the object's colour and strength
    scaled by its alpha, so one material serves many lamps. blend: alpha also
    fades it to transparent."""
    m, nt, out = nodes_mat(name)
    e = nt.nodes.new("ShaderNodeEmission")
    if by_object:
        oi = nt.nodes.new("ShaderNodeObjectInfo")
        mul = nt.nodes.new("ShaderNodeMath")
        mul.operation = "MULTIPLY"
        mul.inputs[1].default_value = strength
        nt.links.new(oi.outputs["Color"], e.inputs["Color"])
        nt.links.new(oi.outputs["Alpha"], mul.inputs[0])
        nt.links.new(mul.outputs[0], e.inputs["Strength"])
        if blend:
            # additive: light over what is behind, never hiding it
            tr = nt.nodes.new("ShaderNodeBsdfTransparent")
            add = nt.nodes.new("ShaderNodeAddShader")
            nt.links.new(tr.outputs[0], add.inputs[0])
            nt.links.new(e.outputs[0], add.inputs[1])
            nt.links.new(add.outputs[0], out.inputs[0])
            _blended(m)
            return m
    else:
        e.inputs["Color"].default_value = (*color, 1)
        e.inputs["Strength"].default_value = strength
    nt.links.new(e.outputs[0], out.inputs[0])
    return m


def _blended(m):
    if hasattr(m, "surface_render_method"):
        m.surface_render_method = "BLENDED"
    elif hasattr(m, "blend_method"):
        m.blend_method = "BLEND"
    if hasattr(m, "use_transparency_overlap"):
        m.use_transparency_overlap = False


def glow_lit(name, color, rough=0.3, strength=6.0):
    """A lit surface (plastic or glass) whose emission colour and strength come
    from the object's colour: status lights, eyes, light strips."""
    m, nt, out = nodes_mat(name)
    b = nt.nodes.new("ShaderNodeBsdfPrincipled")
    b.inputs["Base Color"].default_value = (*color, 1)
    b.inputs["Roughness"].default_value = rough
    oi = nt.nodes.new("ShaderNodeObjectInfo")
    mul = nt.nodes.new("ShaderNodeMath")
    mul.operation = "MULTIPLY"
    mul.inputs[1].default_value = strength
    nt.links.new(oi.outputs["Color"], b.inputs["Emission Color"])
    nt.links.new(oi.outputs["Alpha"], mul.inputs[0])
    nt.links.new(mul.outputs[0], b.inputs["Emission Strength"])
    nt.links.new(b.outputs[0], out.inputs[0])
    return m


def image(path, non_color=False):
    img = bpy.data.images.load(path, check_existing=True)
    if non_color:
        img.colorspace_settings.name = "Non-Color"
    return img


def pbr(name, tex_dir, asset, res, scale=1.0, tint=(1, 1, 1), rough=(0.0, 1.0), normal=1.0, coords="Object",
        maps=("diff", "nor_gl", "rough"), rot=0.0, metal=0.0):
    """A Poly Haven texture set, box-projected (or on UVs with coords='UV')."""
    m, nt, out = nodes_mat(name)
    b = nt.nodes.new("ShaderNodeBsdfPrincipled")
    b.inputs["Metallic"].default_value = metal
    tc = nt.nodes.new("ShaderNodeTexCoord")
    mp = nt.nodes.new("ShaderNodeMapping")
    mp.inputs["Scale"].default_value = (scale, scale, scale)
    mp.inputs["Rotation"].default_value = (0, 0, rot)
    nt.links.new(tc.outputs[coords], mp.inputs["Vector"])

    def tex(m_, non_color):
        t = nt.nodes.new("ShaderNodeTexImage")
        t.image = image(os.path.join(tex_dir, asset, f"{asset}_{m_}_{res}.jpg"), non_color)
        if coords != "UV":
            t.projection = "BOX"
            t.projection_blend = 0.25
        nt.links.new(mp.outputs[0], t.inputs["Vector"])
        return t

    if "diff" in maps:
        d = tex("diff", False)
        mul = nt.nodes.new("ShaderNodeMix")
        mul.data_type = "RGBA"
        mul.blend_type = "MULTIPLY"
        mul.inputs["Factor"].default_value = 1.0
        nt.links.new(d.outputs["Color"], mul.inputs["A"])
        mul.inputs["B"].default_value = (*tint, 1)
        nt.links.new(mul.outputs["Result"], b.inputs["Base Color"])
    else:
        b.inputs["Base Color"].default_value = (*tint, 1)
    if "rough" in maps:
        r = tex("rough", True)
        mr = nt.nodes.new("ShaderNodeMapRange")
        mr.inputs["To Min"].default_value = rough[0]
        mr.inputs["To Max"].default_value = rough[1]
        nt.links.new(r.outputs["Color"], mr.inputs["Value"])
        nt.links.new(mr.outputs["Result"], b.inputs["Roughness"])
    if "nor_gl" in maps and normal:
        n = tex("nor_gl", True)
        nm = nt.nodes.new("ShaderNodeNormalMap")
        nm.inputs["Strength"].default_value = normal
        nt.links.new(n.outputs["Color"], nm.inputs["Color"])
        nt.links.new(nm.outputs["Normal"], b.inputs["Normal"])
    nt.links.new(b.outputs[0], out.inputs[0])
    return m


def import_gltf(path, name):
    """Import a glTF; returns a root empty holding all of it."""
    before = set(bpy.data.objects)
    bpy.ops.import_scene.gltf(filepath=path)
    new = [o for o in bpy.data.objects if o not in before]
    root = empty(name)
    for o in new:
        if o.parent is None:
            o.parent = root
    return root


# ---------------------------------------------------------------- lights

def area_light(name, loc, target, size, color, energy, size_y=None, spread=None):
    ld = bpy.data.lights.new(name, "AREA")
    ld.shape = "RECTANGLE" if size_y else "SQUARE"
    ld.size = size
    if size_y:
        ld.size_y = size_y
    ld.color = color
    ld.energy = energy
    if spread is not None:
        ld.spread = spread
    ob = link(bpy.data.objects.new(name, ld))
    ob.location = loc
    ob.rotation_euler = look_rot(loc, target)
    return ob


def spot_light(name, loc, target, color, energy, angle=50, blend=0.4, radius=0.05):
    ld = bpy.data.lights.new(name, "SPOT")
    ld.color = color
    ld.energy = energy
    ld.spot_size = math.radians(angle)
    ld.spot_blend = blend
    ld.shadow_soft_size = radius
    ob = link(bpy.data.objects.new(name, ld))
    ob.location = loc
    ob.rotation_euler = look_rot(loc, target)
    return ob


def point_light(name, loc, color, energy, radius=0.05):
    ld = bpy.data.lights.new(name, "POINT")
    ld.color = color
    ld.energy = energy
    ld.shadow_soft_size = radius
    ob = link(bpy.data.objects.new(name, ld))
    ob.location = loc
    return ob


# ---------------------------------------------------------------- geometry of motion

def look_rot(pos, target):
    d = Vector(target) - Vector(pos)
    return d.to_track_quat("-Z", "Y").to_euler()


def face_euler(v, roll=0.0):
    """Euler (XYZ) turning a part whose front is -Y to face direction v."""
    v = Vector(v)
    yaw = math.atan2(v.x, -v.y)
    pitch = math.atan2(-v.z, math.hypot(v.x, v.y))
    return (pitch, roll, yaw)


def orient(ob, a, b):
    """Point a +Z rod from a to b (no scaling)."""
    d = Vector(b) - Vector(a)
    ob.location = a
    ob.rotation_euler = d.to_track_quat("Z", "Y").to_euler()


def ik2(S, T, a, b, pole):
    """Two-bone IK: shoulder S, target T, lengths a and b; the elbow bends toward pole."""
    S, T = Vector(S), Vector(T)
    d = T - S
    L = max(1e-4, min(d.length, a + b - 1e-4))
    u = d.normalized()
    cos_a = max(-1.0, min(1.0, (a * a + L * L - b * b) / (2 * a * L)))
    p = Vector(pole) - u * Vector(pole).dot(u)
    if p.length < 1e-6:
        p = Vector((0, 0, -1)) - u * (-u.z)
    p.normalize()
    E = S + u * (a * cos_a) + p * (a * math.sqrt(max(0.0, 1 - cos_a * cos_a)))
    return E, S + u * L


def catmull(p0, p1, p2, p3, u):
    return 0.5 * ((2 * p1) + (p2 - p0) * u + (2 * p0 - 5 * p1 + 4 * p2 - p3) * u * u + (3 * p1 - p0 - 3 * p2 + p3) * u ** 3)


def spline(keys, t, ease=True):
    """keys: [(t, value...)], values Vectors or floats; Catmull-Rom through all keys."""
    t0, t1 = keys[0][0], keys[-1][0]
    if t <= t0:
        return keys[0][1:]
    if t >= t1:
        return keys[-1][1:]
    x = (t - t0) / (t1 - t0)
    tt = t0 + ((0.5 * smooth(x) + 0.5 * x) if ease else x) * (t1 - t0)
    i = max(i for i in range(len(keys) - 1) if keys[i][0] <= tt or i == 0)
    u = (tt - keys[i][0]) / (keys[i + 1][0] - keys[i][0])
    k = [keys[max(0, min(len(keys) - 1, j))] for j in (i - 1, i, i + 1, i + 2)]
    out = []
    for c in range(1, len(keys[0])):
        if isinstance(k[1][c], Vector):
            out.append(catmull(*[kk[c] for kk in k], u))
        else:
            out.append(lerp(k[1][c], k[2][c], u))
    return tuple(out)
