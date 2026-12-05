"""The film's three characters, built from rigid parts.

- Compiler: an old craftsman robot in a leather apron, with a hammer and a
  jeweller's loupe. Quiet amber eyes with lids, so he can squint.
- Agent: a small, quick, glossy robot that flies. Cyan eyes and beams.
- Checker: a tall, slim inspector with one large lens for an eye. It looks at
  the machine code, never at who built it.

Each class builds its parts once and exposes `pose(...)`, which sets every
transform from plain numbers, so scene.py can drive it from time alone.
"""

import math

from mathutils import Euler, Matrix, Vector

import kit
from kit import box, cylinder, empty, parent, principled, segment, sphere, torus

AMBER = (1.0, 0.42, 0.06)
CYAN = (0.25, 0.85, 1.0)


def _arm(name, mat, joint_mat, a, b, r0, r1):
    up = segment(name + "_upper", r0, r0 * 0.85, a, mat)
    lo = segment(name + "_fore", r0 * 0.85, r1, b, mat)
    el = sphere(name + "_elbow", r0 * 1.15, (0, 0, 0), joint_mat, seg=24, rings=12)
    sh = sphere(name + "_shoulder", r0 * 1.5, (0, 0, 0), joint_mat, seg=24, rings=12)
    return up, lo, el, sh


def _claw(name, mat, joint_mat, size):
    """A three-finger hand along +Z from the wrist."""
    root = empty(name)
    palm = box(name + "_palm", (size * 1.2, size * 0.7, size), (0, 0, size * 0.5), mat, bev=size * 0.18)
    parent(palm, root)
    wr = sphere(name + "_wrist", size * 0.42, (0, 0, 0), joint_mat, seg=20, rings=10)
    parent(wr, root)
    fingers = []
    for i, (x, y) in enumerate([(-0.38, -0.15), (0.38, -0.15), (0.0, 0.28)]):
        f = segment(f"{name}_f{i}", size * 0.15, size * 0.11, size * 0.75, joint_mat, seg=12)
        parent(f, root)
        f.location = (x * size, y * size, size * 0.95)
        f.rotation_euler = (0.35 if y < 0 else -0.45, 0, 0)
        fingers.append(f)
    return root, fingers


class Compiler:
    A, B = 0.36, 0.34          # upper arm, forearm
    SH = Vector((0.40, 0.02, 1.38))  # right shoulder in body space (mirrored for the left)

    def __init__(self, tex_dir):
        rust = kit.pbr("compiler_paint", tex_dir, "rusty_metal_02", "1k", scale=2.2, tint=(1, 1, 1),
                       rough=(0.35, 0.8), normal=0.6)
        # worn ochre paint over the rust texture: mix by the texture's own luminance
        nt = rust.node_tree
        b = nt.nodes["Principled BSDF"]
        mix = [n for n in nt.nodes if n.bl_idname == "ShaderNodeMix"][0]
        paint = nt.nodes.new("ShaderNodeMix")
        paint.data_type = "RGBA"
        noise = nt.nodes.new("ShaderNodeTexNoise")
        noise.inputs["Scale"].default_value = 9.0
        noise.inputs["Detail"].default_value = 10.0
        cr = nt.nodes.new("ShaderNodeMapRange")
        cr.inputs["From Min"].default_value = 0.52
        cr.inputs["From Max"].default_value = 0.62
        nt.links.new(noise.outputs["Fac"], cr.inputs["Value"])
        nt.links.new(cr.outputs["Result"], paint.inputs["Factor"])
        paint.inputs["B"].default_value = (0.42, 0.20, 0.06, 1)   # weathered ochre
        nt.links.new(mix.outputs["Result"], paint.inputs["A"])
        nt.links.new(paint.outputs["Result"], b.inputs["Base Color"])
        b.inputs["Metallic"].default_value = 0.35
        self.m_paint = rust
        self.m_dark = kit.noise_rough(principled("compiler_dark", (0.03, 0.028, 0.026), rough=0.4, metal=0.85), 40)
        self.m_joint = principled("compiler_joint", (0.10, 0.09, 0.085), rough=0.3, metal=1.0)
        self.m_brass = principled("brass", (0.80, 0.55, 0.26), rough=0.28, metal=1.0)
        self.m_leather = kit.noise_rough(principled("leather", (0.10, 0.045, 0.022), rough=0.6, spec=0.3), 60, 0.45, 0.75, 0.25)
        self.m_glass = principled("dial_glass", (0.9, 0.88, 0.8), rough=0.05, emit=(1.0, 0.85, 0.6), strength=0.4)
        self.m_eye = kit.glow_lit("compiler_eye", (0.05, 0.03, 0.01), rough=0.15, strength=1.3)
        self.root = empty("compiler")
        self.body = empty("compiler_body")      # yaw pivot at the column
        parent(self.body, self.root)
        r, B_ = self.root, self.body
        # base and column (mostly behind the bench)
        parent(cylinder("c_base", 0.34, 0.14, (0, 0, 0.07), self.m_dark, bev=0.02), r)
        parent(cylinder("c_column", 0.11, 0.7, (0, 0, 0.45), self.m_joint), r)
        parent(cylinder("c_hip", 0.2, 0.12, (0, 0, 0.82), self.m_dark, bev=0.02), B_)
        torso = box("c_torso", (0.64, 0.44, 0.56), (0, 0, 1.14), self.m_paint, bev=0.09, seg=4)
        sub = torso.modifiers.new("sub", "SUBSURF")
        sub.levels = sub.render_levels = 1
        parent(torso, B_)
        # chest dial (brass ring, glass, needle) and vents
        parent(cylinder("c_dial_ring", 0.075, 0.03, (0.16, -0.225, 1.24), self.m_brass, rot=(math.pi / 2, 0, 0), bev=0.006), B_)
        parent(cylinder("c_dial", 0.06, 0.03, (0.16, -0.23, 1.24), self.m_glass, rot=(math.pi / 2, 0, 0)), B_)
        self.needle = box("c_needle", (0.004, 0.004, 0.05), (0.16, -0.247, 1.24), self.m_dark)
        parent(self.needle, B_)
        for i in range(4):
            parent(box(f"c_vent{i}", (0.16, 0.02, 0.012), (-0.15, -0.222, 1.30 - i * 0.03), self.m_dark, bev=0.004), B_)
        for sx in (-1, 1):
            for z in (0.92, 1.36):
                parent(sphere(f"c_rivet{sx}{z}", 0.012, (sx * 0.27, -0.225, z), self.m_brass, seg=12, rings=6), B_)
        # the apron: a curved leather panel with a pocket and straps
        ap = box("c_apron", (0.50, 0.02, 0.58), (0, -0.245, 0.86), self.m_leather, bev=0.008)
        bd = ap.modifiers.new("bend", "SIMPLE_DEFORM")
        bd.deform_method = "BEND"
        bd.deform_axis = "Z"
        bd.angle = math.radians(-28)
        parent(ap, B_)
        parent(box("c_pocket", (0.22, 0.012, 0.12), (0.06, -0.262, 0.78), self.m_leather, bev=0.006), B_)
        parent(cylinder("c_pencil", 0.006, 0.16, (0.12, -0.27, 0.86), principled("pencil", (0.8, 0.6, 0.1), 0.5),
                        rot=(0, 0.25, 0)), B_)
        for sx in (-1, 1):
            parent(box(f"c_strap{sx}", (0.035, 0.46, 0.02), (sx * 0.2, -0.02, 1.43), self.m_leather), B_)
        # head on a neck; eyes with lids; a loupe on the right
        parent(cylinder("c_neck", 0.07, 0.12, (0, 0, 1.47), self.m_joint), B_)
        self.head = empty("c_head_pivot", (0, 0, 1.50))
        parent(self.head, B_)
        h = self.head
        hb = box("c_head", (0.40, 0.32, 0.27), (0, 0, 0.15), self.m_paint, bev=0.07, seg=4)
        parent(hb, h)
        parent(box("c_face", (0.33, 0.02, 0.15), (0, -0.158, 0.15), self.m_dark, bev=0.03), h)
        parent(box("c_brow", (0.36, 0.06, 0.035), (0, -0.15, 0.245), self.m_dark, bev=0.012), h)
        self.eyes, self.lids = [], []
        for sx in (-1, 1):
            e = cylinder(f"c_eye{sx}", 0.042, 0.02, (sx * 0.075, -0.168, 0.155), self.m_eye, rot=(math.pi / 2, 0, 0))
            parent(e, h)
            self.eyes.append(e)
            parent(torus(f"c_eye_rim{sx}", 0.046, 0.007, (sx * 0.075, -0.172, 0.155), self.m_brass,
                         rot=(math.pi / 2, 0, 0), seg=32, mseg=8), h)
            lid = box(f"c_lid{sx}", (0.10, 0.02, 0.06), (sx * 0.075, -0.180, 0.155 + 0.075), self.m_paint, bev=0.008)
            parent(lid, h)
            self.lids.append(lid)
        parent(cylinder("c_loupe", 0.03, 0.05, (-0.215, -0.08, 0.22), self.m_brass, rot=(0, math.pi / 2, 0), bev=0.004), h)
        parent(cylinder("c_loupe_glass", 0.024, 0.052, (-0.215, -0.08, 0.22), principled("loupe_glass", (0.2, 0.3, 0.35), 0.02, metal=0.6),
                        rot=(0, math.pi / 2, 0)), h)
        parent(cylinder("c_ear_l", 0.05, 0.03, (0.21, 0, 0.14), self.m_dark, rot=(0, math.pi / 2, 0), bev=0.006), h)
        parent(cylinder("c_antenna", 0.006, 0.12, (0.09, 0.08, 0.33), self.m_joint), h)
        parent(sphere("c_antenna_tip", 0.014, (0.09, 0.08, 0.395), self.m_brass, seg=12, rings=8), h)
        # arms (world-space, posed by IK every frame)
        self.arms = {}
        for side in ("r", "l"):
            up, lo, el, sh = _arm("c_arm_" + side, self.m_paint, self.m_joint, self.A, self.B, 0.055, 0.045)
            hand, fingers = _claw("c_hand_" + side, self.m_dark, self.m_joint, 0.085)
            self.arms[side] = (up, lo, el, sh, hand, fingers)
        # the hammer, in the right hand
        self.hammer = empty("c_hammer")
        handle = cylinder("c_hammer_handle", 0.014, 0.30, (0, 0, 0.12), principled("hammer_wood", (0.30, 0.17, 0.07), 0.5))
        parent(handle, self.hammer)
        head = box("c_hammer_head", (0.13, 0.04, 0.04), (0.02, 0, 0.27), principled("hammer_steel", (0.5, 0.5, 0.52), 0.25, metal=1.0), bev=0.006)
        parent(head, self.hammer)

    def matrix(self):
        return self.root.matrix_world.copy() if False else (
            Matrix.Translation(self.root.location) @ Euler(self.root.rotation_euler).to_matrix().to_4x4()
            @ Euler(self.body.rotation_euler).to_matrix().to_4x4())

    def pose(self, pos, yaw, look, hand_r, hand_l, lid=0.0, roll=0.0, needle=0.0, hammer_raise=0.0):
        """pos: floor point; yaw: body turn (0 faces -Y); look: world point;
        hand_r/hand_l: world targets; lid 0 open .. 1 shut."""
        self.root.location = pos
        self.root.rotation_euler = (0, 0, 0)
        self.body.rotation_euler = (0, 0, yaw)
        M = self.matrix()
        Mi = M.inverted()
        # head toward look, in body space, limited
        hw = M @ Vector((0, 0, 1.62))
        v = Mi.to_3x3() @ (Vector(look) - hw)
        p, _, y = kit.face_euler(v)
        self.head.rotation_euler = (max(-0.2, min(0.6, p)), roll, max(-1.2, min(1.2, y)))
        for lid_ob, sx in zip(self.lids, (-1, 1)):
            lid_ob.location = (sx * 0.075, -0.180, 0.155 + 0.075 - 0.062 * lid)
        for e in self.eyes:
            e.color = (*AMBER, 1.0)
        self.needle.rotation_euler = (0, needle, 0)
        for side, target, sx in (("r", hand_r, -1), ("l", hand_l, 1)):
            up, lo, el, sh, hand, fingers = self.arms[side]
            S = M @ Vector((sx * self.SH.x, self.SH.y, self.SH.z))
            pole = M.to_3x3() @ Vector((sx * 0.6, 0.6, -0.5))
            E, T = kit.ik2(S, Vector(target), self.A, self.B, pole)
            kit.orient(up, S, E)
            kit.orient(lo, E, T)
            el.location = E
            sh.location = S
            d = (T - E).normalized()
            hand.location = T
            hand.rotation_euler = d.to_track_quat("Z", "Y").to_euler()
            if side == "r":
                # the handle points forward from the fist, slightly down; the head's
                # face points down. hammer_raise lifts the head (the swing).
                ang = -0.35 + 0.75 * hammer_raise
                M3 = M.to_3x3()
                hd = M3 @ Vector((0, -math.cos(ang), math.sin(ang)))
                fx = M3 @ Vector((0, -math.sin(ang), -math.cos(ang)))
                R = Matrix((fx, hd.cross(fx), hd)).transposed()
                self.hammer.location = T - hd * 0.03
                self.hammer.rotation_euler = R.to_euler()


class Agent:
    def __init__(self):
        self.m_shell = principled("agent_shell", (0.86, 0.87, 0.88), rough=0.18, coat=1.0)
        self.m_face = principled("agent_face", (0.004, 0.005, 0.007), rough=0.05, spec=0.8)
        self.m_eye = kit.emissive("agent_eye", CYAN, 6.0, by_object=True)
        self.m_ring = kit.glow_lit("agent_ring", (0.02, 0.02, 0.03), rough=0.2, strength=8.0)
        self.m_beam = kit.emissive("agent_beam", CYAN, 3.0, by_object=True, blend=True)
        self.root = empty("agent")
        r = self.root
        R = 0.15
        parent(sphere("a_body", R, (0, 0, 0), self.m_shell, scale=(1.0, 0.92, 0.86)), r)
        parent(sphere("a_face", R * 0.92, (0, -0.032, 0.012), self.m_face, scale=(0.82, 0.86, 0.62)), r)
        self.eyes = []
        for sx in (-1, 1):
            e = sphere(f"a_eye{sx}", 0.022, (sx * 0.042, -0.142, 0.016), self.m_eye, seg=20, rings=10, scale=(0.8, 0.4, 1.3))
            parent(e, r)
            self.eyes.append(e)
        self.ring = torus("a_ring", R * 1.0, 0.007, (0, 0, -0.02), self.m_ring, seg=64, mseg=10)
        parent(self.ring, r)
        for sx in (-1, 1):
            parent(cylinder(f"a_ear{sx}", 0.035, 0.03, (sx * 0.15, 0, 0.02), self.m_shell, rot=(0, math.pi / 2, 0), bev=0.006), r)
            parent(cylinder(f"a_ear_led{sx}", 0.02, 0.032, (sx * 0.152, 0, 0.02), self.m_eye, rot=(0, math.pi / 2, 0)), r)
        parent(cylinder("a_antenna", 0.004, 0.07, (0.0, 0.02, 0.15), self.m_face), r)
        self.tip = sphere("a_antenna_tip", 0.012, (0.0, 0.02, 0.19), self.m_eye, seg=12, rings=8)
        parent(self.tip, r)
        # thruster
        parent(cylinder("a_thruster", 0.05, 0.04, (0, 0, -0.13), self.m_face, r2=0.035), r)
        self.flame = cylinder("a_flame", 0.032, 0.12, (0, 0, -0.2), self.m_beam, r2=0.0)
        parent(self.flame, r)
        self.light = kit.point_light("agent_glow", (0, 0, 0), CYAN, 0.0, 0.05)
        parent(self.light, r)
        self.light.location = (0, 0, -0.24)
        # beams: unit cones along -Z from the apex, scaled per frame
        self.beams = []
        for i in range(2):
            bm = kit.bmesh.new()
            kit.bmesh.ops.create_cone(bm, cap_ends=False, segments=32, radius1=0.0, radius2=1.0, depth=1.0)
            kit.bmesh.ops.translate(bm, vec=(0, 0, -0.5), verts=bm.verts)
            ob = kit.mesh_obj(f"a_beam{i}", bm, self.m_beam, smooth_shade=True)
            ob.hide_render = True
            self.beams.append(ob)

    def pose(self, pos, facing, bank=0.0, blink=0.0, glow=1.0, hidden=False):
        self.root.location = pos
        p, _, y = kit.face_euler(facing)
        self.root.rotation_euler = (p * 0.6, bank, y)
        for o in [self.root] + list(self.root.children_recursive):
            o.hide_render = hidden
        for e in self.eyes:
            e.scale = (0.8, 0.4, 1.3 * (1 - 0.9 * blink))
            e.color = (*CYAN, glow)
        self.ring.color = (*CYAN, 0.6 * glow)
        self.tip.color = (*CYAN, glow)
        self.flame.color = (*CYAN, 0.7 * glow)
        self.light.data.energy = 6.0 * glow if not hidden else 0.0

    def beam(self, i, apex, target, width, alpha):
        ob = self.beams[i]
        ob.hide_render = alpha <= 0.01
        if ob.hide_render:
            return
        d = Vector(target) - Vector(apex)
        ob.location = apex
        ob.rotation_euler = d.to_track_quat("-Z", "Y").to_euler()
        ob.scale = (width, width, d.length)
        ob.color = (*CYAN, alpha)


class Checker:
    A, B = 0.30, 0.30

    def __init__(self):
        self.m_body = kit.noise_rough(principled("checker_body", (0.035, 0.037, 0.042), rough=0.3, metal=0.9), 25, 0.22, 0.4, 0.02)
        self.m_trim = principled("checker_trim", (0.55, 0.56, 0.58), rough=0.22, metal=1.0)
        self.m_red = principled("checker_red", (0.55, 0.02, 0.01), rough=0.35, emit=(0.88, 0.14, 0.1), strength=0.6)
        self.m_glass = principled("checker_lens", (0.01, 0.012, 0.016), rough=0.02, spec=1.0)
        self.m_iris = kit.glow_lit("checker_iris", (0.05, 0.05, 0.05), rough=0.1, strength=5.0)
        self.m_seam = kit.glow_lit("checker_seam", (0.05, 0.05, 0.05), rough=0.3, strength=5.0)
        self.root = empty("checker")
        r = self.root
        parent(cylinder("k_foot", 0.26, 0.08, (0, 0, 0.04), self.m_body, bev=0.015), r)
        parent(cylinder("k_leg", 0.07, 0.42, (0, 0, 0.29), self.m_trim), r)
        parent(cylinder("k_body", 0.17, 0.78, (0, 0, 0.86), self.m_body, r2=0.20, seg=48, bev=0.03), r)
        parent(cylinder("k_band", 0.205, 0.035, (0, 0, 1.13), self.m_red, seg=48), r)
        self.seam = box("k_seam", (0.30, 0.02, 0.012), (0, -0.205, 1.20), self.m_seam)
        parent(self.seam, r)
        parent(cylinder("k_collar", 0.21, 0.06, (0, 0, 1.27), self.m_trim, seg=48, bev=0.012), r)
        parent(cylinder("k_neck", 0.05, 0.16, (0, 0, 1.36), self.m_trim), r)
        self.head = empty("k_head_pivot", (0, 0, 1.46))
        parent(self.head, r)
        h = self.head
        parent(sphere("k_head", 0.16, (0, 0.03, 0.06), self.m_body, scale=(1.15, 1.0, 0.82)), h)
        # the lens: a barrel, glass and a lit iris ring
        parent(cylinder("k_barrel", 0.10, 0.12, (0, -0.15, 0.06), self.m_trim, rot=(math.pi / 2, 0, 0), bev=0.01), h)
        parent(cylinder("k_glass", 0.085, 0.02, (0, -0.212, 0.06), self.m_glass, rot=(math.pi / 2, 0, 0)), h)
        self.iris = torus("k_iris", 0.056, 0.009, (0, -0.222, 0.06), self.m_iris, rot=(math.pi / 2, 0, 0), seg=48, mseg=10)
        parent(self.iris, h)
        self.pupil = cylinder("k_pupil", 0.018, 0.01, (0, -0.224, 0.06), self.m_iris, rot=(math.pi / 2, 0, 0))
        parent(self.pupil, h)
        parent(cylinder("k_small_lens", 0.025, 0.05, (0.12, -0.11, 0.12), self.m_trim, rot=(math.pi / 2, 0, 0)), h)
        self.light = kit.spot_light("checker_eye_light", (0, 0, 0), (0, -1, 0), (1, 1, 1), 0.0, angle=24, blend=0.6, radius=0.02)
        parent(self.light, h)
        self.light.location = (0, -0.24, 0.06)
        self.light.rotation_euler = (math.pi / 2, 0, 0)
        self.arms = {}
        for side in ("r", "l"):
            up, lo, el, sh = _arm("k_arm_" + side, self.m_body, self.m_trim, self.A, self.B, 0.035, 0.03)
            hand, fingers = _claw("k_hand_" + side, self.m_body, self.m_trim, 0.06)
            self.arms[side] = (up, lo, el, sh, hand, fingers)

    def pose(self, pos, look, hand_r, hand_l, color, glow, hidden=False):
        self.root.location = pos
        M = Matrix.Translation(Vector(pos))
        hw = Vector(pos) + Vector((0, 0, 1.52))
        p, _, y = kit.face_euler(Vector(look) - hw)
        self.head.rotation_euler = (max(-0.3, min(0.9, p)), 0, max(-0.9, min(0.9, y)))
        self.iris.color = (*color, glow)
        self.pupil.color = (*color, glow * 0.8)
        self.seam.color = (*color, glow * 0.5)
        self.light.data.color = color
        self.light.data.energy = 25.0 * glow if not hidden else 0.0
        for side, target, sx in (("r", hand_r, -1), ("l", hand_l, 1)):
            up, lo, el, sh, hand, fingers = self.arms[side]
            S = M @ Vector((sx * 0.25, -0.02, 1.22))
            E, T = kit.ik2(S, Vector(target), self.A, self.B, Vector((sx * 0.7, 0.4, -0.4)))
            kit.orient(up, S, E)
            kit.orient(lo, E, T)
            el.location = E
            sh.location = S
            hand.location = T
            hand.rotation_euler = (T - E).normalized().to_track_quat("Z", "Y").to_euler()
        for o in self.all_parts():
            o.hide_render = hidden

    def all_parts(self):
        out = [self.root] + list(self.root.children_recursive)
        for a in self.arms.values():
            out += list(a[:5]) + list(a[4].children_recursive)
        return out
