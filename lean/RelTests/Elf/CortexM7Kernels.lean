import NoCompiler.ISA.Armv7EM.ImageStep

/-! ARMv7E-M Thumb-2 range [0x8000000, 0x8000074) of a linked ELF
(`.ARM.attributes`: cpu cortex-m7, arch armv7e-m, dsp -, fp -, float ABI soft). -/

namespace «CortexM7Kernels»
open NoCompiler NoCompiler.Armv7em

def hw_0 : Halfword := 0xfa81#16
def hw_1 : Halfword := 0xf080#16
def hw_2 : Halfword := 0x4770#16
def hw_3 : Halfword := 0xfb12#16
def hw_4 : Halfword := 0x1#16
def hw_5 : Halfword := 0x4770#16
def hw_6 : Halfword := 0xe9d1#16
def hw_7 : Halfword := 0x2100#16
def hw_8 : Halfword := 0xe9c0#16
def hw_9 : Halfword := 0x2100#16
def hw_10 : Halfword := 0x4770#16
def hw_11 : Halfword := 0xf240#16
def hw_12 : Halfword := 0x0#16
def hw_13 : Halfword := 0xf240#16
def hw_14 : Halfword := 0x108#16
def hw_15 : Halfword := 0xf2c2#16
def hw_16 : Halfword := 0x0#16
def hw_17 : Halfword := 0xf2c2#16
def hw_18 : Halfword := 0x100#16
def hw_19 : Halfword := 0x6802#16
def hw_20 : Halfword := 0x600a#16
def hw_21 : Halfword := 0x6840#16
def hw_22 : Halfword := 0x6048#16
def hw_23 : Halfword := 0x4770#16
def hw_24 : Halfword := 0xb580#16
def hw_25 : Halfword := 0x466f#16
def hw_26 : Halfword := 0xf240#16
def hw_27 : Halfword := 0x8#16
def hw_28 : Halfword := 0xf240#16
def hw_29 : Halfword := 0x100#16
def hw_30 : Halfword := 0xf2c2#16
def hw_31 : Halfword := 0x0#16
def hw_32 : Halfword := 0xf2c2#16
def hw_33 : Halfword := 0x100#16
def hw_34 : Halfword := 0xf7ff#16
def hw_35 : Halfword := 0xffe2#16
def hw_36 : Halfword := 0x200f#16
def hw_37 : Halfword := 0xbd80#16
def hw_38 : Halfword := 0xb139#16
def hw_39 : Halfword := 0x1f02#16
def hw_40 : Halfword := 0x2000#16
def hw_41 : Halfword := 0xf852#16
def hw_42 : Halfword := 0x3f04#16
def hw_43 : Halfword := 0x3901#16
def hw_44 : Halfword := 0x4418#16
def hw_45 : Halfword := 0xd1fa#16
def hw_46 : Halfword := 0x4770#16
def hw_47 : Halfword := 0x2000#16
def hw_48 : Halfword := 0x4770#16
def hw_49 : Halfword := 0x2900#16
def hw_50 : Halfword := 0xbf08#16
def hw_51 : Halfword := 0x4770#16
def hw_52 : Halfword := 0x3804#16
def hw_53 : Halfword := 0x3901#16
def hw_54 : Halfword := 0xf840#16
def hw_55 : Halfword := 0x2f04#16
def hw_56 : Halfword := 0xd1fb#16
def hw_57 : Halfword := 0x4770#16

def image : Code := ⟨0x8000000#32, #[hw_0, hw_1, hw_2, hw_3, hw_4, hw_5, hw_6, hw_7, hw_8, hw_9, hw_10, hw_11, hw_12, hw_13, hw_14, hw_15, hw_16, hw_17, hw_18, hw_19, hw_20, hw_21, hw_22, hw_23, hw_24, hw_25, hw_26, hw_27, hw_28, hw_29, hw_30, hw_31, hw_32, hw_33, hw_34, hw_35, hw_36, hw_37, hw_38, hw_39, hw_40, hw_41, hw_42, hw_43, hw_44, hw_45, hw_46, hw_47, hw_48, hw_49, hw_50, hw_51, hw_52, hw_53, hw_54, hw_55, hw_56, hw_57]⟩
def domain : Dom32 := [(0x8000000#32, 116)]

def raw_0 : RawInstr := .wide hw_0 hw_1
def raw_1 : RawInstr := .narrow hw_2
def raw_2 : RawInstr := .wide hw_3 hw_4
def raw_3 : RawInstr := .narrow hw_5
def raw_4 : RawInstr := .wide hw_6 hw_7
def raw_5 : RawInstr := .wide hw_8 hw_9
def raw_6 : RawInstr := .narrow hw_10
def raw_7 : RawInstr := .wide hw_11 hw_12
def raw_8 : RawInstr := .wide hw_13 hw_14
def raw_9 : RawInstr := .wide hw_15 hw_16
def raw_10 : RawInstr := .wide hw_17 hw_18
def raw_11 : RawInstr := .narrow hw_19
def raw_12 : RawInstr := .narrow hw_20
def raw_13 : RawInstr := .narrow hw_21
def raw_14 : RawInstr := .narrow hw_22
def raw_15 : RawInstr := .narrow hw_23
def raw_16 : RawInstr := .narrow hw_24
def raw_17 : RawInstr := .narrow hw_25
def raw_18 : RawInstr := .wide hw_26 hw_27
def raw_19 : RawInstr := .wide hw_28 hw_29
def raw_20 : RawInstr := .wide hw_30 hw_31
def raw_21 : RawInstr := .wide hw_32 hw_33
def raw_22 : RawInstr := .wide hw_34 hw_35
def raw_23 : RawInstr := .narrow hw_36
def raw_24 : RawInstr := .narrow hw_37
def raw_25 : RawInstr := .narrow hw_38
def raw_26 : RawInstr := .narrow hw_39
def raw_27 : RawInstr := .narrow hw_40
def raw_28 : RawInstr := .wide hw_41 hw_42
def raw_29 : RawInstr := .narrow hw_43
def raw_30 : RawInstr := .narrow hw_44
def raw_31 : RawInstr := .narrow hw_45
def raw_32 : RawInstr := .narrow hw_46
def raw_33 : RawInstr := .narrow hw_47
def raw_34 : RawInstr := .narrow hw_48
def raw_35 : RawInstr := .narrow hw_49
def raw_36 : RawInstr := .narrow hw_50
def raw_37 : RawInstr := .narrow hw_51
def raw_38 : RawInstr := .narrow hw_52
def raw_39 : RawInstr := .narrow hw_53
def raw_40 : RawInstr := .wide hw_54 hw_55
def raw_41 : RawInstr := .narrow hw_56
def raw_42 : RawInstr := .narrow hw_57

def entries : List (Addr32 × RawInstr) := [(0x8000000#32, raw_0), (0x8000004#32, raw_1), (0x8000006#32, raw_2), (0x800000a#32, raw_3), (0x800000c#32, raw_4), (0x8000010#32, raw_5), (0x8000014#32, raw_6), (0x8000016#32, raw_7), (0x800001a#32, raw_8), (0x800001e#32, raw_9), (0x8000022#32, raw_10), (0x8000026#32, raw_11), (0x8000028#32, raw_12), (0x800002a#32, raw_13), (0x800002c#32, raw_14), (0x800002e#32, raw_15), (0x8000030#32, raw_16), (0x8000032#32, raw_17), (0x8000034#32, raw_18), (0x8000038#32, raw_19), (0x800003c#32, raw_20), (0x8000040#32, raw_21), (0x8000044#32, raw_22), (0x8000048#32, raw_23), (0x800004a#32, raw_24), (0x800004c#32, raw_25), (0x800004e#32, raw_26), (0x8000050#32, raw_27), (0x8000052#32, raw_28), (0x8000056#32, raw_29), (0x8000058#32, raw_30), (0x800005a#32, raw_31), (0x800005c#32, raw_32), (0x800005e#32, raw_33), (0x8000060#32, raw_34), (0x8000062#32, raw_35), (0x8000064#32, raw_36), (0x8000066#32, raw_37), (0x8000068#32, raw_38), (0x800006a#32, raw_39), (0x800006c#32, raw_40), (0x8000070#32, raw_41), (0x8000072#32, raw_42)]

abbrev binds (c : Code) : Prop := c.Binds entries

theorem imageBinds : binds image := by decide +kernel

/-- `0x8000000`: `fa81 f080`. -/
theorem bound_0 {c : Code} (h : binds c) : c.fetchRaw 0x8000000#32 = some raw_0 :=
  h.fetchRaw (by decide +kernel)

private theorem decoded_0 : (decodeRaw raw_0).isSome := by decide +kernel
def instruction_0 : Instr := (decodeRaw raw_0).get decoded_0
theorem decode_0 : decodeRaw raw_0 = some instruction_0 :=
  (Option.some_get decoded_0).symm

theorem step_0 {prof : Profile} {c : Code} {P : Perm32} {D : Dom32} {s t : State}
    (fetch : c.fetchRaw 0x8000000#32 = some raw_0) (pc : s.pc = 0x8000000#32)
    (inside : D.mem 0x8000000#32) (live : s.halted = false)
    (allowed : InstrOk prof P instruction_0 s) (run : exec prof instruction_0 s = some t) :
    Reach prof c P D (· = t) s ∧ Frame P s.mem t.mem :=
  step_of_raw fetch decode_0 pc inside live allowed run

/-- `0x8000004`: `4770`. -/
theorem bound_1 {c : Code} (h : binds c) : c.fetchRaw 0x8000004#32 = some raw_1 :=
  h.fetchRaw (by decide +kernel)

private theorem decoded_1 : (decodeRaw raw_1).isSome := by decide +kernel
def instruction_1 : Instr := (decodeRaw raw_1).get decoded_1
theorem decode_1 : decodeRaw raw_1 = some instruction_1 :=
  (Option.some_get decoded_1).symm

theorem step_1 {prof : Profile} {c : Code} {P : Perm32} {D : Dom32} {s t : State}
    (fetch : c.fetchRaw 0x8000004#32 = some raw_1) (pc : s.pc = 0x8000004#32)
    (inside : D.mem 0x8000004#32) (live : s.halted = false)
    (allowed : InstrOk prof P instruction_1 s) (run : exec prof instruction_1 s = some t) :
    Reach prof c P D (· = t) s ∧ Frame P s.mem t.mem :=
  step_of_raw fetch decode_1 pc inside live allowed run

/-- `0x8000006`: `fb12 0001`. -/
theorem bound_2 {c : Code} (h : binds c) : c.fetchRaw 0x8000006#32 = some raw_2 :=
  h.fetchRaw (by decide +kernel)

private theorem decoded_2 : (decodeRaw raw_2).isSome := by decide +kernel
def instruction_2 : Instr := (decodeRaw raw_2).get decoded_2
theorem decode_2 : decodeRaw raw_2 = some instruction_2 :=
  (Option.some_get decoded_2).symm

theorem step_2 {prof : Profile} {c : Code} {P : Perm32} {D : Dom32} {s t : State}
    (fetch : c.fetchRaw 0x8000006#32 = some raw_2) (pc : s.pc = 0x8000006#32)
    (inside : D.mem 0x8000006#32) (live : s.halted = false)
    (allowed : InstrOk prof P instruction_2 s) (run : exec prof instruction_2 s = some t) :
    Reach prof c P D (· = t) s ∧ Frame P s.mem t.mem :=
  step_of_raw fetch decode_2 pc inside live allowed run

/-- `0x800000a`: `4770`. -/
theorem bound_3 {c : Code} (h : binds c) : c.fetchRaw 0x800000a#32 = some raw_3 :=
  h.fetchRaw (by decide +kernel)

private theorem decoded_3 : (decodeRaw raw_3).isSome := by decide +kernel
def instruction_3 : Instr := (decodeRaw raw_3).get decoded_3
theorem decode_3 : decodeRaw raw_3 = some instruction_3 :=
  (Option.some_get decoded_3).symm

theorem step_3 {prof : Profile} {c : Code} {P : Perm32} {D : Dom32} {s t : State}
    (fetch : c.fetchRaw 0x800000a#32 = some raw_3) (pc : s.pc = 0x800000a#32)
    (inside : D.mem 0x800000a#32) (live : s.halted = false)
    (allowed : InstrOk prof P instruction_3 s) (run : exec prof instruction_3 s = some t) :
    Reach prof c P D (· = t) s ∧ Frame P s.mem t.mem :=
  step_of_raw fetch decode_3 pc inside live allowed run

/-- `0x800000c`: `e9d1 2100`. -/
theorem bound_4 {c : Code} (h : binds c) : c.fetchRaw 0x800000c#32 = some raw_4 :=
  h.fetchRaw (by decide +kernel)

private theorem decoded_4 : (decodeRaw raw_4).isSome := by decide +kernel
def instruction_4 : Instr := (decodeRaw raw_4).get decoded_4
theorem decode_4 : decodeRaw raw_4 = some instruction_4 :=
  (Option.some_get decoded_4).symm

theorem step_4 {prof : Profile} {c : Code} {P : Perm32} {D : Dom32} {s t : State}
    (fetch : c.fetchRaw 0x800000c#32 = some raw_4) (pc : s.pc = 0x800000c#32)
    (inside : D.mem 0x800000c#32) (live : s.halted = false)
    (allowed : InstrOk prof P instruction_4 s) (run : exec prof instruction_4 s = some t) :
    Reach prof c P D (· = t) s ∧ Frame P s.mem t.mem :=
  step_of_raw fetch decode_4 pc inside live allowed run

/-- `0x8000010`: `e9c0 2100`. -/
theorem bound_5 {c : Code} (h : binds c) : c.fetchRaw 0x8000010#32 = some raw_5 :=
  h.fetchRaw (by decide +kernel)

private theorem decoded_5 : (decodeRaw raw_5).isSome := by decide +kernel
def instruction_5 : Instr := (decodeRaw raw_5).get decoded_5
theorem decode_5 : decodeRaw raw_5 = some instruction_5 :=
  (Option.some_get decoded_5).symm

theorem step_5 {prof : Profile} {c : Code} {P : Perm32} {D : Dom32} {s t : State}
    (fetch : c.fetchRaw 0x8000010#32 = some raw_5) (pc : s.pc = 0x8000010#32)
    (inside : D.mem 0x8000010#32) (live : s.halted = false)
    (allowed : InstrOk prof P instruction_5 s) (run : exec prof instruction_5 s = some t) :
    Reach prof c P D (· = t) s ∧ Frame P s.mem t.mem :=
  step_of_raw fetch decode_5 pc inside live allowed run

/-- `0x8000014`: `4770`. -/
theorem bound_6 {c : Code} (h : binds c) : c.fetchRaw 0x8000014#32 = some raw_6 :=
  h.fetchRaw (by decide +kernel)

private theorem decoded_6 : (decodeRaw raw_6).isSome := by decide +kernel
def instruction_6 : Instr := (decodeRaw raw_6).get decoded_6
theorem decode_6 : decodeRaw raw_6 = some instruction_6 :=
  (Option.some_get decoded_6).symm

theorem step_6 {prof : Profile} {c : Code} {P : Perm32} {D : Dom32} {s t : State}
    (fetch : c.fetchRaw 0x8000014#32 = some raw_6) (pc : s.pc = 0x8000014#32)
    (inside : D.mem 0x8000014#32) (live : s.halted = false)
    (allowed : InstrOk prof P instruction_6 s) (run : exec prof instruction_6 s = some t) :
    Reach prof c P D (· = t) s ∧ Frame P s.mem t.mem :=
  step_of_raw fetch decode_6 pc inside live allowed run

/-- `0x8000016`: `f240 0000`. -/
theorem bound_7 {c : Code} (h : binds c) : c.fetchRaw 0x8000016#32 = some raw_7 :=
  h.fetchRaw (by decide +kernel)

private theorem decoded_7 : (decodeRaw raw_7).isSome := by decide +kernel
def instruction_7 : Instr := (decodeRaw raw_7).get decoded_7
theorem decode_7 : decodeRaw raw_7 = some instruction_7 :=
  (Option.some_get decoded_7).symm

theorem step_7 {prof : Profile} {c : Code} {P : Perm32} {D : Dom32} {s t : State}
    (fetch : c.fetchRaw 0x8000016#32 = some raw_7) (pc : s.pc = 0x8000016#32)
    (inside : D.mem 0x8000016#32) (live : s.halted = false)
    (allowed : InstrOk prof P instruction_7 s) (run : exec prof instruction_7 s = some t) :
    Reach prof c P D (· = t) s ∧ Frame P s.mem t.mem :=
  step_of_raw fetch decode_7 pc inside live allowed run

/-- `0x800001a`: `f240 0108`. -/
theorem bound_8 {c : Code} (h : binds c) : c.fetchRaw 0x800001a#32 = some raw_8 :=
  h.fetchRaw (by decide +kernel)

private theorem decoded_8 : (decodeRaw raw_8).isSome := by decide +kernel
def instruction_8 : Instr := (decodeRaw raw_8).get decoded_8
theorem decode_8 : decodeRaw raw_8 = some instruction_8 :=
  (Option.some_get decoded_8).symm

theorem step_8 {prof : Profile} {c : Code} {P : Perm32} {D : Dom32} {s t : State}
    (fetch : c.fetchRaw 0x800001a#32 = some raw_8) (pc : s.pc = 0x800001a#32)
    (inside : D.mem 0x800001a#32) (live : s.halted = false)
    (allowed : InstrOk prof P instruction_8 s) (run : exec prof instruction_8 s = some t) :
    Reach prof c P D (· = t) s ∧ Frame P s.mem t.mem :=
  step_of_raw fetch decode_8 pc inside live allowed run

/-- `0x800001e`: `f2c2 0000`. -/
theorem bound_9 {c : Code} (h : binds c) : c.fetchRaw 0x800001e#32 = some raw_9 :=
  h.fetchRaw (by decide +kernel)

private theorem decoded_9 : (decodeRaw raw_9).isSome := by decide +kernel
def instruction_9 : Instr := (decodeRaw raw_9).get decoded_9
theorem decode_9 : decodeRaw raw_9 = some instruction_9 :=
  (Option.some_get decoded_9).symm

theorem step_9 {prof : Profile} {c : Code} {P : Perm32} {D : Dom32} {s t : State}
    (fetch : c.fetchRaw 0x800001e#32 = some raw_9) (pc : s.pc = 0x800001e#32)
    (inside : D.mem 0x800001e#32) (live : s.halted = false)
    (allowed : InstrOk prof P instruction_9 s) (run : exec prof instruction_9 s = some t) :
    Reach prof c P D (· = t) s ∧ Frame P s.mem t.mem :=
  step_of_raw fetch decode_9 pc inside live allowed run

/-- `0x8000022`: `f2c2 0100`. -/
theorem bound_10 {c : Code} (h : binds c) : c.fetchRaw 0x8000022#32 = some raw_10 :=
  h.fetchRaw (by decide +kernel)

private theorem decoded_10 : (decodeRaw raw_10).isSome := by decide +kernel
def instruction_10 : Instr := (decodeRaw raw_10).get decoded_10
theorem decode_10 : decodeRaw raw_10 = some instruction_10 :=
  (Option.some_get decoded_10).symm

theorem step_10 {prof : Profile} {c : Code} {P : Perm32} {D : Dom32} {s t : State}
    (fetch : c.fetchRaw 0x8000022#32 = some raw_10) (pc : s.pc = 0x8000022#32)
    (inside : D.mem 0x8000022#32) (live : s.halted = false)
    (allowed : InstrOk prof P instruction_10 s) (run : exec prof instruction_10 s = some t) :
    Reach prof c P D (· = t) s ∧ Frame P s.mem t.mem :=
  step_of_raw fetch decode_10 pc inside live allowed run

/-- `0x8000026`: `6802`. -/
theorem bound_11 {c : Code} (h : binds c) : c.fetchRaw 0x8000026#32 = some raw_11 :=
  h.fetchRaw (by decide +kernel)

private theorem decoded_11 : (decodeRaw raw_11).isSome := by decide +kernel
def instruction_11 : Instr := (decodeRaw raw_11).get decoded_11
theorem decode_11 : decodeRaw raw_11 = some instruction_11 :=
  (Option.some_get decoded_11).symm

theorem step_11 {prof : Profile} {c : Code} {P : Perm32} {D : Dom32} {s t : State}
    (fetch : c.fetchRaw 0x8000026#32 = some raw_11) (pc : s.pc = 0x8000026#32)
    (inside : D.mem 0x8000026#32) (live : s.halted = false)
    (allowed : InstrOk prof P instruction_11 s) (run : exec prof instruction_11 s = some t) :
    Reach prof c P D (· = t) s ∧ Frame P s.mem t.mem :=
  step_of_raw fetch decode_11 pc inside live allowed run

/-- `0x8000028`: `600a`. -/
theorem bound_12 {c : Code} (h : binds c) : c.fetchRaw 0x8000028#32 = some raw_12 :=
  h.fetchRaw (by decide +kernel)

private theorem decoded_12 : (decodeRaw raw_12).isSome := by decide +kernel
def instruction_12 : Instr := (decodeRaw raw_12).get decoded_12
theorem decode_12 : decodeRaw raw_12 = some instruction_12 :=
  (Option.some_get decoded_12).symm

theorem step_12 {prof : Profile} {c : Code} {P : Perm32} {D : Dom32} {s t : State}
    (fetch : c.fetchRaw 0x8000028#32 = some raw_12) (pc : s.pc = 0x8000028#32)
    (inside : D.mem 0x8000028#32) (live : s.halted = false)
    (allowed : InstrOk prof P instruction_12 s) (run : exec prof instruction_12 s = some t) :
    Reach prof c P D (· = t) s ∧ Frame P s.mem t.mem :=
  step_of_raw fetch decode_12 pc inside live allowed run

/-- `0x800002a`: `6840`. -/
theorem bound_13 {c : Code} (h : binds c) : c.fetchRaw 0x800002a#32 = some raw_13 :=
  h.fetchRaw (by decide +kernel)

private theorem decoded_13 : (decodeRaw raw_13).isSome := by decide +kernel
def instruction_13 : Instr := (decodeRaw raw_13).get decoded_13
theorem decode_13 : decodeRaw raw_13 = some instruction_13 :=
  (Option.some_get decoded_13).symm

theorem step_13 {prof : Profile} {c : Code} {P : Perm32} {D : Dom32} {s t : State}
    (fetch : c.fetchRaw 0x800002a#32 = some raw_13) (pc : s.pc = 0x800002a#32)
    (inside : D.mem 0x800002a#32) (live : s.halted = false)
    (allowed : InstrOk prof P instruction_13 s) (run : exec prof instruction_13 s = some t) :
    Reach prof c P D (· = t) s ∧ Frame P s.mem t.mem :=
  step_of_raw fetch decode_13 pc inside live allowed run

/-- `0x800002c`: `6048`. -/
theorem bound_14 {c : Code} (h : binds c) : c.fetchRaw 0x800002c#32 = some raw_14 :=
  h.fetchRaw (by decide +kernel)

private theorem decoded_14 : (decodeRaw raw_14).isSome := by decide +kernel
def instruction_14 : Instr := (decodeRaw raw_14).get decoded_14
theorem decode_14 : decodeRaw raw_14 = some instruction_14 :=
  (Option.some_get decoded_14).symm

theorem step_14 {prof : Profile} {c : Code} {P : Perm32} {D : Dom32} {s t : State}
    (fetch : c.fetchRaw 0x800002c#32 = some raw_14) (pc : s.pc = 0x800002c#32)
    (inside : D.mem 0x800002c#32) (live : s.halted = false)
    (allowed : InstrOk prof P instruction_14 s) (run : exec prof instruction_14 s = some t) :
    Reach prof c P D (· = t) s ∧ Frame P s.mem t.mem :=
  step_of_raw fetch decode_14 pc inside live allowed run

/-- `0x800002e`: `4770`. -/
theorem bound_15 {c : Code} (h : binds c) : c.fetchRaw 0x800002e#32 = some raw_15 :=
  h.fetchRaw (by decide +kernel)

private theorem decoded_15 : (decodeRaw raw_15).isSome := by decide +kernel
def instruction_15 : Instr := (decodeRaw raw_15).get decoded_15
theorem decode_15 : decodeRaw raw_15 = some instruction_15 :=
  (Option.some_get decoded_15).symm

theorem step_15 {prof : Profile} {c : Code} {P : Perm32} {D : Dom32} {s t : State}
    (fetch : c.fetchRaw 0x800002e#32 = some raw_15) (pc : s.pc = 0x800002e#32)
    (inside : D.mem 0x800002e#32) (live : s.halted = false)
    (allowed : InstrOk prof P instruction_15 s) (run : exec prof instruction_15 s = some t) :
    Reach prof c P D (· = t) s ∧ Frame P s.mem t.mem :=
  step_of_raw fetch decode_15 pc inside live allowed run

/-- `0x8000030`: `b580`. -/
theorem bound_16 {c : Code} (h : binds c) : c.fetchRaw 0x8000030#32 = some raw_16 :=
  h.fetchRaw (by decide +kernel)

private theorem decoded_16 : (decodeRaw raw_16).isSome := by decide +kernel
def instruction_16 : Instr := (decodeRaw raw_16).get decoded_16
theorem decode_16 : decodeRaw raw_16 = some instruction_16 :=
  (Option.some_get decoded_16).symm

theorem step_16 {prof : Profile} {c : Code} {P : Perm32} {D : Dom32} {s t : State}
    (fetch : c.fetchRaw 0x8000030#32 = some raw_16) (pc : s.pc = 0x8000030#32)
    (inside : D.mem 0x8000030#32) (live : s.halted = false)
    (allowed : InstrOk prof P instruction_16 s) (run : exec prof instruction_16 s = some t) :
    Reach prof c P D (· = t) s ∧ Frame P s.mem t.mem :=
  step_of_raw fetch decode_16 pc inside live allowed run

/-- `0x8000032`: `466f`. -/
theorem bound_17 {c : Code} (h : binds c) : c.fetchRaw 0x8000032#32 = some raw_17 :=
  h.fetchRaw (by decide +kernel)

private theorem decoded_17 : (decodeRaw raw_17).isSome := by decide +kernel
def instruction_17 : Instr := (decodeRaw raw_17).get decoded_17
theorem decode_17 : decodeRaw raw_17 = some instruction_17 :=
  (Option.some_get decoded_17).symm

theorem step_17 {prof : Profile} {c : Code} {P : Perm32} {D : Dom32} {s t : State}
    (fetch : c.fetchRaw 0x8000032#32 = some raw_17) (pc : s.pc = 0x8000032#32)
    (inside : D.mem 0x8000032#32) (live : s.halted = false)
    (allowed : InstrOk prof P instruction_17 s) (run : exec prof instruction_17 s = some t) :
    Reach prof c P D (· = t) s ∧ Frame P s.mem t.mem :=
  step_of_raw fetch decode_17 pc inside live allowed run

/-- `0x8000034`: `f240 0008`. -/
theorem bound_18 {c : Code} (h : binds c) : c.fetchRaw 0x8000034#32 = some raw_18 :=
  h.fetchRaw (by decide +kernel)

private theorem decoded_18 : (decodeRaw raw_18).isSome := by decide +kernel
def instruction_18 : Instr := (decodeRaw raw_18).get decoded_18
theorem decode_18 : decodeRaw raw_18 = some instruction_18 :=
  (Option.some_get decoded_18).symm

theorem step_18 {prof : Profile} {c : Code} {P : Perm32} {D : Dom32} {s t : State}
    (fetch : c.fetchRaw 0x8000034#32 = some raw_18) (pc : s.pc = 0x8000034#32)
    (inside : D.mem 0x8000034#32) (live : s.halted = false)
    (allowed : InstrOk prof P instruction_18 s) (run : exec prof instruction_18 s = some t) :
    Reach prof c P D (· = t) s ∧ Frame P s.mem t.mem :=
  step_of_raw fetch decode_18 pc inside live allowed run

/-- `0x8000038`: `f240 0100`. -/
theorem bound_19 {c : Code} (h : binds c) : c.fetchRaw 0x8000038#32 = some raw_19 :=
  h.fetchRaw (by decide +kernel)

private theorem decoded_19 : (decodeRaw raw_19).isSome := by decide +kernel
def instruction_19 : Instr := (decodeRaw raw_19).get decoded_19
theorem decode_19 : decodeRaw raw_19 = some instruction_19 :=
  (Option.some_get decoded_19).symm

theorem step_19 {prof : Profile} {c : Code} {P : Perm32} {D : Dom32} {s t : State}
    (fetch : c.fetchRaw 0x8000038#32 = some raw_19) (pc : s.pc = 0x8000038#32)
    (inside : D.mem 0x8000038#32) (live : s.halted = false)
    (allowed : InstrOk prof P instruction_19 s) (run : exec prof instruction_19 s = some t) :
    Reach prof c P D (· = t) s ∧ Frame P s.mem t.mem :=
  step_of_raw fetch decode_19 pc inside live allowed run

/-- `0x800003c`: `f2c2 0000`. -/
theorem bound_20 {c : Code} (h : binds c) : c.fetchRaw 0x800003c#32 = some raw_20 :=
  h.fetchRaw (by decide +kernel)

private theorem decoded_20 : (decodeRaw raw_20).isSome := by decide +kernel
def instruction_20 : Instr := (decodeRaw raw_20).get decoded_20
theorem decode_20 : decodeRaw raw_20 = some instruction_20 :=
  (Option.some_get decoded_20).symm

theorem step_20 {prof : Profile} {c : Code} {P : Perm32} {D : Dom32} {s t : State}
    (fetch : c.fetchRaw 0x800003c#32 = some raw_20) (pc : s.pc = 0x800003c#32)
    (inside : D.mem 0x800003c#32) (live : s.halted = false)
    (allowed : InstrOk prof P instruction_20 s) (run : exec prof instruction_20 s = some t) :
    Reach prof c P D (· = t) s ∧ Frame P s.mem t.mem :=
  step_of_raw fetch decode_20 pc inside live allowed run

/-- `0x8000040`: `f2c2 0100`. -/
theorem bound_21 {c : Code} (h : binds c) : c.fetchRaw 0x8000040#32 = some raw_21 :=
  h.fetchRaw (by decide +kernel)

private theorem decoded_21 : (decodeRaw raw_21).isSome := by decide +kernel
def instruction_21 : Instr := (decodeRaw raw_21).get decoded_21
theorem decode_21 : decodeRaw raw_21 = some instruction_21 :=
  (Option.some_get decoded_21).symm

theorem step_21 {prof : Profile} {c : Code} {P : Perm32} {D : Dom32} {s t : State}
    (fetch : c.fetchRaw 0x8000040#32 = some raw_21) (pc : s.pc = 0x8000040#32)
    (inside : D.mem 0x8000040#32) (live : s.halted = false)
    (allowed : InstrOk prof P instruction_21 s) (run : exec prof instruction_21 s = some t) :
    Reach prof c P D (· = t) s ∧ Frame P s.mem t.mem :=
  step_of_raw fetch decode_21 pc inside live allowed run

/-- `0x8000044`: `f7ff ffe2`. -/
theorem bound_22 {c : Code} (h : binds c) : c.fetchRaw 0x8000044#32 = some raw_22 :=
  h.fetchRaw (by decide +kernel)

private theorem decoded_22 : (decodeRaw raw_22).isSome := by decide +kernel
def instruction_22 : Instr := (decodeRaw raw_22).get decoded_22
theorem decode_22 : decodeRaw raw_22 = some instruction_22 :=
  (Option.some_get decoded_22).symm

theorem step_22 {prof : Profile} {c : Code} {P : Perm32} {D : Dom32} {s t : State}
    (fetch : c.fetchRaw 0x8000044#32 = some raw_22) (pc : s.pc = 0x8000044#32)
    (inside : D.mem 0x8000044#32) (live : s.halted = false)
    (allowed : InstrOk prof P instruction_22 s) (run : exec prof instruction_22 s = some t) :
    Reach prof c P D (· = t) s ∧ Frame P s.mem t.mem :=
  step_of_raw fetch decode_22 pc inside live allowed run

/-- `0x8000048`: `200f`. -/
theorem bound_23 {c : Code} (h : binds c) : c.fetchRaw 0x8000048#32 = some raw_23 :=
  h.fetchRaw (by decide +kernel)

private theorem decoded_23 : (decodeRaw raw_23).isSome := by decide +kernel
def instruction_23 : Instr := (decodeRaw raw_23).get decoded_23
theorem decode_23 : decodeRaw raw_23 = some instruction_23 :=
  (Option.some_get decoded_23).symm

theorem step_23 {prof : Profile} {c : Code} {P : Perm32} {D : Dom32} {s t : State}
    (fetch : c.fetchRaw 0x8000048#32 = some raw_23) (pc : s.pc = 0x8000048#32)
    (inside : D.mem 0x8000048#32) (live : s.halted = false)
    (allowed : InstrOk prof P instruction_23 s) (run : exec prof instruction_23 s = some t) :
    Reach prof c P D (· = t) s ∧ Frame P s.mem t.mem :=
  step_of_raw fetch decode_23 pc inside live allowed run

/-- `0x800004a`: `bd80`. -/
theorem bound_24 {c : Code} (h : binds c) : c.fetchRaw 0x800004a#32 = some raw_24 :=
  h.fetchRaw (by decide +kernel)

private theorem decoded_24 : (decodeRaw raw_24).isSome := by decide +kernel
def instruction_24 : Instr := (decodeRaw raw_24).get decoded_24
theorem decode_24 : decodeRaw raw_24 = some instruction_24 :=
  (Option.some_get decoded_24).symm

theorem step_24 {prof : Profile} {c : Code} {P : Perm32} {D : Dom32} {s t : State}
    (fetch : c.fetchRaw 0x800004a#32 = some raw_24) (pc : s.pc = 0x800004a#32)
    (inside : D.mem 0x800004a#32) (live : s.halted = false)
    (allowed : InstrOk prof P instruction_24 s) (run : exec prof instruction_24 s = some t) :
    Reach prof c P D (· = t) s ∧ Frame P s.mem t.mem :=
  step_of_raw fetch decode_24 pc inside live allowed run

/-- `0x800004c`: `b139`. -/
theorem bound_25 {c : Code} (h : binds c) : c.fetchRaw 0x800004c#32 = some raw_25 :=
  h.fetchRaw (by decide +kernel)

private theorem decoded_25 : (decodeRaw raw_25).isSome := by decide +kernel
def instruction_25 : Instr := (decodeRaw raw_25).get decoded_25
theorem decode_25 : decodeRaw raw_25 = some instruction_25 :=
  (Option.some_get decoded_25).symm

theorem step_25 {prof : Profile} {c : Code} {P : Perm32} {D : Dom32} {s t : State}
    (fetch : c.fetchRaw 0x800004c#32 = some raw_25) (pc : s.pc = 0x800004c#32)
    (inside : D.mem 0x800004c#32) (live : s.halted = false)
    (allowed : InstrOk prof P instruction_25 s) (run : exec prof instruction_25 s = some t) :
    Reach prof c P D (· = t) s ∧ Frame P s.mem t.mem :=
  step_of_raw fetch decode_25 pc inside live allowed run

/-- `0x800004e`: `1f02`. -/
theorem bound_26 {c : Code} (h : binds c) : c.fetchRaw 0x800004e#32 = some raw_26 :=
  h.fetchRaw (by decide +kernel)

private theorem decoded_26 : (decodeRaw raw_26).isSome := by decide +kernel
def instruction_26 : Instr := (decodeRaw raw_26).get decoded_26
theorem decode_26 : decodeRaw raw_26 = some instruction_26 :=
  (Option.some_get decoded_26).symm

theorem step_26 {prof : Profile} {c : Code} {P : Perm32} {D : Dom32} {s t : State}
    (fetch : c.fetchRaw 0x800004e#32 = some raw_26) (pc : s.pc = 0x800004e#32)
    (inside : D.mem 0x800004e#32) (live : s.halted = false)
    (allowed : InstrOk prof P instruction_26 s) (run : exec prof instruction_26 s = some t) :
    Reach prof c P D (· = t) s ∧ Frame P s.mem t.mem :=
  step_of_raw fetch decode_26 pc inside live allowed run

/-- `0x8000050`: `2000`. -/
theorem bound_27 {c : Code} (h : binds c) : c.fetchRaw 0x8000050#32 = some raw_27 :=
  h.fetchRaw (by decide +kernel)

private theorem decoded_27 : (decodeRaw raw_27).isSome := by decide +kernel
def instruction_27 : Instr := (decodeRaw raw_27).get decoded_27
theorem decode_27 : decodeRaw raw_27 = some instruction_27 :=
  (Option.some_get decoded_27).symm

theorem step_27 {prof : Profile} {c : Code} {P : Perm32} {D : Dom32} {s t : State}
    (fetch : c.fetchRaw 0x8000050#32 = some raw_27) (pc : s.pc = 0x8000050#32)
    (inside : D.mem 0x8000050#32) (live : s.halted = false)
    (allowed : InstrOk prof P instruction_27 s) (run : exec prof instruction_27 s = some t) :
    Reach prof c P D (· = t) s ∧ Frame P s.mem t.mem :=
  step_of_raw fetch decode_27 pc inside live allowed run

/-- `0x8000052`: `f852 3f04`. -/
theorem bound_28 {c : Code} (h : binds c) : c.fetchRaw 0x8000052#32 = some raw_28 :=
  h.fetchRaw (by decide +kernel)

private theorem decoded_28 : (decodeRaw raw_28).isSome := by decide +kernel
def instruction_28 : Instr := (decodeRaw raw_28).get decoded_28
theorem decode_28 : decodeRaw raw_28 = some instruction_28 :=
  (Option.some_get decoded_28).symm

theorem step_28 {prof : Profile} {c : Code} {P : Perm32} {D : Dom32} {s t : State}
    (fetch : c.fetchRaw 0x8000052#32 = some raw_28) (pc : s.pc = 0x8000052#32)
    (inside : D.mem 0x8000052#32) (live : s.halted = false)
    (allowed : InstrOk prof P instruction_28 s) (run : exec prof instruction_28 s = some t) :
    Reach prof c P D (· = t) s ∧ Frame P s.mem t.mem :=
  step_of_raw fetch decode_28 pc inside live allowed run

/-- `0x8000056`: `3901`. -/
theorem bound_29 {c : Code} (h : binds c) : c.fetchRaw 0x8000056#32 = some raw_29 :=
  h.fetchRaw (by decide +kernel)

private theorem decoded_29 : (decodeRaw raw_29).isSome := by decide +kernel
def instruction_29 : Instr := (decodeRaw raw_29).get decoded_29
theorem decode_29 : decodeRaw raw_29 = some instruction_29 :=
  (Option.some_get decoded_29).symm

theorem step_29 {prof : Profile} {c : Code} {P : Perm32} {D : Dom32} {s t : State}
    (fetch : c.fetchRaw 0x8000056#32 = some raw_29) (pc : s.pc = 0x8000056#32)
    (inside : D.mem 0x8000056#32) (live : s.halted = false)
    (allowed : InstrOk prof P instruction_29 s) (run : exec prof instruction_29 s = some t) :
    Reach prof c P D (· = t) s ∧ Frame P s.mem t.mem :=
  step_of_raw fetch decode_29 pc inside live allowed run

/-- `0x8000058`: `4418`. -/
theorem bound_30 {c : Code} (h : binds c) : c.fetchRaw 0x8000058#32 = some raw_30 :=
  h.fetchRaw (by decide +kernel)

private theorem decoded_30 : (decodeRaw raw_30).isSome := by decide +kernel
def instruction_30 : Instr := (decodeRaw raw_30).get decoded_30
theorem decode_30 : decodeRaw raw_30 = some instruction_30 :=
  (Option.some_get decoded_30).symm

theorem step_30 {prof : Profile} {c : Code} {P : Perm32} {D : Dom32} {s t : State}
    (fetch : c.fetchRaw 0x8000058#32 = some raw_30) (pc : s.pc = 0x8000058#32)
    (inside : D.mem 0x8000058#32) (live : s.halted = false)
    (allowed : InstrOk prof P instruction_30 s) (run : exec prof instruction_30 s = some t) :
    Reach prof c P D (· = t) s ∧ Frame P s.mem t.mem :=
  step_of_raw fetch decode_30 pc inside live allowed run

/-- `0x800005a`: `d1fa`. -/
theorem bound_31 {c : Code} (h : binds c) : c.fetchRaw 0x800005a#32 = some raw_31 :=
  h.fetchRaw (by decide +kernel)

private theorem decoded_31 : (decodeRaw raw_31).isSome := by decide +kernel
def instruction_31 : Instr := (decodeRaw raw_31).get decoded_31
theorem decode_31 : decodeRaw raw_31 = some instruction_31 :=
  (Option.some_get decoded_31).symm

theorem step_31 {prof : Profile} {c : Code} {P : Perm32} {D : Dom32} {s t : State}
    (fetch : c.fetchRaw 0x800005a#32 = some raw_31) (pc : s.pc = 0x800005a#32)
    (inside : D.mem 0x800005a#32) (live : s.halted = false)
    (allowed : InstrOk prof P instruction_31 s) (run : exec prof instruction_31 s = some t) :
    Reach prof c P D (· = t) s ∧ Frame P s.mem t.mem :=
  step_of_raw fetch decode_31 pc inside live allowed run

/-- `0x800005c`: `4770`. -/
theorem bound_32 {c : Code} (h : binds c) : c.fetchRaw 0x800005c#32 = some raw_32 :=
  h.fetchRaw (by decide +kernel)

private theorem decoded_32 : (decodeRaw raw_32).isSome := by decide +kernel
def instruction_32 : Instr := (decodeRaw raw_32).get decoded_32
theorem decode_32 : decodeRaw raw_32 = some instruction_32 :=
  (Option.some_get decoded_32).symm

theorem step_32 {prof : Profile} {c : Code} {P : Perm32} {D : Dom32} {s t : State}
    (fetch : c.fetchRaw 0x800005c#32 = some raw_32) (pc : s.pc = 0x800005c#32)
    (inside : D.mem 0x800005c#32) (live : s.halted = false)
    (allowed : InstrOk prof P instruction_32 s) (run : exec prof instruction_32 s = some t) :
    Reach prof c P D (· = t) s ∧ Frame P s.mem t.mem :=
  step_of_raw fetch decode_32 pc inside live allowed run

/-- `0x800005e`: `2000`. -/
theorem bound_33 {c : Code} (h : binds c) : c.fetchRaw 0x800005e#32 = some raw_33 :=
  h.fetchRaw (by decide +kernel)

private theorem decoded_33 : (decodeRaw raw_33).isSome := by decide +kernel
def instruction_33 : Instr := (decodeRaw raw_33).get decoded_33
theorem decode_33 : decodeRaw raw_33 = some instruction_33 :=
  (Option.some_get decoded_33).symm

theorem step_33 {prof : Profile} {c : Code} {P : Perm32} {D : Dom32} {s t : State}
    (fetch : c.fetchRaw 0x800005e#32 = some raw_33) (pc : s.pc = 0x800005e#32)
    (inside : D.mem 0x800005e#32) (live : s.halted = false)
    (allowed : InstrOk prof P instruction_33 s) (run : exec prof instruction_33 s = some t) :
    Reach prof c P D (· = t) s ∧ Frame P s.mem t.mem :=
  step_of_raw fetch decode_33 pc inside live allowed run

/-- `0x8000060`: `4770`. -/
theorem bound_34 {c : Code} (h : binds c) : c.fetchRaw 0x8000060#32 = some raw_34 :=
  h.fetchRaw (by decide +kernel)

private theorem decoded_34 : (decodeRaw raw_34).isSome := by decide +kernel
def instruction_34 : Instr := (decodeRaw raw_34).get decoded_34
theorem decode_34 : decodeRaw raw_34 = some instruction_34 :=
  (Option.some_get decoded_34).symm

theorem step_34 {prof : Profile} {c : Code} {P : Perm32} {D : Dom32} {s t : State}
    (fetch : c.fetchRaw 0x8000060#32 = some raw_34) (pc : s.pc = 0x8000060#32)
    (inside : D.mem 0x8000060#32) (live : s.halted = false)
    (allowed : InstrOk prof P instruction_34 s) (run : exec prof instruction_34 s = some t) :
    Reach prof c P D (· = t) s ∧ Frame P s.mem t.mem :=
  step_of_raw fetch decode_34 pc inside live allowed run

/-- `0x8000062`: `2900`. -/
theorem bound_35 {c : Code} (h : binds c) : c.fetchRaw 0x8000062#32 = some raw_35 :=
  h.fetchRaw (by decide +kernel)

private theorem decoded_35 : (decodeRaw raw_35).isSome := by decide +kernel
def instruction_35 : Instr := (decodeRaw raw_35).get decoded_35
theorem decode_35 : decodeRaw raw_35 = some instruction_35 :=
  (Option.some_get decoded_35).symm

theorem step_35 {prof : Profile} {c : Code} {P : Perm32} {D : Dom32} {s t : State}
    (fetch : c.fetchRaw 0x8000062#32 = some raw_35) (pc : s.pc = 0x8000062#32)
    (inside : D.mem 0x8000062#32) (live : s.halted = false)
    (allowed : InstrOk prof P instruction_35 s) (run : exec prof instruction_35 s = some t) :
    Reach prof c P D (· = t) s ∧ Frame P s.mem t.mem :=
  step_of_raw fetch decode_35 pc inside live allowed run

/-- `0x8000064`: `bf08`. -/
theorem bound_36 {c : Code} (h : binds c) : c.fetchRaw 0x8000064#32 = some raw_36 :=
  h.fetchRaw (by decide +kernel)

private theorem decoded_36 : (decodeRaw raw_36).isSome := by decide +kernel
def instruction_36 : Instr := (decodeRaw raw_36).get decoded_36
theorem decode_36 : decodeRaw raw_36 = some instruction_36 :=
  (Option.some_get decoded_36).symm

theorem step_36 {prof : Profile} {c : Code} {P : Perm32} {D : Dom32} {s t : State}
    (fetch : c.fetchRaw 0x8000064#32 = some raw_36) (pc : s.pc = 0x8000064#32)
    (inside : D.mem 0x8000064#32) (live : s.halted = false)
    (allowed : InstrOk prof P instruction_36 s) (run : exec prof instruction_36 s = some t) :
    Reach prof c P D (· = t) s ∧ Frame P s.mem t.mem :=
  step_of_raw fetch decode_36 pc inside live allowed run

/-- `0x8000066`: `4770`. -/
theorem bound_37 {c : Code} (h : binds c) : c.fetchRaw 0x8000066#32 = some raw_37 :=
  h.fetchRaw (by decide +kernel)

private theorem decoded_37 : (decodeRaw raw_37).isSome := by decide +kernel
def instruction_37 : Instr := (decodeRaw raw_37).get decoded_37
theorem decode_37 : decodeRaw raw_37 = some instruction_37 :=
  (Option.some_get decoded_37).symm

theorem step_37 {prof : Profile} {c : Code} {P : Perm32} {D : Dom32} {s t : State}
    (fetch : c.fetchRaw 0x8000066#32 = some raw_37) (pc : s.pc = 0x8000066#32)
    (inside : D.mem 0x8000066#32) (live : s.halted = false)
    (allowed : InstrOk prof P instruction_37 s) (run : exec prof instruction_37 s = some t) :
    Reach prof c P D (· = t) s ∧ Frame P s.mem t.mem :=
  step_of_raw fetch decode_37 pc inside live allowed run

/-- `0x8000068`: `3804`. -/
theorem bound_38 {c : Code} (h : binds c) : c.fetchRaw 0x8000068#32 = some raw_38 :=
  h.fetchRaw (by decide +kernel)

private theorem decoded_38 : (decodeRaw raw_38).isSome := by decide +kernel
def instruction_38 : Instr := (decodeRaw raw_38).get decoded_38
theorem decode_38 : decodeRaw raw_38 = some instruction_38 :=
  (Option.some_get decoded_38).symm

theorem step_38 {prof : Profile} {c : Code} {P : Perm32} {D : Dom32} {s t : State}
    (fetch : c.fetchRaw 0x8000068#32 = some raw_38) (pc : s.pc = 0x8000068#32)
    (inside : D.mem 0x8000068#32) (live : s.halted = false)
    (allowed : InstrOk prof P instruction_38 s) (run : exec prof instruction_38 s = some t) :
    Reach prof c P D (· = t) s ∧ Frame P s.mem t.mem :=
  step_of_raw fetch decode_38 pc inside live allowed run

/-- `0x800006a`: `3901`. -/
theorem bound_39 {c : Code} (h : binds c) : c.fetchRaw 0x800006a#32 = some raw_39 :=
  h.fetchRaw (by decide +kernel)

private theorem decoded_39 : (decodeRaw raw_39).isSome := by decide +kernel
def instruction_39 : Instr := (decodeRaw raw_39).get decoded_39
theorem decode_39 : decodeRaw raw_39 = some instruction_39 :=
  (Option.some_get decoded_39).symm

theorem step_39 {prof : Profile} {c : Code} {P : Perm32} {D : Dom32} {s t : State}
    (fetch : c.fetchRaw 0x800006a#32 = some raw_39) (pc : s.pc = 0x800006a#32)
    (inside : D.mem 0x800006a#32) (live : s.halted = false)
    (allowed : InstrOk prof P instruction_39 s) (run : exec prof instruction_39 s = some t) :
    Reach prof c P D (· = t) s ∧ Frame P s.mem t.mem :=
  step_of_raw fetch decode_39 pc inside live allowed run

/-- `0x800006c`: `f840 2f04`. -/
theorem bound_40 {c : Code} (h : binds c) : c.fetchRaw 0x800006c#32 = some raw_40 :=
  h.fetchRaw (by decide +kernel)

private theorem decoded_40 : (decodeRaw raw_40).isSome := by decide +kernel
def instruction_40 : Instr := (decodeRaw raw_40).get decoded_40
theorem decode_40 : decodeRaw raw_40 = some instruction_40 :=
  (Option.some_get decoded_40).symm

theorem step_40 {prof : Profile} {c : Code} {P : Perm32} {D : Dom32} {s t : State}
    (fetch : c.fetchRaw 0x800006c#32 = some raw_40) (pc : s.pc = 0x800006c#32)
    (inside : D.mem 0x800006c#32) (live : s.halted = false)
    (allowed : InstrOk prof P instruction_40 s) (run : exec prof instruction_40 s = some t) :
    Reach prof c P D (· = t) s ∧ Frame P s.mem t.mem :=
  step_of_raw fetch decode_40 pc inside live allowed run

/-- `0x8000070`: `d1fb`. -/
theorem bound_41 {c : Code} (h : binds c) : c.fetchRaw 0x8000070#32 = some raw_41 :=
  h.fetchRaw (by decide +kernel)

private theorem decoded_41 : (decodeRaw raw_41).isSome := by decide +kernel
def instruction_41 : Instr := (decodeRaw raw_41).get decoded_41
theorem decode_41 : decodeRaw raw_41 = some instruction_41 :=
  (Option.some_get decoded_41).symm

theorem step_41 {prof : Profile} {c : Code} {P : Perm32} {D : Dom32} {s t : State}
    (fetch : c.fetchRaw 0x8000070#32 = some raw_41) (pc : s.pc = 0x8000070#32)
    (inside : D.mem 0x8000070#32) (live : s.halted = false)
    (allowed : InstrOk prof P instruction_41 s) (run : exec prof instruction_41 s = some t) :
    Reach prof c P D (· = t) s ∧ Frame P s.mem t.mem :=
  step_of_raw fetch decode_41 pc inside live allowed run

/-- `0x8000072`: `4770`. -/
theorem bound_42 {c : Code} (h : binds c) : c.fetchRaw 0x8000072#32 = some raw_42 :=
  h.fetchRaw (by decide +kernel)

private theorem decoded_42 : (decodeRaw raw_42).isSome := by decide +kernel
def instruction_42 : Instr := (decodeRaw raw_42).get decoded_42
theorem decode_42 : decodeRaw raw_42 = some instruction_42 :=
  (Option.some_get decoded_42).symm

theorem step_42 {prof : Profile} {c : Code} {P : Perm32} {D : Dom32} {s t : State}
    (fetch : c.fetchRaw 0x8000072#32 = some raw_42) (pc : s.pc = 0x8000072#32)
    (inside : D.mem 0x8000072#32) (live : s.halted = false)
    (allowed : InstrOk prof P instruction_42 s) (run : exec prof instruction_42 s = some t) :
    Reach prof c P D (· = t) s ∧ Frame P s.mem t.mem :=
  step_of_raw fetch decode_42 pc inside live allowed run

end «CortexM7Kernels»
