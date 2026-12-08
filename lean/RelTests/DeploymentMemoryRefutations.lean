import NoCompiler.Rel.Symbolic.Arith

/-! Arithmetic refutations recorded by the deployment memory checker and minimized
with the production certificate generator. The kernel checks each entry before
the symbolic checker replays the table. -/

namespace NoCompiler.Deployment.Fixtures.Memory

private def rvSumTable : Rel.RefTable := [
  ([((.br .beq (.rop .add (.rop .add (.rop .mul (.lit 0x8#64) (.var 11)) (.rop .mul (.lit
      0xffffffffffffffff#64) (.var 46))) (.lit 0xfffffffffffffff8#64)) (.lit 0x0#64)), true),
    ((.br .bltu (.var 46) (.rop .add (.rop .mul (.lit 0x8#64) (.var 11)) (.rop .mul (.lit
      0xfffffffffffffff8#64) (.var 43)))), true),
    ((.br .beq (.rop .add (.var 43) (.lit 0xffffffffffffffff#64)) (.lit 0x0#64)), true)],
    [[(.hyp 2), (.hyp 3), (.hyp 4), (.hyp 5), (.hyp 6), (.hyp 7), (.hyp 8), (.hyp 9), (.hyp 10), (.hyp
      11), (.hyp 13), (.hyp 14), (.hyp 15), (.hyp 16), (.hyp 17), (.hyp 18), (.comb 0 1 4 1), (.tight
      16), (.comb 1 1 5 1), (.tight 18), (.comb 8 1 4 1), (.comb 9 1 5 1), (.comb 12 1 15 8), (.comb 11 1
      14 8), (.comb 3 1 14 1), (.tight 24), (.comb 2 1 15 1), (.tight 26), (.comb 6 1 20 1), (.tight 28),
      (.comb 7 1 21 1), (.tight 30), (.comb 13 1 21 1), (.comb 23 1 27 147573952589676412928), (.comb 22
      1 25 147573952589676412928), (.comb 32 1 33 1), (.tight 35), (.comb 10 1 34 1), (.tight 37), (.comb
      17 1 31 1), (.tight 39), (.comb 29 1 19 1), (.tight 41), (.comb 29 1 38 1), (.tight 43), (.comb 36
      1 42 1), (.comb 44 1 40 1), (.comb 45 1 46 1)]]),
  ([((.br .bltu (.lit 0x2000000000000000#64) (.var 11)), false),
    ((.br .bltu (.var 46) (.rop .add (.rop .mul (.lit 0x8#64) (.var 11)) (.rop .mul (.lit
      0xfffffffffffffff8#64) (.var 43)))), true),
    ((.br .beq (.rop .add (.rop .add (.rop .mul (.lit 0x8#64) (.var 11)) (.rop .mul (.lit
      0xffffffffffffffff#64) (.var 46))) (.lit 0xfffffffffffffff8#64)) (.lit 0x0#64)), true),
    ((.br .beq (.var 43) (.lit 0x0#64)), false),
    ((.br .bltu (.var 11) (.var 43)), false)],
    [[(.hyp 0), (.hyp 1), (.hyp 2), (.hyp 3), (.hyp 4), (.hyp 5), (.hyp 7), (.hyp 8), (.hyp 9), (.hyp
      12), (.hyp 13), (.hyp 14), (.hyp 15), (.hyp 17), (.hyp 18), (.hyp 19), (.hyp 20), (.hyp 21), (.hyp
      22), (.hyp 23), (.hyp 24), (.hyp 25), (.hyp 26), (.hyp 27), (.hyp 28), (.hyp 29), (.hyp 32), (.hyp
      33), (.hyp 34), (.hyp 35), (.hyp 36), (.hyp 37), (.hyp 38), (.comb 6 1 8 1), (.tight 33), (.comb 11
      1 7 1), (.comb 32 1 31 1), (.comb 29 1 31 1), (.comb 28 1 30 1), (.comb 35 1 34
      18446744073709551616), (.comb 36 1 26 1), (.comb 10 1 26 1), (.tight 41), (.comb 9 1 27 1), (.tight
      43), (.comb 39 1 27 1), (.comb 2 1 14 1), (.comb 3 1 13 1), (.comb 20 1 13 1), (.comb 21 1 14 1),
      (.comb 45 1 42 18446744073709551616), (.comb 40 1 44 18446744073709551616), (.comb 47 1 49 1),
      (.tight 52), (.comb 46 1 48 1), (.tight 54), (.comb 12 1 48 1), (.tight 56), (.comb 19 1 49 1),
      (.comb 25 1 23 1), (.comb 24 1 22 1), (.comb 58 1 17 1), (.tight 61), (.comb 15 1 17 1), (.tight
      63), (.comb 16 1 18 1), (.tight 65), (.comb 60 1 37 1), (.tight 67), (.comb 60 1 62 1), (.tight
      69), (.comb 60 1 64 1), (.comb 38 1 59 1), (.tight 72), (.comb 38 1 5 1), (.tight 74), (.comb 4 1
      37 1), (.tight 76), (.comb 66 1 51 1), (.tight 78), (.comb 66 1 62 1), (.comb 75 1 68 1), (.comb 77
      1 73 1), (.comb 79 1 73 8), (.comb 71 1 82 18446744073709551616), (.comb 70 1 82 8), (.comb 83 1 81
      8), (.comb 57 1 53 1), (.tight 87), (.comb 57 1 50 1), (.tight 89), (.comb 55 1 80 1), (.tight 91),
      (.comb 0 1 50 1), (.tight 93), (.comb 84 1 1 1), (.tight 95), (.comb 85 1 86 1), (.comb 96 1 86 1),
      (.tight 98), (.comb 90 1 99 8), (.comb 97 1 94 8), (.comb 100 1 92 1), (.comb 101 1 88 1), (.comb
      103 1 102 1)]]),
  ([((.br .bltu (.var 11) (.var 11)), true)],
    [[(.hyp 10)]]),
  ([((.br .beq (.rop .add (.var 43) (.lit 0xffffffffffffffff#64)) (.lit 0x0#64)), true),
    ((.br .beq (.var 11) (.lit 0x0#64)), true),
    ((.br .bltu (.var 11) (.var 43)), false)],
    [[(.hyp 2), (.hyp 3), (.hyp 4), (.hyp 5), (.hyp 6), (.hyp 7), (.hyp 9), (.hyp 10), (.hyp 11), (.hyp
      12), (.hyp 14), (.hyp 15), (.hyp 16), (.comb 10 1 3 1), (.comb 11 1 2 1), (.comb 12 1 7 1), (.comb
      6 1 8 1), (.comb 9 1 13 1), (.tight 17), (.comb 15 1 14 1), (.comb 16 1 4 1), (.tight 20), (.comb 1
      1 4 1), (.tight 22), (.comb 0 1 5 1), (.tight 24), (.comb 19 1 5 1), (.tight 26), (.comb 27 1 18
      1), (.comb 21 1 25 1), (.comb 28 1 23 1), (.comb 29 1 30 1)]]),
  ([((.br .bltu (.var 11) (.rop .add (.var 43) (.lit 0xffffffffffffffff#64))), true),
    ((.br .beq (.var 43) (.lit 0x0#64)), false),
    ((.br .bltu (.var 11) (.var 43)), false)],
    [[(.hyp 2), (.hyp 3), (.hyp 9), (.hyp 10), (.hyp 11), (.hyp 12), (.hyp 13), (.hyp 14), (.hyp 15),
      (.hyp 16), (.hyp 21), (.hyp 23), (.hyp 24), (.hyp 25), (.comb 13 1 12 1), (.comb 10 1 11 1), (.comb
      9 1 7 1), (.comb 8 1 6 1), (.comb 0 1 4 1), (.comb 1 1 3 1), (.comb 14 1 3 1), (.comb 15 1 4 1),
      (.comb 16 1 3 1), (.comb 17 1 4 1), (.comb 20 1 5 1), (.tight 24), (.comb 18 1 22 1), (.tight 26),
      (.comb 21 1 22 1), (.tight 28), (.comb 23 1 2 1), (.tight 30), (.comb 23 1 19 1), (.tight 32),
      (.comb 29 1 25 1), (.comb 31 1 27 1), (.comb 34 1 33 1), (.comb 35 1 36 1)]]),
  ([((.br .beq (.var 11) (.lit 0x0#64)), true),
    ((.br .beq (.var 43) (.lit 0x0#64)), false),
    ((.br .bltu (.var 11) (.var 43)), false)],
    [[(.hyp 2), (.hyp 3), (.hyp 4), (.hyp 5), (.hyp 6), (.hyp 7), (.hyp 8), (.hyp 9), (.hyp 11), (.hyp
      12), (.hyp 13), (.hyp 14), (.hyp 16), (.hyp 17), (.hyp 18), (.comb 9 1 3 1), (.comb 10 1 2 1),
      (.comb 14 1 13 1), (.comb 11 1 12 1), (.comb 8 1 16 1), (.tight 19), (.comb 17 1 15 1), (.comb 7 1
      5 1), (.comb 6 1 4 1), (.comb 21 1 20 18446744073709551616), (.comb 23 1 24 1), (.tight 25), (.comb
      22 1 18 1), (.tight 27), (.comb 1 1 18 1), (.tight 29), (.comb 0 1 24 1), (.tight 31), (.comb 28 1
      32 1), (.comb 26 1 30 1), (.comb 33 1 34 1)]]),
  ([((.br .beq (.rop .add (.var 43) (.lit 0xffffffffffffffff#64)) (.lit 0x0#64)), false),
    ((.br .beq (.rop .add (.rop .mul (.lit 0x8#64) (.var 43)) (.lit 0xfffffffffffffff8#64)) (.lit
      0x0#64)), true),
    ((.br .bltu (.lit 0x2000000000000000#64) (.var 11)), false),
    ((.br .bltu (.var 11) (.var 43)), false)],
    [[(.hyp 0), (.hyp 1), (.hyp 4), (.hyp 5), (.hyp 6), (.hyp 7), (.hyp 8), (.tight 6), (.hyp 9), (.tight
      8), (.hyp 11), (.hyp 12), (.hyp 13), (.hyp 16), (.hyp 17), (.hyp 18), (.hyp 21), (.hyp 22), (.hyp
      23), (.hyp 25), (.hyp 26), (.hyp 27), (.comb 0 1 3 1), (.comb 1 1 2 1), (.comb 7 1 3 1), (.comb 9 1
      2 1), (.comb 19 1 3 1), (.comb 20 1 2 1), (.comb 21 1 16 1), (.comb 15 1 17 1), (.comb 14 1 16 1),
      (.tight 30), (.comb 13 1 17 1), (.tight 32), (.comb 18 1 26 1), (.comb 28 1 27 1), (.comb 29 1 31
      18446744073709551616), (.comb 35 1 33 18446744073709551616), (.comb 34 1 25 1), (.tight 38), (.comb
      23 1 24 1), (.tight 40), (.comb 22 1 25 1), (.tight 42), (.comb 4 1 25 1), (.tight 44), (.comb 5 1
      24 1), (.tight 46), (.comb 37 1 24 1), (.comb 36 1 11 1), (.comb 10 1 12 1), (.tight 50), (.comb 49
      1 51 18446744073709551616), (.comb 48 1 52 1), (.tight 53), (.comb 47 1 39 1), (.tight 55), (.comb
      45 1 54 1), (.tight 57), (.comb 43 1 54 1), (.tight 59), (.comb 41 1 39 1), (.tight 61), (.comb 58
      1 62 1), (.comb 56 1 60 1), (.comb 64 1 63 1)]])
]

private theorem rvSumTableOk : Rel.TableOk rvSumTable := by
  refine ⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨?_, trivial⟩⟩⟩⟩⟩⟩⟩
  all_goals decide +kernel

def rvSumDec := Rel.decArithWith (Rel.refutesV rvSumTable)

theorem rvSumDecSound : Rel.DecSound rvSumDec :=
  Rel.decArithWith_sound (Rel.refutesV_sound rvSumTableOk)

private def armSumTable : Rel.RefTable := [
  ([((.br .beq (.rop .add (.rop .add (.rop .mul (.lit 0x8#64) (.var 1)) (.rop .mul (.lit
      0xffffffffffffffff#64) (.var 46))) (.lit 0xfffffffffffffff8#64)) (.lit 0x0#64)), true),
    ((.br .bltu (.var 46) (.rop .add (.rop .mul (.lit 0x8#64) (.var 1)) (.rop .mul (.lit
      0xfffffffffffffff8#64) (.var 33)))), true),
    ((.br .beq (.rop .add (.var 33) (.lit 0xffffffffffffffff#64)) (.lit 0x0#64)), true)],
    [[(.hyp 2), (.hyp 3), (.hyp 4), (.hyp 5), (.hyp 6), (.hyp 7), (.hyp 8), (.hyp 9), (.hyp 10), (.hyp
      11), (.hyp 13), (.hyp 14), (.hyp 15), (.hyp 16), (.hyp 17), (.hyp 18), (.comb 0 1 4 1), (.tight
      16), (.comb 1 1 5 1), (.tight 18), (.comb 8 1 4 1), (.comb 9 1 5 1), (.comb 12 1 15 8), (.comb 11 1
      14 8), (.comb 3 1 14 1), (.tight 24), (.comb 2 1 15 1), (.tight 26), (.comb 6 1 20 1), (.tight 28),
      (.comb 7 1 21 1), (.tight 30), (.comb 13 1 21 1), (.comb 23 1 27 147573952589676412928), (.comb 22
      1 25 147573952589676412928), (.comb 32 1 33 1), (.tight 35), (.comb 10 1 34 1), (.tight 37), (.comb
      17 1 31 1), (.tight 39), (.comb 29 1 19 1), (.tight 41), (.comb 29 1 38 1), (.tight 43), (.comb 36
      1 42 1), (.comb 44 1 40 1), (.comb 45 1 46 1)]]),
  ([((.br .bltu (.lit 0x2000000000000000#64) (.var 1)), false),
    ((.br .bltu (.var 46) (.rop .add (.rop .mul (.lit 0x8#64) (.var 1)) (.rop .mul (.lit
      0xfffffffffffffff8#64) (.var 33)))), true),
    ((.br .beq (.rop .add (.rop .add (.rop .mul (.lit 0x8#64) (.var 1)) (.rop .mul (.lit
      0xffffffffffffffff#64) (.var 46))) (.lit 0xfffffffffffffff8#64)) (.lit 0x0#64)), true),
    ((.br .beq (.var 33) (.lit 0x0#64)), false),
    ((.br .bltu (.var 1) (.var 33)), false)],
    [[(.hyp 0), (.hyp 1), (.hyp 2), (.hyp 3), (.hyp 4), (.hyp 5), (.hyp 7), (.hyp 8), (.hyp 9), (.hyp
      12), (.hyp 13), (.hyp 14), (.hyp 15), (.hyp 17), (.hyp 18), (.hyp 19), (.hyp 20), (.hyp 21), (.hyp
      22), (.hyp 23), (.hyp 24), (.hyp 25), (.hyp 26), (.hyp 27), (.hyp 28), (.hyp 29), (.hyp 32), (.hyp
      33), (.hyp 34), (.hyp 35), (.hyp 36), (.hyp 37), (.hyp 38), (.comb 6 1 8 1), (.tight 33), (.comb 11
      1 7 1), (.comb 32 1 31 1), (.comb 29 1 31 1), (.comb 28 1 30 1), (.comb 35 1 34
      18446744073709551616), (.comb 36 1 26 1), (.comb 10 1 26 1), (.tight 41), (.comb 9 1 27 1), (.tight
      43), (.comb 39 1 27 1), (.comb 2 1 14 1), (.comb 3 1 13 1), (.comb 20 1 13 1), (.comb 21 1 14 1),
      (.comb 45 1 42 18446744073709551616), (.comb 40 1 44 18446744073709551616), (.comb 47 1 49 1),
      (.tight 52), (.comb 46 1 48 1), (.tight 54), (.comb 12 1 48 1), (.tight 56), (.comb 19 1 49 1),
      (.comb 25 1 23 1), (.comb 24 1 22 1), (.comb 58 1 17 1), (.tight 61), (.comb 15 1 17 1), (.tight
      63), (.comb 16 1 18 1), (.tight 65), (.comb 60 1 37 1), (.tight 67), (.comb 60 1 62 1), (.tight
      69), (.comb 60 1 64 1), (.comb 38 1 59 1), (.tight 72), (.comb 38 1 5 1), (.tight 74), (.comb 4 1
      37 1), (.tight 76), (.comb 66 1 51 1), (.tight 78), (.comb 66 1 62 1), (.comb 75 1 68 1), (.comb 77
      1 73 1), (.comb 79 1 73 8), (.comb 71 1 82 18446744073709551616), (.comb 70 1 82 8), (.comb 83 1 81
      8), (.comb 57 1 53 1), (.tight 87), (.comb 57 1 50 1), (.tight 89), (.comb 55 1 80 1), (.tight 91),
      (.comb 0 1 50 1), (.tight 93), (.comb 84 1 1 1), (.tight 95), (.comb 85 1 86 1), (.comb 96 1 86 1),
      (.tight 98), (.comb 90 1 99 8), (.comb 97 1 94 8), (.comb 100 1 92 1), (.comb 101 1 88 1), (.comb
      103 1 102 1)]]),
  ([((.br .bltu (.var 1) (.var 1)), true)],
    [[(.hyp 10)]]),
  ([((.br .beq (.rop .add (.var 33) (.lit 0xffffffffffffffff#64)) (.lit 0x0#64)), true),
    ((.br .beq (.var 1) (.lit 0x0#64)), true),
    ((.br .bltu (.var 1) (.var 33)), false)],
    [[(.hyp 2), (.hyp 3), (.hyp 4), (.hyp 5), (.hyp 6), (.hyp 7), (.hyp 9), (.hyp 10), (.hyp 11), (.hyp
      12), (.hyp 14), (.hyp 15), (.hyp 16), (.comb 10 1 3 1), (.comb 11 1 2 1), (.comb 12 1 7 1), (.comb
      6 1 8 1), (.comb 9 1 13 1), (.tight 17), (.comb 15 1 14 1), (.comb 16 1 4 1), (.tight 20), (.comb 1
      1 4 1), (.tight 22), (.comb 0 1 5 1), (.tight 24), (.comb 19 1 5 1), (.tight 26), (.comb 27 1 18
      1), (.comb 21 1 25 1), (.comb 28 1 23 1), (.comb 29 1 30 1)]]),
  ([((.br .bltu (.var 1) (.rop .add (.var 33) (.lit 0xffffffffffffffff#64))), true),
    ((.br .beq (.var 33) (.lit 0x0#64)), false),
    ((.br .bltu (.var 1) (.var 33)), false)],
    [[(.hyp 2), (.hyp 3), (.hyp 9), (.hyp 10), (.hyp 11), (.hyp 12), (.hyp 13), (.hyp 14), (.hyp 15),
      (.hyp 16), (.hyp 21), (.hyp 23), (.hyp 24), (.hyp 25), (.comb 13 1 12 1), (.comb 10 1 11 1), (.comb
      9 1 7 1), (.comb 8 1 6 1), (.comb 0 1 4 1), (.comb 1 1 3 1), (.comb 14 1 3 1), (.comb 15 1 4 1),
      (.comb 16 1 3 1), (.comb 17 1 4 1), (.comb 20 1 5 1), (.tight 24), (.comb 18 1 22 1), (.tight 26),
      (.comb 21 1 22 1), (.tight 28), (.comb 23 1 2 1), (.tight 30), (.comb 23 1 19 1), (.tight 32),
      (.comb 29 1 25 1), (.comb 31 1 27 1), (.comb 34 1 33 1), (.comb 35 1 36 1)]]),
  ([((.br .beq (.var 1) (.lit 0x0#64)), true),
    ((.br .beq (.var 33) (.lit 0x0#64)), false),
    ((.br .bltu (.var 1) (.var 33)), false)],
    [[(.hyp 2), (.hyp 3), (.hyp 4), (.hyp 5), (.hyp 6), (.hyp 7), (.hyp 8), (.hyp 9), (.hyp 11), (.hyp
      12), (.hyp 13), (.hyp 14), (.hyp 16), (.hyp 17), (.hyp 18), (.comb 9 1 3 1), (.comb 10 1 2 1),
      (.comb 14 1 13 1), (.comb 11 1 12 1), (.comb 8 1 16 1), (.tight 19), (.comb 17 1 15 1), (.comb 7 1
      5 1), (.comb 6 1 4 1), (.comb 21 1 20 18446744073709551616), (.comb 23 1 24 1), (.tight 25), (.comb
      22 1 18 1), (.tight 27), (.comb 1 1 18 1), (.tight 29), (.comb 0 1 24 1), (.tight 31), (.comb 28 1
      32 1), (.comb 26 1 30 1), (.comb 33 1 34 1)]])
]

private theorem armSumTableOk : Rel.TableOk armSumTable := by
  refine ⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨?_, trivial⟩⟩⟩⟩⟩⟩
  all_goals decide +kernel

def armSumDec := Rel.decArithWith (Rel.refutesV armSumTable)

theorem armSumDecSound : Rel.DecSound armSumDec :=
  Rel.decArithWith_sound (Rel.refutesV_sound armSumTableOk)

private def rvMemcpyTable : Rel.RefTable := [
  ([((.br .beq (.var 12) (.lit 0x0#64)), true),
    ((.br .beq (.var 32) (.lit 0x0#64)), false),
    ((.br .bltu (.var 12) (.var 32)), false)],
    [[(.hyp 2), (.hyp 3), (.hyp 4), (.hyp 5), (.hyp 6), (.hyp 7), (.hyp 8), (.hyp 9), (.hyp 11), (.hyp
      12), (.hyp 13), (.hyp 14), (.hyp 16), (.hyp 17), (.hyp 18), (.comb 9 1 3 1), (.comb 10 1 2 1),
      (.comb 14 1 13 1), (.comb 11 1 12 1), (.comb 8 1 16 1), (.tight 19), (.comb 17 1 15 1), (.comb 7 1
      5 1), (.comb 6 1 4 1), (.comb 21 1 20 18446744073709551616), (.comb 23 1 24 1), (.tight 25), (.comb
      22 1 18 1), (.tight 27), (.comb 1 1 18 1), (.tight 29), (.comb 0 1 24 1), (.tight 31), (.comb 28 1
      32 1), (.comb 26 1 30 1), (.comb 33 1 34 1)]]),
  ([((.br .beq (.var 12) (.lit 0x0#64)), true),
    ((.br .beq (.rop .add (.var 32) (.lit 0xffffffffffffffff#64)) (.lit 0x0#64)), true),
    ((.br .bltu (.var 12) (.var 32)), false)],
    [[(.hyp 2), (.hyp 3), (.hyp 4), (.hyp 5), (.hyp 6), (.hyp 7), (.hyp 9), (.hyp 10), (.hyp 11), (.hyp
      12), (.hyp 14), (.hyp 15), (.hyp 16), (.comb 7 1 3 1), (.comb 8 1 2 1), (.comb 12 1 11 1), (.comb 9
      1 10 1), (.comb 6 1 14 1), (.tight 17), (.comb 15 1 13 1), (.comb 16 1 5 1), (.tight 20), (.comb 1
      1 4 1), (.tight 22), (.comb 0 1 5 1), (.tight 24), (.comb 19 1 4 1), (.tight 26), (.comb 27 1 18
      1), (.comb 21 1 23 1), (.comb 28 1 25 1), (.comb 30 1 29 1)]]),
  ([((.br .beq (.rop .add (.rop .add (.var 12) (.rop .mul (.lit 0xffffffffffffffff#64) (.var 47))) (.lit
      0xffffffffffffffff#64)) (.lit 0x0#64)), true),
    ((.br .bltu (.var 47) (.rop .add (.var 12) (.rop .mul (.lit 0xffffffffffffffff#64) (.var 32)))),
      true),
    ((.br .beq (.var 32) (.lit 0x0#64)), false),
    ((.br .bltu (.var 12) (.var 32)), false)],
    [[(.hyp 0), (.hyp 1), (.hyp 2), (.hyp 3), (.hyp 4), (.hyp 5), (.hyp 6), (.hyp 7), (.hyp 8), (.hyp
      10), (.hyp 11), (.hyp 13), (.hyp 14), (.hyp 15), (.hyp 16), (.hyp 17), (.hyp 18), (.hyp 19), (.hyp
      20), (.hyp 22), (.hyp 23), (.hyp 24), (.hyp 25), (.hyp 26), (.hyp 27), (.hyp 28), (.hyp 29), (.comb
      0 1 7 1), (.comb 1 1 6 1), (.comb 12 1 7 1), (.comb 13 1 6 1), (.comb 20 1 7 1), (.comb 21 1 6 1),
      (.comb 26 1 25 1), (.comb 23 1 25 1), (.comb 22 1 24 1), (.comb 19 1 32 1), (.comb 33 1 31 1),
      (.comb 18 1 16 1), (.comb 17 1 15 1), (.comb 37 1 30 1), (.comb 4 1 29 1), (.comb 5 1 30 1), (.comb
      34 1 30 1), (.comb 35 1 29 1), (.comb 38 1 30 1), (.comb 39 1 29 1), (.comb 14 1 10 1), (.comb 8 1
      9 1), (.comb 45 1 44 1), (.tight 49), (.comb 45 1 41 1), (.tight 51), (.comb 43 1 46 1), (.tight
      53), (.comb 42 1 46 1), (.tight 55), (.comb 40 1 46 1), (.comb 40 1 11 1), (.tight 58), (.comb 47 1
      46 1), (.tight 60), (.comb 52 1 54 1), (.comb 56 1 50 1), (.comb 57 1 50 18446744073709551616),
      (.comb 61 1 50 1), (.comb 59 1 63 1), (.comb 65 1 62 1), (.comb 64 1 28 1), (.tight 68), (.comb 48
      1 3 1), (.tight 70), (.comb 2 1 36 1), (.tight 72), (.comb 27 1 36 1), (.tight 74), (.comb 73 1 67
      1), (.comb 66 1 75 1), (.comb 76 1 69 1), (.comb 78 1 71 1), (.comb 77 1 79 1)]]),
  ([((.br .bltu (.var 12) (.var 12)), true)],
    [[(.hyp 10)]]),
  ([((.br .beq (.rop .add (.rop .add (.var 12) (.rop .mul (.lit 0xffffffffffffffff#64) (.var 47))) (.lit
      0xffffffffffffffff#64)) (.lit 0x0#64)), true),
    ((.br .bltu (.var 47) (.rop .add (.var 12) (.rop .mul (.lit 0xffffffffffffffff#64) (.var 32)))),
      true),
    ((.br .beq (.rop .add (.var 32) (.lit 0xffffffffffffffff#64)) (.lit 0x0#64)), true)],
    [[(.hyp 2), (.hyp 3), (.hyp 4), (.hyp 5), (.hyp 6), (.hyp 7), (.hyp 8), (.hyp 10), (.hyp 11), (.hyp
      12), (.hyp 13), (.hyp 14), (.hyp 15), (.hyp 16), (.hyp 17), (.hyp 18), (.comb 11 1 5 1), (.comb 12
      1 4 1), (.comb 3 1 14 1), (.tight 18), (.comb 2 1 15 1), (.tight 20), (.comb 16 1 14 1), (.comb 17
      1 15 1), (.comb 0 1 8 1), (.comb 1 1 7 1), (.comb 22 1 8 1), (.comb 23 1 7 1), (.comb 26 1 21
      18446744073709551616), (.comb 27 1 19 18446744073709551616), (.comb 25 1 28 1), (.comb 24 1 29 1),
      (.comb 6 1 29 1), (.comb 13 1 28 1), (.tight 33), (.comb 9 1 30 1), (.tight 35), (.comb 31 1 10 1),
      (.tight 37), (.comb 32 1 10 1), (.tight 39), (.comb 34 1 38 1), (.comb 40 1 36 1), (.comb 41 1 42
      1)]]),
  ([((.br .bltu (.rop .add (.var 12) (.lit 0xffffffffffffffff#64)) (.rop .add (.var 12) (.rop .mul (.lit
      0xffffffffffffffff#64) (.var 32)))), true),
    ((.br .beq (.var 32) (.lit 0x0#64)), false),
    ((.br .bltu (.var 12) (.var 32)), false)],
    [[(.hyp 0), (.hyp 1), (.hyp 2), (.hyp 3), (.hyp 4), (.hyp 6), (.hyp 7), (.hyp 9), (.hyp 10), (.hyp
      11), (.hyp 12), (.hyp 13), (.hyp 14), (.hyp 15), (.hyp 16), (.hyp 18), (.hyp 19), (.hyp 20), (.hyp
      21), (.hyp 22), (.hyp 23), (.hyp 24), (.hyp 25), (.comb 0 1 6 1), (.comb 1 1 5 1), (.comb 8 1 6 1),
      (.comb 9 1 5 1), (.comb 16 1 6 1), (.comb 17 1 5 1), (.comb 22 1 21 1), (.comb 19 1 21 1), (.comb
      18 1 20 1), (.comb 15 1 28 1), (.comb 29 1 27 1), (.comb 14 1 12 1), (.comb 13 1 11 1), (.comb 33 1
      26 1), (.comb 2 1 25 1), (.comb 3 1 26 1), (.comb 30 1 26 1), (.comb 31 1 25 1), (.comb 34 1 26 1),
      (.comb 35 1 25 1), (.comb 10 1 42 1), (.tight 43), (.comb 36 1 7 1), (.tight 45), (.comb 36 1 42
      1), (.comb 38 1 40 1), (.tight 48), (.comb 39 1 37 1), (.tight 50), (.comb 41 1 40 1), (.tight 52),
      (.comb 46 1 49 1), (.comb 47 1 49 18446744073709551616), (.comb 53 1 51 1), (.comb 44 1 56 1),
      (.comb 55 1 56 18446744073709551616), (.comb 23 1 32 1), (.tight 59), (.comb 4 1 32 1), (.tight
      61), (.comb 58 1 24 1), (.tight 63), (.comb 62 1 57 1), (.comb 54 1 60 1), (.comb 65 1 64 1),
      (.comb 66 1 67 1)]]),
  ([((.br .bltu (.rop .add (.var 12) (.lit 0xffffffffffffffff#64)) (.rop .add (.var 12) (.rop .mul (.lit
      0xffffffffffffffff#64) (.var 32)))), true),
    ((.br .beq (.rop .add (.var 32) (.lit 0xffffffffffffffff#64)) (.lit 0x0#64)), true)],
    [[(.hyp 2), (.hyp 3), (.hyp 4), (.hyp 6), (.hyp 7), (.hyp 9), (.hyp 10), (.hyp 11), (.hyp 12), (.hyp
      13), (.hyp 14), (.comb 6 1 4 1), (.comb 7 1 3 1), (.comb 1 1 9 1), (.tight 13), (.comb 0 1 10 1),
      (.tight 15), (.comb 11 1 9 1), (.comb 12 1 10 1), (.comb 17 1 16 18446744073709551616), (.comb 18 1
      14 18446744073709551616), (.comb 8 1 19 1), (.tight 21), (.comb 2 1 20 1), (.comb 23 1 5 1),
      (.tight 24), (.comb 25 1 22 1)]]),
  ([((.br .bltu (.var 12) (.rop .add (.var 32) (.lit 0xffffffffffffffff#64))), true),
    ((.br .beq (.var 32) (.lit 0x0#64)), false),
    ((.br .bltu (.var 12) (.var 32)), false)],
    [[(.hyp 2), (.hyp 3), (.hyp 9), (.hyp 10), (.hyp 11), (.hyp 12), (.hyp 13), (.hyp 14), (.hyp 15),
      (.hyp 16), (.hyp 21), (.hyp 23), (.hyp 24), (.hyp 25), (.comb 13 1 12 1), (.comb 10 1 11 1), (.comb
      9 1 7 1), (.comb 8 1 6 1), (.comb 0 1 4 1), (.comb 1 1 3 1), (.comb 14 1 3 1), (.comb 15 1 4 1),
      (.comb 16 1 3 1), (.comb 17 1 4 1), (.comb 20 1 5 1), (.tight 24), (.comb 18 1 22 1), (.tight 26),
      (.comb 21 1 22 1), (.tight 28), (.comb 23 1 2 1), (.tight 30), (.comb 23 1 19 1), (.tight 32),
      (.comb 29 1 25 1), (.comb 31 1 27 1), (.comb 34 1 33 1), (.comb 35 1 36 1)]])
]

private theorem rvMemcpyTableOk : Rel.TableOk rvMemcpyTable := by
  refine ⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨?_, trivial⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals decide +kernel

def rvMemcpyDec := Rel.decArithWith (Rel.refutesV rvMemcpyTable)

theorem rvMemcpyDecSound : Rel.DecSound rvMemcpyDec :=
  Rel.decArithWith_sound (Rel.refutesV_sound rvMemcpyTableOk)

private def armMemcpyTable : Rel.RefTable := [
  ([((.br .beq (.var 2) (.lit 0x0#64)), true),
    ((.br .beq (.var 32) (.lit 0x0#64)), false),
    ((.br .bltu (.var 2) (.var 32)), false)],
    [[(.hyp 2), (.hyp 3), (.hyp 4), (.hyp 5), (.hyp 6), (.hyp 7), (.hyp 8), (.hyp 9), (.hyp 11), (.hyp
      12), (.hyp 13), (.hyp 14), (.hyp 16), (.hyp 17), (.hyp 18), (.comb 9 1 3 1), (.comb 10 1 2 1),
      (.comb 14 1 13 1), (.comb 11 1 12 1), (.comb 8 1 16 1), (.tight 19), (.comb 17 1 15 1), (.comb 7 1
      5 1), (.comb 6 1 4 1), (.comb 21 1 20 18446744073709551616), (.comb 23 1 24 1), (.tight 25), (.comb
      22 1 18 1), (.tight 27), (.comb 1 1 18 1), (.tight 29), (.comb 0 1 24 1), (.tight 31), (.comb 28 1
      32 1), (.comb 26 1 30 1), (.comb 33 1 34 1)]]),
  ([((.br .beq (.var 2) (.lit 0x0#64)), true),
    ((.br .beq (.rop .add (.var 32) (.lit 0xffffffffffffffff#64)) (.lit 0x0#64)), true),
    ((.br .bltu (.var 2) (.var 32)), false)],
    [[(.hyp 2), (.hyp 3), (.hyp 4), (.hyp 5), (.hyp 6), (.hyp 7), (.hyp 9), (.hyp 10), (.hyp 11), (.hyp
      12), (.hyp 14), (.hyp 15), (.hyp 16), (.comb 7 1 3 1), (.comb 8 1 2 1), (.comb 12 1 11 1), (.comb 9
      1 10 1), (.comb 6 1 14 1), (.tight 17), (.comb 15 1 13 1), (.comb 16 1 5 1), (.tight 20), (.comb 1
      1 4 1), (.tight 22), (.comb 0 1 5 1), (.tight 24), (.comb 19 1 4 1), (.tight 26), (.comb 27 1 18
      1), (.comb 21 1 23 1), (.comb 28 1 25 1), (.comb 30 1 29 1)]]),
  ([((.br .beq (.rop .add (.rop .add (.var 2) (.rop .mul (.lit 0xffffffffffffffff#64) (.var 47))) (.lit
      0xffffffffffffffff#64)) (.lit 0x0#64)), true),
    ((.br .bltu (.var 47) (.rop .add (.var 2) (.rop .mul (.lit 0xffffffffffffffff#64) (.var 32)))), true),
    ((.br .beq (.var 32) (.lit 0x0#64)), false),
    ((.br .bltu (.var 2) (.var 32)), false)],
    [[(.hyp 0), (.hyp 1), (.hyp 2), (.hyp 3), (.hyp 4), (.hyp 5), (.hyp 6), (.hyp 7), (.hyp 8), (.hyp
      10), (.hyp 11), (.hyp 13), (.hyp 14), (.hyp 15), (.hyp 16), (.hyp 17), (.hyp 18), (.hyp 19), (.hyp
      20), (.hyp 22), (.hyp 23), (.hyp 24), (.hyp 25), (.hyp 26), (.hyp 27), (.hyp 28), (.hyp 29), (.comb
      0 1 7 1), (.comb 1 1 6 1), (.comb 12 1 7 1), (.comb 13 1 6 1), (.comb 20 1 7 1), (.comb 21 1 6 1),
      (.comb 26 1 25 1), (.comb 23 1 25 1), (.comb 22 1 24 1), (.comb 19 1 32 1), (.comb 33 1 31 1),
      (.comb 18 1 16 1), (.comb 17 1 15 1), (.comb 37 1 30 1), (.comb 4 1 29 1), (.comb 5 1 30 1), (.comb
      34 1 30 1), (.comb 35 1 29 1), (.comb 38 1 30 1), (.comb 39 1 29 1), (.comb 14 1 10 1), (.comb 8 1
      9 1), (.comb 45 1 44 1), (.tight 49), (.comb 45 1 41 1), (.tight 51), (.comb 43 1 46 1), (.tight
      53), (.comb 42 1 46 1), (.tight 55), (.comb 40 1 46 1), (.comb 40 1 11 1), (.tight 58), (.comb 47 1
      46 1), (.tight 60), (.comb 52 1 54 1), (.comb 56 1 50 1), (.comb 57 1 50 18446744073709551616),
      (.comb 61 1 50 1), (.comb 59 1 63 1), (.comb 65 1 62 1), (.comb 64 1 28 1), (.tight 68), (.comb 48
      1 3 1), (.tight 70), (.comb 2 1 36 1), (.tight 72), (.comb 27 1 36 1), (.tight 74), (.comb 73 1 67
      1), (.comb 66 1 75 1), (.comb 76 1 69 1), (.comb 78 1 71 1), (.comb 77 1 79 1)]]),
  ([((.br .bltu (.var 2) (.var 2)), true)],
    [[(.hyp 10)]]),
  ([((.br .beq (.rop .add (.rop .add (.var 2) (.rop .mul (.lit 0xffffffffffffffff#64) (.var 47))) (.lit
      0xffffffffffffffff#64)) (.lit 0x0#64)), true),
    ((.br .bltu (.var 47) (.rop .add (.var 2) (.rop .mul (.lit 0xffffffffffffffff#64) (.var 32)))), true),
    ((.br .beq (.rop .add (.var 32) (.lit 0xffffffffffffffff#64)) (.lit 0x0#64)), true)],
    [[(.hyp 2), (.hyp 3), (.hyp 4), (.hyp 5), (.hyp 6), (.hyp 7), (.hyp 8), (.hyp 10), (.hyp 11), (.hyp
      12), (.hyp 13), (.hyp 14), (.hyp 15), (.hyp 16), (.hyp 17), (.hyp 18), (.comb 11 1 5 1), (.comb 12
      1 4 1), (.comb 3 1 14 1), (.tight 18), (.comb 2 1 15 1), (.tight 20), (.comb 16 1 14 1), (.comb 17
      1 15 1), (.comb 0 1 8 1), (.comb 1 1 7 1), (.comb 22 1 8 1), (.comb 23 1 7 1), (.comb 26 1 21
      18446744073709551616), (.comb 27 1 19 18446744073709551616), (.comb 25 1 28 1), (.comb 24 1 29 1),
      (.comb 6 1 29 1), (.comb 13 1 28 1), (.tight 33), (.comb 9 1 30 1), (.tight 35), (.comb 31 1 10 1),
      (.tight 37), (.comb 32 1 10 1), (.tight 39), (.comb 34 1 38 1), (.comb 40 1 36 1), (.comb 41 1 42
      1)]]),
  ([((.br .bltu (.rop .add (.var 2) (.lit 0xffffffffffffffff#64)) (.rop .add (.var 2) (.rop .mul (.lit
      0xffffffffffffffff#64) (.var 32)))), true),
    ((.br .beq (.var 32) (.lit 0x0#64)), false),
    ((.br .bltu (.var 2) (.var 32)), false)],
    [[(.hyp 0), (.hyp 1), (.hyp 2), (.hyp 3), (.hyp 4), (.hyp 6), (.hyp 7), (.hyp 9), (.hyp 10), (.hyp
      11), (.hyp 12), (.hyp 13), (.hyp 14), (.hyp 15), (.hyp 16), (.hyp 18), (.hyp 19), (.hyp 20), (.hyp
      21), (.hyp 22), (.hyp 23), (.hyp 24), (.hyp 25), (.comb 0 1 6 1), (.comb 1 1 5 1), (.comb 8 1 6 1),
      (.comb 9 1 5 1), (.comb 16 1 6 1), (.comb 17 1 5 1), (.comb 22 1 21 1), (.comb 19 1 21 1), (.comb
      18 1 20 1), (.comb 15 1 28 1), (.comb 29 1 27 1), (.comb 14 1 12 1), (.comb 13 1 11 1), (.comb 33 1
      26 1), (.comb 2 1 25 1), (.comb 3 1 26 1), (.comb 30 1 26 1), (.comb 31 1 25 1), (.comb 34 1 26 1),
      (.comb 35 1 25 1), (.comb 10 1 42 1), (.tight 43), (.comb 36 1 7 1), (.tight 45), (.comb 36 1 42
      1), (.comb 38 1 40 1), (.tight 48), (.comb 39 1 37 1), (.tight 50), (.comb 41 1 40 1), (.tight 52),
      (.comb 46 1 49 1), (.comb 47 1 49 18446744073709551616), (.comb 53 1 51 1), (.comb 44 1 56 1),
      (.comb 55 1 56 18446744073709551616), (.comb 23 1 32 1), (.tight 59), (.comb 4 1 32 1), (.tight
      61), (.comb 58 1 24 1), (.tight 63), (.comb 62 1 57 1), (.comb 54 1 60 1), (.comb 65 1 64 1),
      (.comb 66 1 67 1)]]),
  ([((.br .bltu (.rop .add (.var 2) (.lit 0xffffffffffffffff#64)) (.rop .add (.var 2) (.rop .mul (.lit
      0xffffffffffffffff#64) (.var 32)))), true),
    ((.br .beq (.rop .add (.var 32) (.lit 0xffffffffffffffff#64)) (.lit 0x0#64)), true)],
    [[(.hyp 2), (.hyp 3), (.hyp 4), (.hyp 6), (.hyp 7), (.hyp 9), (.hyp 10), (.hyp 11), (.hyp 12), (.hyp
      13), (.hyp 14), (.comb 6 1 4 1), (.comb 7 1 3 1), (.comb 1 1 9 1), (.tight 13), (.comb 0 1 10 1),
      (.tight 15), (.comb 11 1 9 1), (.comb 12 1 10 1), (.comb 17 1 16 18446744073709551616), (.comb 18 1
      14 18446744073709551616), (.comb 8 1 19 1), (.tight 21), (.comb 2 1 20 1), (.comb 23 1 5 1),
      (.tight 24), (.comb 25 1 22 1)]]),
  ([((.br .bltu (.var 2) (.rop .add (.var 32) (.lit 0xffffffffffffffff#64))), true),
    ((.br .beq (.var 32) (.lit 0x0#64)), false),
    ((.br .bltu (.var 2) (.var 32)), false)],
    [[(.hyp 2), (.hyp 3), (.hyp 9), (.hyp 10), (.hyp 11), (.hyp 12), (.hyp 13), (.hyp 14), (.hyp 15),
      (.hyp 16), (.hyp 21), (.hyp 23), (.hyp 24), (.hyp 25), (.comb 13 1 12 1), (.comb 10 1 11 1), (.comb
      9 1 7 1), (.comb 8 1 6 1), (.comb 0 1 4 1), (.comb 1 1 3 1), (.comb 14 1 3 1), (.comb 15 1 4 1),
      (.comb 16 1 3 1), (.comb 17 1 4 1), (.comb 20 1 5 1), (.tight 24), (.comb 18 1 22 1), (.tight 26),
      (.comb 21 1 22 1), (.tight 28), (.comb 23 1 2 1), (.tight 30), (.comb 23 1 19 1), (.tight 32),
      (.comb 29 1 25 1), (.comb 31 1 27 1), (.comb 34 1 33 1), (.comb 35 1 36 1)]])
]

private theorem armMemcpyTableOk : Rel.TableOk armMemcpyTable := by
  refine ⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨?_, trivial⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals decide +kernel

def armMemcpyDec := Rel.decArithWith (Rel.refutesV armMemcpyTable)

theorem armMemcpyDecSound : Rel.DecSound armMemcpyDec :=
  Rel.decArithWith_sound (Rel.refutesV_sound armMemcpyTableOk)

end NoCompiler.Deployment.Fixtures.Memory
