import RelTests.Armv7emWrap.Shl

/-! An effective address `0xFFFFFFFC + 4` is truncated to `0`. -/
namespace RelTests.Armv7emWrap
open NoCompiler NoCompiler.Armv7em

/-- `mvn r1, #3; str r2, [r1, #4]; bx lr`: stores r2 at `0xFFFFFFFC + 4`. -/
def storeWrap : List Halfword := [0xf06f#16, 0x0103#16, 0x604a#16, 0x4770#16]
/-- `movs r3, #0; str r2, [r3]; bx lr`: stores r2 at 0. -/
def storeZero : List Halfword := [0x2300#16, 0x601a#16, 0x4770#16]
/-- `mvn r1, #3; str r2, [r1]; bx lr`: stores r2 at `0xFFFFFFFC`. -/
def storeTop : List Halfword := [0xf06f#16, 0x0103#16, 0x600a#16, 0x4770#16]
/-- `mvn r1, #3; ldr r0, [r1, #4]; bx lr`: loads from `0xFFFFFFFC + 4`. -/
def loadWrap : List Halfword := [0xf06f#16, 0x0103#16, 0x6848#16, 0x4770#16]
/-- `movs r3, #0; ldr r0, [r3]; bx lr`. -/
def loadZero : List Halfword := [0x2300#16, 0x6818#16, 0x4770#16]
/-- `movs r3, #4; ldr r0, [r3]; bx lr`. -/
def loadFour : List Halfword := [0x2304#16, 0x6818#16, 0x4770#16]

/-- Accepted: the store lands at address 0 (all memory is compared). -/
theorem storeWrap_zero : relCheck storeWrap storeZero = true := by decide +kernel

theorem storeWrap_zero_equiv : Equiv storeWrap storeZero := equiv_of_check storeWrap_zero

/-- Rejected: an unbounded reading would put the store at `2^32`, outside the 32-bit memory,
    and accept a function that stores nothing. -/
theorem storeWrap_none : relCheck storeWrap retOnly = false := by decide +kernel

/-- Rejected: the base `0xFFFFFFFC` is not the effective address. -/
theorem storeWrap_top : relCheck storeWrap storeTop = false := by decide +kernel

/-- Accepted: the load reads address 0. -/
theorem loadWrap_zero : relCheck loadWrap loadZero = true := by decide +kernel

/-- Rejected: address 4 is a different word. -/
theorem loadWrap_four : relCheck loadWrap loadFour = false := by decide +kernel

end RelTests.Armv7emWrap
