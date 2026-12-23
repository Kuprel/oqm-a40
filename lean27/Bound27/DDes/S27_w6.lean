import Bound27.DesignCheck

/-! Design `w6` of the 27-input bound (root part of system 244). -/

namespace Bound27.DDes.S27_w6
open Bound27.Check Bound27.Design
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def dd : Data := ⟨[1, 5], [[1, 1, 1, 1, 1, 1]], [[0, 1, 1, 0, 0, 0], [0, 1, 0, 1, 0, 0], [0, 1, 0, 0, 1, 0], [0, 1, 0, 0, 0, 1]], [0, 2, 3, 4, 5]⟩
def pp : Part := ⟨[1, 5], [[0, 0], [0, 2], [0, 3], [0, 4], [0, 5], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5]], [[1, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 1], [0, 1, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 1, 2, 0, 0], [0, 0, 0, 0, 2, 3], [3, 2, 2, 1, 0, 0]]⟩
/-- Representatives per chunk and number of chunks. -/
def chunkSize : ℕ := 8192
def chunks : ℕ := 1
theorem shape : shapeOK dd pp = true := by decide +kernel
end Bound27.DDes.S27_w6
