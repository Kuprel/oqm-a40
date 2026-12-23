import Bound27.DesignCheck

/-! Design `c8_5` of the 27-input bound (root mark of systems [171]). -/

namespace Bound27.DDes.S27_c8_5
open Bound27.Check Bound27.Design
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def dd : Data := ⟨[1, 8, 0], [[1, 0, 1, 0, 1, 0, 1, 2, 3], [0, 1, 1, 0, 0, 0, 0, 1, 1], [0, 0, 0, 1, 1, 0, 0, 1, 1], [0, 0, 0, 0, 0, 1, 1, 1, 1]], [[0, 0, 3, 0, 3, 0, 3, 2, 1]], [0, 1, 3, 5, 8]⟩
def pp : Part := ⟨[1, 8, 0], [[0, 0, 0], [0, 4, 0], [0, 5, 0], [0, 6, 0], [0, 7, 0], [0, 8, 0], [1, 2, 0], [1, 4, 0], [1, 5, 0], [1, 6, 0], [1, 7, 0], [1, 8, 0]], [[1, 0], [18, 0], [0, 32], [24, 0], [0, 32], [21, 0], [0, 4], [0, 28], [96, 0], [0, 124], [96, 0], [0, 36]]⟩
/-- Representatives per chunk and number of chunks. -/
def chunkSize : ℕ := 128
def chunks : ℕ := 1
theorem shape : shapeOK dd pp = true := by decide +kernel
end Bound27.DDes.S27_c8_5
