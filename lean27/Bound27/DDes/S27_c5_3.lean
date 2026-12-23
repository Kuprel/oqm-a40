import Bound27.DesignCheck

/-! Design `c5_3` of the 27-input bound (root mark of systems [158, 179, 192, 205, 224, 245]). -/

namespace Bound27.DDes.S27_c5_3
open Bound27.Check Bound27.Design
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def dd : Data := ⟨[1, 5, 2], [[1, 0, 0, 1, 1, 1, 1, 1], [0, 1, 0, 3, 2, 1, 0, 0], [0, 0, 1, 2, 3, 1, 0, 0]], [[0, 0, 0, 1, 1, 1, 1, 0], [0, 0, 0, 1, 1, 1, 0, 1]], [0, 1, 2, 6, 7]⟩
def pp : Part := ⟨[1, 5, 2], [[0, 0, 0], [0, 0, 2], [0, 3, 1], [0, 3, 2], [0, 4, 0], [0, 4, 2], [0, 5, 1], [0, 5, 2], [1, 0, 1], [1, 0, 2], [1, 3, 0], [1, 3, 1], [1, 3, 2], [1, 4, 1], [1, 4, 2], [1, 5, 0], [1, 5, 1], [1, 5, 2]], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 10, 0], [0, 0, 0, 10], [15, 0, 0, 0], [0, 15, 0, 0], [0, 0, 6, 0], [0, 0, 0, 6], [0, 0, 1, 0], [0, 0, 0, 1], [0, 10, 0, 0], [0, 0, 0, 20], [30, 20, 20, 0], [0, 0, 15, 0], [0, 0, 0, 15], [0, 6, 0, 0], [0, 0, 0, 12], [18, 12, 12, 0]]⟩
/-- Representatives per chunk and number of chunks. -/
def chunkSize : ℕ := 512
def chunks : ℕ := 1
theorem shape : shapeOK dd pp = true := by decide +kernel
end Bound27.DDes.S27_c5_3
