import Bound27.DesignCheck

/-! Design `c6_4` of the 27-input bound (root mark of systems [152, 218, 239, 285, 297, 309, 323, 335]). -/

namespace Bound27.DDes.S27_c6_4
open Bound27.Check Bound27.Design
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def dd : Data := ⟨[1, 6, 1], [[1, 0, 1, 0, 1, 2, 3, 1], [0, 1, 1, 0, 0, 1, 1, 0], [0, 0, 0, 1, 1, 1, 1, 0]], [[0, 0, 2, 0, 2, 3, 1, 0], [0, 0, 2, 0, 2, 2, 0, 1]], [0, 1, 3, 6, 7]⟩
def pp : Part := ⟨[1, 6, 1], [[0, 0, 0], [0, 2, 1], [0, 3, 1], [0, 4, 0], [0, 4, 1], [0, 5, 1], [0, 6, 0], [0, 6, 1], [1, 0, 1], [1, 2, 0], [1, 2, 1], [1, 3, 0], [1, 3, 1], [1, 4, 0], [1, 4, 1], [1, 5, 0], [1, 5, 1], [1, 6, 0], [1, 6, 1]], [[1, 0, 0, 0, 0], [0, 0, 3, 0, 0], [0, 0, 0, 0, 4], [9, 12, 0, 0, 0], [0, 0, 6, 12, 0], [0, 0, 0, 0, 12], [6, 4, 0, 0, 0], [0, 0, 7, 4, 0], [0, 1, 0, 0, 0], [0, 0, 0, 3, 0], [0, 0, 0, 0, 3], [0, 0, 0, 0, 4], [0, 0, 8, 8, 0], [0, 0, 12, 6, 0], [36, 33, 0, 0, 18], [0, 0, 0, 0, 12], [0, 0, 24, 24, 0], [0, 0, 4, 7, 0], [12, 14, 0, 0, 11]]⟩
/-- Representatives per chunk and number of chunks. -/
def chunkSize : ℕ := 512
def chunks : ℕ := 1
theorem shape : shapeOK dd pp = true := by decide +kernel
end Bound27.DDes.S27_c6_4
