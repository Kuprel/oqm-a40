import Bound27.Check
import Bound27.Load
import Bound27.Data.ITab28

/-! System 297 of the 27-input bound, checked by the kernel. -/

namespace Bound27.D27.S297
open Bound27.Check
set_option maxRecDepth 1000000
load_system sys certs "data/b27/S297.json"
theorem chk : checkSys itab28 sys certs = true := by decide +kernel
end Bound27.D27.S297
