import Bound27.Check
import Bound27.Load
import Bound27.Data.ITab28

/-! System 120 of the 27-input bound, checked by the kernel. -/

namespace Bound27.D27.S120
open Bound27.Check
set_option maxRecDepth 1000000
load_system sys certs "data/b27/S120.json"
theorem chk : checkSys itab28 sys certs = true := by decide +kernel
end Bound27.D27.S120
