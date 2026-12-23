import Bound27.Check
import Bound27.Load
import Bound27.Data.ITab18

/-! System 33 of the 23-input bound, checked by the kernel. -/

namespace Bound27.D23.S33
open Bound27.Check
set_option maxRecDepth 1000000
load_system sys certs "data/b23/S33.json"
theorem chk : checkSys itab18 sys certs = true := by decide +kernel
end Bound27.D23.S33
