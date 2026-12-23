import Bound27.Check
import Bound27.Load
import Bound27.Data.ITab26

/-! System 134 of the 25-input bound, checked by the kernel. -/

namespace Bound27.D25.S134
open Bound27.Check
set_option maxRecDepth 1000000
load_system sys certs "data/b25/S134.json"
theorem chk : checkSys itab26 sys certs = true := by decide +kernel
end Bound27.D25.S134
