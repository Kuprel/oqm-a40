import Bound27.Check
import Bound27.Load
import Bound27.Data.ITab12

/-! System 10 of the 23-input bound, checked by the kernel. -/

namespace Bound27.D23.S10
open Bound27.Check
set_option maxRecDepth 1000000
load_system sys certs "data/b23/S10.json"
theorem chk : checkSys itab12 sys certs = true := by decide +kernel
end Bound27.D23.S10
