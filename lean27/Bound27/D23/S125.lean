import Bound27.Check
import Bound27.Load
import Bound27.Data.ITab24

/-! System 125 of the 23-input bound, checked by the kernel. -/

namespace Bound27.D23.S125
open Bound27.Check
set_option maxRecDepth 1000000
load_system sys certs "data/b23/S125.json"
theorem chk : checkSys itab24 sys certs = true := by decide +kernel
end Bound27.D23.S125
