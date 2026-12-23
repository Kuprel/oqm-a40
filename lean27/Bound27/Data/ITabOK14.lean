import Bound27.CheckSem
import Bound27.Data.ITab14

namespace Bound27.Check
set_option maxRecDepth 100000
theorem itabOK14 : itabOK 14 itab14 = true := by decide +kernel
end Bound27.Check
