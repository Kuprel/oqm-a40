import Bound27.CheckSem
import Bound27.Data.ITab16

namespace Bound27.Check
set_option maxRecDepth 100000
theorem itabOK16 : itabOK 16 itab16 = true := by decide +kernel
end Bound27.Check
