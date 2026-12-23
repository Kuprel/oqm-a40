import Bound27.CheckSem
import Bound27.Data.ITab20

namespace Bound27.Check
set_option maxRecDepth 100000
theorem itabOK20 : itabOK 20 itab20 = true := by decide +kernel
end Bound27.Check
