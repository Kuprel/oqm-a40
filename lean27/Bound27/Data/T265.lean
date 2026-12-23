import Bound27.Data.S265
import Bound27.Data.ITab28
open Bound27.Check
set_option maxRecDepth 100000 in
theorem ok265 : checkSys itab28 sys265 certs265 = true := by decide +kernel
