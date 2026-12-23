import Bound27.ProfilesD
import Bound27.ProfilesE

/-!
# Local coset profiles of the standard blocks

Every coset of a standard block in its dual has one of the profiles listed by
the reference `../bound27/split_bounds.py`.

* `ProfilesDefs`: the computable lists `pairedProfiles`, `exceptionalProfiles5`,
  `exceptionalProfiles7`, `lineProfiles` (`paired`, `exceptional`, `line`).
* `ProfilesCheck`: they equal the Python output for `D_{2k}` (`k = 2, …, 14`),
  `E₅`, `E₇` and the line of length six, both marks.
* `ProfilesD`: `d_profiles`, for every `k ≥ 2`.
* `ProfilesE`: `e5_profiles`, `e7_profiles`, `line_profiles`.
-/
