import Bound27.Decomp
import Bound27.CheckSound

/-!
# A checked system bounds every code it marks

If the checker accepts a system and its certificates, and a code is marked by
the system's parts so that every coset falls in a kept column and the cap
holds, then `L_{s,k} ≥ 0` for that code and every certificate.
-/

namespace Bound27
open Theory.HermitianCode Check

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : Code ι} {s : Sys} {root : ι}

theorem sysOK_of_checkSys {it : ITab} {cs : List Cert} (h : checkSys it s cs = true) :
    sysOK s = true := by
  unfold checkSys at h
  simp only [Bool.and_eq_true] at h
  exact h.1

theorem lcode_nonneg [Fintype D] {it : ITab} {cs : List Cert} (h : checkSys it s cs = true)
    (hit : itabOK s.N it = true) (M : Marking D s root) (hD : SelfDual D)
    (hN : s.N = Fintype.card ι) (hcol : ∀ v ∈ D, M.colOf v ∈ s.cols)
    (hC : 0 ≤ (s.cols.map fun c => M.weight c * caprow s c).sum) :
    ∀ c ∈ cs, 0 ≤ Lcode D root s.N c.sign c.k := by
  have hs := sysOK_of_checkSys h
  obtain ⟨g, scale, hpos, hR⟩ := M.realizes hD hN hs hcol
  intro c hc
  have key := checkSys_sound h hit M.weight hR.nonneg (hR.mrows hs) (hR.trows hs) hC c hc
  rw [hR.lsum hs] at key
  have hp : (0 : ℤ) < scale := by exact_mod_cast hpos
  exact nonneg_of_mul_nonneg_right (by simpa [mul_comm] using key) hp

end Bound27
