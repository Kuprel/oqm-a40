import A40.Affine

/-!
# A bound in every Clifford basis

The existence problem is equivalent to a failure of the following bound
in some column. The absolute value of each entry is at most the real
diagonal entry in that column.
-/
open A40.ManyBitPauli Matrix UnsolvedTargets
open scoped Fin.CommRing
namespace A40
noncomputable section
variable {m n : ℕ}

def basisMatrix (U : Register n) := U * input n * Uᴴ
namespace Binary

theorem shiftNonzero {x y : Bits n} (h : x ≠ y) : x + y ≠ 0 := by
  intro he
  exact h (by simpa [he] using move x y)

theorem chooseMask {v : Bits (m+1)} (hv : v ≠ 0) :
    ∃ c : Bits (m+1), c ⬝ᵥ keep 1 = 1 ∧ c ⬝ᵥ v = 1 := by
  have he : keep (m:=m) 1 = Pi.single 0 1 := by funext i; simp [keep,Pi.single_apply]
  by_cases h : v 0 = 1
  · refine ⟨Pi.single 0 1,?_,?_⟩ <;> simp [he,single_dotProduct,h]
  have h0 : v 0 = 0 := (show ∀ a : Fin 2, a ≠ 1 → a = 0 by decide) _ h
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  have hi' : v i = 1 := (show ∀ a : Fin 2, a ≠ 0 → a = 1 by decide) _ hi
  have hin : i ≠ 0 := fun he => by simp [he,h0] at hi'
  refine ⟨Pi.single 0 1 + Pi.single i 1,?_,?_⟩ <;>
    simp [add_dotProduct,single_dotProduct,h0,hi',keep,hin]

theorem two_words {x y : Bits (m+1)} (h : x ≠ y) :
    ∃ c d : Bits (m+1), ∃ hd : c ⬝ᵥ d = 0,
      perm x c d hd (keep 0) = x ∧ perm x c d hd (keep 1) = y := by
  obtain ⟨c,hc,hv⟩ := chooseMask (shiftNonzero h)
  let d := keep (m:=m) 1 + (x + y)
  have hd : c ⬝ᵥ d = 0 := by
    rw [show d = keep 1 + (x+y) from rfl,dotProduct_add,hc,hv]
    rfl
  have h0 : keep (m:=m) 0 = 0 := by funext i; simp [keep]
  refine ⟨c,d,hd,?_,?_⟩
  · simp [perm_eq,shear,h0]
  · rw [perm_eq,shear,hc,one_smul,show d = keep 1 + (x+y) from rfl,move]
    rw [add_comm (x+y) x,move]

theorem two_entries {U : Register (m+1)} (hu : Magic.clifford U)
    {x y : Bits (m+1)} (h : x ≠ y) :
    ∃ V : Register (m+1), Magic.clifford V ∧
      Magic.accepted V 0 1 = basisMatrix U x y ∧
      Magic.accepted V 1 1 = basisMatrix U y y := by
  obtain ⟨c,d,hd,hx,hy⟩ := two_words h
  let e := perm x c d hd
  have he : basisMatrix (U.submatrix e id) = (basisMatrix U).submatrix e e := by
    unfold basisMatrix
    rw [Matrix.submatrix_mul (U*_) Uᴴ e id e Function.bijective_id,
      Matrix.submatrix_mul U _ e id id Function.bijective_id,Matrix.submatrix_id_id,
      Matrix.conjTranspose_submatrix]
  refine ⟨U.submatrix e id,change_basis hu _ _ _ hd,?_,?_⟩
  · change basisMatrix (U.submatrix e id) (keep 0) (keep 1) = _
    rw [he,Matrix.submatrix_apply,hx,hy]
  · change basisMatrix (U.submatrix e id) (keep 1) (keep 1) = _
    rw [he,Matrix.submatrix_apply,hy]

end Binary

theorem diag_entry {U : Register n} (y : Bits n) :
    ‖basisMatrix U y y‖ = (basisMatrix U y y).re := by
  obtain ⟨R,_,hR,_⟩ := factor_input n
  have he : basisMatrix U = (U * R) * (U * R)ᴴ := by
    simp [basisMatrix,← hR,Matrix.mul_assoc]
  rw [he,Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply,Complex.star_def,Complex.mul_conj,← Complex.ofReal_sum,
    Complex.norm_real,Real.norm_eq_abs,Complex.ofReal_re]
  exact abs_of_nonneg (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)

theorem column_bound_iff : ¬magicStateThreshold ↔
    ∀ (n : ℕ) (U : Register n), Magic.clifford U → ∀ x y : Bits n,
      ‖basisMatrix U x y‖ ≤ (basisMatrix U y y).re := by
  rw [no_gain_iff]
  constructor
  · intro h n U hu x y
    by_cases he : x = y
    · rw [he,diag_entry]
    cases n with
    | zero => exact False.elim (he (Subsingleton.elim _ _))
    | succ n =>
      obtain ⟨V,hv,hxy,hyy⟩ := Binary.two_entries hu he
      rw [← hxy,← hyy]
      exact h n V hv
  · intro h m U hu
    exact h (m+1) U hu (keep 0) (keep 1)

#print axioms column_bound_iff
end
end A40
