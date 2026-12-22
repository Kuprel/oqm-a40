import A40.Columns

/-!
# Weak values of Pauli words

It suffices to bound a Pauli matrix element with arbitrary stabilizer
postselection. An unnormalized inequality avoids any division by a
probability.
-/
open A40.ManyBitPauli Matrix UnsolvedTargets
open scoped Fin.CommRing
namespace A40
noncomputable section
variable {n : ℕ}

def weak (U : Register n) (s : Labels n) (y : Bits n) : ℂ :=
  (U * pauliString s * input n * Uᴴ) y y

theorem norm_phase (a : Fin 4) : ‖unitPhase a‖ = 1 := by
  fin_cases a <;> simp [unitPhase]

theorem norm_amp (s : Labels n) : ‖Binary.amp s‖ = 1 := by
  simp [Binary.amp,norm_prod,norm_phase]

theorem norm_chi (b : Fin 2) : ‖Binary.chi b‖ = 1 := by
  unfold Binary.chi; split <;> simp

theorem norm_row (s : Labels n) (y : Bits n) (M : Register n) :
    ‖(pauliString s * M) y y‖ = ‖M (Binary.xWord s + y) y‖ := by
  rw [Matrix.mul_apply,Finset.sum_eq_single (Binary.xWord s + y)]
  · rw [Binary.entry,Binary.move,if_pos rfl,norm_mul,norm_mul,norm_amp,norm_chi,one_mul,one_mul]
  · intro x _ h
    have hn : y ≠ Binary.xWord s + x := by
      intro he
      rw [he,Binary.move] at h
      exact h rfl
    rw [Binary.entry,if_neg hn,zero_mul]
  · simp

theorem weak_entry {U : Register n} {F : Action n} (hu : Magic.clifford U) (hf : F.agrees U)
    (s : Labels n) (y : Bits n) :
    ‖weak U s y‖ = ‖basisMatrix U (Binary.xWord (F.image s) + y) y‖ := by
  have he : U * pauliString s * input n * Uᴴ = (U * pauliString s * Uᴴ)*basisMatrix U := by
    simp only [basisMatrix,Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U,hu.1,one_mul]
  rw [weak,he,hf s]
  split <;> simp [norm_row]

theorem pauli_bound_iff : ¬magicStateThreshold ↔
    ∀ (n : ℕ) (U : Register n), Magic.clifford U → ∀ (s : Labels n) (y : Bits n),
      ‖weak U s y‖ ≤ (basisMatrix U y y).re := by
  rw [column_bound_iff]
  constructor
  · intro h n U hu s y
    obtain ⟨F,hf⟩ := has_action hu
    rw [weak_entry hu hf]
    exact h n U hu _ y
  · intro h n U hu x y
    obtain ⟨F,hf⟩ := has_action hu
    obtain ⟨D,_,inv⟩ := Action.exists_inverse (Action.law_of_agrees hf hu)
    have hi := h n U hu (D.image (Binary.word (y+x) 0)) y
    rw [weak_entry hu hf,inv.right,Binary.enc_left,add_comm (y+x) y,Binary.move] at hi
    exact hi

#print axioms pauli_bound_iff
end
end A40
