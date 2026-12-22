import A40.Mirror

/-!
# A one-entry inequality equivalent to the unrestricted target

After a Clifford change of basis the question is whether an off-diagonal
entry can exceed the diagonal entry in its column in magnitude. Here the
two basis words differ only on the retained qubit.
-/
open A40.ManyBitPauli Matrix UnsolvedTargets
namespace A40
noncomputable section
variable {m : ℕ}

def entryGain (U : Register (m+1)) : Prop :=
  (Magic.accepted U 1 1).re ^ 2 < Complex.normSq (Magic.accepted U 0 1)

theorem read_entry {D F : Action (m+1)} {U : Register (m+1)}
    (hd : D.law) (inv : Inverse D F) (hf : F.agrees U) (hu : U * Uᴴ = 1) :
    (coset D 0 - coset D 3)^2 < coset D 1^2 + coset D 2^2 ↔ entryGain U := by
  obtain ⟨h0,h1,h2,h3⟩ := pauli_coords (Magic.accepted U) (accepted_star hu)
  rw [← measured hd inv hf 0,← measured hd inv hf 3,
    ← measured hd inv hf 1,← measured hd inv hf 2,h0,h1,h2,h3]
  let c := 2^m * Real.sqrt 7^(m+1)
  have hp : 0 < (2*c)^2 := by unfold c; positivity
  unfold entryGain
  conv_rhs => rw [← mul_lt_mul_iff_right₀ hp,Complex.normSq_apply]
  unfold c
  ring_nf

theorem entry_criterion : magicStateThreshold ↔
    ∃ m, ∃ U : Register (m+1), Magic.clifford U ∧ entryGain U := by
  rw [TwoAxis.transverse]
  constructor
  · rintro ⟨m,D,hd,hg⟩
    obtain ⟨F,hF,inv⟩ := Action.exists_inverse hd
    obtain ⟨U,hu,hU⟩ := Action.realize hF
    exact ⟨m,U,hu,(read_entry hd inv hU hu.2.1).mp hg⟩
  · rintro ⟨m,U,hu,hg⟩
    obtain ⟨F,hU⟩ := has_action hu
    obtain ⟨D,hd,inv⟩ := Action.exists_inverse (Action.law_of_agrees hU hu)
    exact ⟨m,D,hd,(read_entry hd inv.symm hU hu.2.1).mpr hg⟩

theorem no_gain_iff : ¬magicStateThreshold ↔
    ∀ (m : ℕ) (U : Register (m+1)), Magic.clifford U →
      ‖Magic.accepted U 0 1‖ ≤ (Magic.accepted U 1 1).re := by
  rw [entry_criterion]
  push Not
  refine forall_congr' fun m => forall_congr' fun U => imp_congr_right (fun hu => ?_)
  rw [entryGain,not_lt, Complex.normSq_eq_norm_sq]
  exact sq_le_sq₀ (norm_nonneg _) (success_diag hu.2.1 _).le

#print axioms entry_criterion
#print axioms no_gain_iff
end
end A40
