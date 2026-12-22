import A40.PauliBound

/-!
# A subexponential bound would suffice

The entry ratio squares under an even-parity round. Consequently one
violation would give ratios growing exponentially in the input count.
-/
open A40.ManyBitPauli Matrix UnsolvedTargets
namespace A40
noncomputable section
variable {m : ℕ}

def ratio (D : Action (m+1)) : ℝ :=
  Real.sqrt (coset D 1^2 + coset D 2^2) / (coset D 0 - coset D 3)

theorem ratio_sq (D : Action (m+1)) :
    ratio D ^ 2 = (coset D 1^2 + coset D 2^2)/(coset D 0 - coset D 3)^2 := by
  rw [ratio,div_pow,Real.sq_sqrt (by positivity)]

theorem ratio_one {D : Action (m+1)} (hd : D.law) :
    1 < ratio D ↔ (coset D 0 - coset D 3)^2 < coset D 1^2 + coset D 2^2 := by
  have hp := sub_pos.mpr (coset_gt_z hd)
  rw [ratio,lt_div_iff₀ hp,one_mul,Real.lt_sqrt hp.le]

theorem ratio_entry {D F : Action (m+1)} {U : Register (m+1)}
    (hd : D.law) (inv : Inverse D F) (hf : F.agrees U) (hu : U * Uᴴ = 1) :
    ratio D = ‖Magic.accepted U 0 1‖ / (Magic.accepted U 1 1).re := by
  have hp := sub_pos.mpr (coset_gt_z hd)
  have hq := success_diag hu 1
  have hr : 0 ≤ ratio D := by unfold ratio; positivity
  apply (sq_eq_sq₀ hr (by positivity)).mp
  rw [ratio_sq D,div_pow]
  obtain ⟨h0,h1,h2,h3⟩ := pauli_coords (Magic.accepted U) (accepted_star hu)
  rw [← measured hd inv hf 0,← measured hd inv hf 3,
    ← measured hd inv hf 1,← measured hd inv hf 2,h0,h1,h2,h3,← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply]
  rw [← mul_sub,show (Magic.accepted U 0 0).re + (Magic.accepted U 1 1).re -
    ((Magic.accepted U 0 0).re - (Magic.accepted U 1 1).re) = 2*(Magic.accepted U 1 1).re by ring]
  field_simp

theorem even_ratio (D : Action (m+1)) : ratio (TwoAxis.even D D) = ratio D ^ 2 := by
  simp [ratio,TwoAxis.even_coset]
  rw [div_pow,Real.sq_sqrt (by positivity),
    show (coset D 1*coset D 1-coset D 2*coset D 2)^2 +
      (coset D 2*coset D 1+coset D 1*coset D 2)^2 =
        (coset D 1^2+coset D 2^2)^2 by ring,Real.sqrt_sq (by positivity)]
  congr 1
  ring

theorem parallel_powers {D : Action (m+1)} (hd : D.law) (k : ℕ) :
    ∃ n, ∃ E : Action (n+1), E.law ∧ n+1 = (m+1)*2^k ∧ ratio E = ratio D ^ (2^k) := by
  induction k with
  | zero => exact ⟨m,D,hd,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨n,E,he,hn,hr⟩ := ih
    refine ⟨_,TwoAxis.even E E, TwoAxis.even_law he he,?_,?_⟩
    · rw [pow_succ, ← mul_assoc, ← hn,Blocks.width]; ring
    · rw [even_ratio,hr,← pow_mul,pow_succ]

theorem exponential_growth (h : magicStateThreshold) :
    ∃ b : ℝ, 1 < b ∧ ∀ K : ℝ, ∃ m, ∃ U : Register (m+1), Magic.clifford U ∧
      K * b^(m+1) * (Magic.accepted U 1 1).re < ‖Magic.accepted U 0 1‖ := by
  obtain ⟨m,D,hd,hg⟩ := TwoAxis.transverse.mp h
  have hr := (ratio_one hd).mpr hg
  obtain ⟨b,hb,h₁,h₂⟩ := exists_pow_btwn (n:=m+1) (by omega) hr (by linarith)
  have hb1 : 1 < b := by
    by_contra! he
    exact h₁.not_ge (pow_le_one₀ hb.le he)
  refine ⟨b,hb1,fun K => ?_⟩
  have hq : 1 < ratio D / b^(m+1) := (one_lt_div (by positivity)).mpr h₂
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt K hq
  have h' := hk.trans_le (pow_le_pow_right₀ hq.le (Nat.lt_two_pow_self (n:=k)).le)
  rw [div_pow,lt_div_iff₀ (by positivity),← pow_mul] at h'
  obtain ⟨n,E,he,hn,hv⟩ := parallel_powers hd k
  obtain ⟨F,hF,inv⟩ := Action.exists_inverse he
  obtain ⟨U,hu,hU⟩ := Action.realize hF
  rw [← hn,← hv,ratio_entry he inv hU hu.2.1, lt_div_iff₀ (success_diag hu.2.1 _)] at h'
  exact ⟨n,U,hu,h'⟩

theorem subexponential_iff : ¬magicStateThreshold ↔
    ∀ b : ℝ, 1 < b → ∃ K : ℝ, ∀ (n : ℕ) (U : Register n), Magic.clifford U → ∀ x y : Bits n,
      ‖basisMatrix U x y‖ ≤ K * b^n * (basisMatrix U y y).re := by
  constructor
  · intro h b hb
    refine ⟨1,fun n U hu x y => ?_⟩
    rw [one_mul]
    have hl := column_bound_iff.mp h n U hu x y
    exact hl.trans (le_mul_of_one_le_left ((norm_nonneg _).trans hl) (one_le_pow₀ hb.le))
  · intro h hg
    obtain ⟨b,hb,hg'⟩ := exponential_growth hg
    obtain ⟨K,hK⟩ := h b hb
    obtain ⟨m,U,hu,he⟩ := hg' K
    exact he.not_ge (hK _ U hu (keep 0) (keep 1))

#print axioms exponential_growth
#print axioms subexponential_iff
end
end A40
