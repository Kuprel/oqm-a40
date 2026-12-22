import A40.Twirl

/-!
# A single strict gain is equivalent to arbitrarily good branches

Every branch in the conclusion has a single fixed Clifford and a single
all-zero measurement outcome, exactly as in the original question.
-/
open A40.ManyBitPauli Matrix UnsolvedTargets
namespace A40
noncomputable section
variable {m : ℕ}

/-- The three Bloch coordinates of a pure state on the positive T axis. -/
def pureCoord := Real.sqrt (1/3)

theorem pureCoord_sq : 3*pureCoord^2 = 1 := by
  rw [pureCoord,Real.sq_sqrt (by norm_num)]
  norm_num

theorem t_lt_pure : t < pureCoord := by
  have h := t_pos
  have hp : 0 ≤ pureCoord := by unfold pureCoord; positivity
  nlinarith [pureCoord_sq,threshold_sq]

def achievable : Set ℝ := {x | ∃ m, ∃ D : Action (m+1), D.law ∧ coord D = x}

theorem strictly_better {x : ℝ} (hx : t < x) (hx' : x < pureCoord) :
    x * Five.denom x < Five.numer x := by
  have hp := t_pos
  have h₁ : 0 < 7*x^2-1 := by nlinarith [threshold_sq]
  have h₂ : 0 < 1-3*x^2 := by nlinarith [pureCoord_sq]
  rw [← sub_pos,Five.growth]
  exact mul_pos (mul_pos (hp.trans hx) h₁) h₂

theorem amplify_table : magicStateThreshold ↔
    ∀ c < pureCoord, ∃ x ∈ achievable, c < x := by
  constructor
  · intro h c hc
    obtain ⟨m,D,hd,hg⟩ := coset_criterion.mp h
    have ha : coord D ∈ achievable := ⟨m,D,hd,rfl⟩
    have hne : achievable.Nonempty := ⟨coord D,ha⟩
    by_contra! hb
    have b : BddAbove achievable := ⟨c,fun _ hx => hb _ hx⟩
    let u := sSup achievable
    have hu : u < pureCoord := (csSup_le hne hb).trans_lt hc
    have hl : t < u := ((coord_wins hd).mp hg).trans_le (le_csSup b ha)
    have hs : achievable ⊆ {x | Five.numer x ≤ u * Five.denom x} := by
      rintro _ ⟨n,R,hr,rfl⟩
      exact round_bound hr (fun w => le_csSup b ⟨_,roundFive R w, round_law hr w,rfl⟩)
    have closed : IsClosed {x | Five.numer x ≤ u * Five.denom x} := by
      apply isClosed_le
      · unfold Five.numer
        fun_prop
      · unfold Five.denom
        fun_prop
    have he : Five.numer u ≤ u * Five.denom u :=
      closure_minimal hs closed (csSup_mem_closure hne b)
    exact (strictly_better hl hu).not_ge he
  · intro h
    obtain ⟨_,⟨m,D,hd,rfl⟩,hg⟩ := h t t_lt_pure
    exact coset_criterion.mpr ⟨m,D,hd,(coord_wins hd).mpr hg⟩

theorem coord_physical {D F : Action (m+1)} {U : Register (m+1)}
    (hd : D.law) (inv : Inverse D F) (hF : F.agrees U) (c : ℝ) :
    c < coord D ↔ 3*c*(Magic.accepted U).trace.re < (axis * Magic.accepted U).trace.re := by
  have hp := coset_pos hd
  have he := scaled hF false
  have ha := scaled hF true
  simp [test,tally_cosets hd inv] at he
  simp [test,tally_cosets hd inv,Fin.sum_univ_four] at ha
  rw [coord,lt_div_iff₀ (by positivity), ← he, ← ha]
  rw [show c * (3 * (2^m * Real.sqrt 7 ^ (m+1) * (Magic.accepted U).trace.re)) =
      (2^m * Real.sqrt 7 ^ (m+1)) * (3*c*(Magic.accepted U).trace.re) by ring,
    mul_lt_mul_iff_right₀ (by positivity : 0 < 2^m * Real.sqrt 7 ^ (m+1))]

theorem amplification : magicStateThreshold ↔
    ∀ c < pureCoord, ∃ m : ℕ, ∃ U : Register (m+1), Magic.clifford U ∧
      0 < (Magic.accepted U).trace.re ∧
      3*c*(Magic.accepted U).trace.re < (axis * Magic.accepted U).trace.re := by
  constructor
  · intro h c hc
    obtain ⟨_,⟨m,D,hd,rfl⟩,hg⟩ := amplify_table.mp h c hc
    obtain ⟨F,hF,inv⟩ := Action.exists_inverse hd
    obtain ⟨U,hu,hU⟩ := Action.realize hF
    exact ⟨m,U,hu,success_pos hu.2.1,(coord_physical hd inv hU c).mp hg⟩
  · intro h
    obtain ⟨m,U,hu,hp,hg⟩ := h t t_lt_pure
    refine ⟨m,U,hu,hp,?_⟩
    have hs : 0 < Real.sqrt 7 := by positivity
    rw [t,← mul_div_assoc,div_mul_eq_mul_div,div_lt_iff₀ hs] at hg
    change 3*(Magic.accepted U).trace.re < Real.sqrt 7 * (axis * Magic.accepted U).trace.re
    linarith

#print axioms amplification
end
end A40
