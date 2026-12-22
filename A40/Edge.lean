import A40.TwoAxis
open A40.ManyBitPauli UnsolvedTargets
namespace A40.TwoAxis
noncomputable section

variable {m : ℕ}
def scores : Set ℝ := {x | ∃ m, ∃ D : Action (m+1), D.law ∧ edge D = x}

def upper (c : ℝ) := ∀ (m : ℕ) (D : Action (m+1)), D.law → edge D ≤ c

theorem from_axis : magicStateThreshold → ¬ upper (1/2) := by
  intro h hu
  have hp : 1/2 < pureCoord := by
    have : 0 ≤ pureCoord := by unfold pureCoord; positivity
    nlinarith [pureCoord_sq]
  obtain ⟨_,⟨m,D,hd,rfl⟩,hx⟩ := amplify_table.mp h (1/2) hp
  have h₀ := coset_pos hd
  rw [coord,lt_div_iff₀ (by positivity)] at hx
  have hb (u : Fin 3) : coset D (cycleAxis u 1) + coset D (cycleAxis u 3) ≤ coset D 0 := by
    have hl := then_law (cycle_law m u) hd
    have he := hu _ _ hl
    have hz := coset_pos hl
    rw [edge,div_le_iff₀ (by positivity)] at he
    simp only [permute_coset,(cycle_rules u 0 0).1] at he
    linarith
  have h1 : coset D 1 + coset D 3 ≤ coset D 0 := hb 0
  have h2 : coset D 2 + coset D 1 ≤ coset D 0 := hb 1
  have h3 : coset D 3 + coset D 2 ≤ coset D 0 := hb 2
  linarith

theorem if_no_gain (h : ¬ magicStateThreshold) : upper (3*t/2) := by
  intro m D hd
  have hb {n : ℕ} {E : Action (n+1)} (he : E.law) :
      coset E 1 + coset E 2 + coset E 3 ≤ t*(3*coset E 0) := by
    apply (div_le_iff₀ (mul_pos (by norm_num) (coset_pos he))).mp
    exact not_lt.mp (fun hg => h (coset_criterion.mpr ⟨n,E,he,(coord_wins he).mpr hg⟩))
  have ha := hb hd
  have ha' := hb (swap_law hd)
  simp [swap_coset,flip] at ha'
  have hp := coset_pos hd
  rw [edge,div_le_iff₀ (by positivity)]
  linarith

def num (x : ℝ) := x^2 * (3+x^2)
def den (x : ℝ) := 1 + 2*x^2 + 2*x^4

theorem recurrence {c : ℝ} (hc : upper c) {D : Action (m+1)} (hd : D.law) :
    num (edge D) ≤ c * den (edge D) := by
  have mix4 := mix_square (mix_swap (mix_square (mix_sym hd)))
  have he := mix_bound hc mix4
  simp [square,flip,sym] at he
  have hp := coset_pos hd
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2 * (2*coset D 0)^4)
  unfold num den
  linarith

theorem grows {x : ℝ} (hx : 1/2 < x) (hx' : x ≤ 3*t/2) : x * den x < num x := by
  have ht : t < 2/5 := by nlinarith [t_pos,threshold_sq]
  have h1 : x ≤ 3/5 := by linarith
  have hp : 0 < x := by linarith
  have h2 : x^3 ≤ (3/5:ℝ)^3 := pow_le_pow_left₀ hp.le h1 _
  have hg : num x - x * den x = x * (2*x-1) * (1-x-x^3) := by unfold den num; ring
  rw [← sub_pos,hg]
  exact mul_pos (mul_pos hp (by linarith)) (by linarith)

theorem edge_obstruction (h : ¬ magicStateThreshold) : upper (1/2) := by
  intro m D hd
  have hx : edge D ∈ scores := ⟨m,D,hd,rfl⟩
  have ne : scores.Nonempty := ⟨edge D,hx⟩
  have bnd : ∀ x ∈ scores, x ≤ 3*t/2 := by
    rintro x ⟨n,E,he,rfl⟩
    exact if_no_gain h n E he
  have b : BddAbove scores := ⟨3*t/2,fun x hx => bnd x hx⟩
  have hu : upper (sSup scores) := fun n E he => le_csSup b ⟨n,E,he,rfl⟩
  have hs : scores ⊆ {x | num x ≤ sSup scores * den x} := by
    rintro x ⟨n,E,he,rfl⟩
    exact recurrence hu he
  have cl : IsClosed {x | num x ≤ sSup scores * den x} := by
    apply isClosed_le
    · unfold num
      fun_prop
    · unfold den
      fun_prop
  have hsup : num (sSup scores) ≤ sSup scores * den (sSup scores) :=
    closure_minimal hs cl (csSup_mem_closure ne b)
  refine (hu m D hd).trans (not_lt.mp fun hlt => ?_)
  exact (grows hlt (csSup_le ne bnd)).not_ge hsup

theorem criterion : magicStateThreshold ↔
    ∃ m, ∃ D : Action (m+1), D.law ∧ coset D 0 < coset D 1 + coset D 3 := by
  constructor
  · intro h
    have hn := from_axis h
    unfold upper at hn
    push Not at hn
    obtain ⟨m,D,hd,hg⟩ := hn
    have hp := coset_pos hd
    rw [edge,lt_div_iff₀ (by positivity)] at hg
    exact ⟨m,D,hd,by linarith⟩
  · rintro ⟨m,D,hd,hg⟩
    by_contra h
    have hb := edge_obstruction h m D hd
    have hp := coset_pos hd
    rw [edge,div_le_iff₀ (by positivity)] at hb
    linarith

#print axioms criterion
end
end A40.TwoAxis
