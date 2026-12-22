import A40.Magic

/-!
# No gain from two computational words at arbitrary length

Only the two retained rows of the matrix are constrained. Their phases
can be arbitrary and the other rows do not enter the proof.
-/

open A40 A40.ManyBitPauli Matrix UnsolvedTargets
namespace A40
noncomputable section

theorem sqrt_seven : (Real.sqrt 7)^2 = 7 := Real.sq_sqrt (by norm_num)
theorem threshold_sq : 7*t^2 = 1 := by
  rw [t,div_pow, sqrt_seven]
  norm_num

namespace Product
variable {n m : ℕ}

def mass (a : Fin 2) : ℝ := if a = 0 then (1+t)/2 else (1-t)/2
def diagMass (x : Bits n) := ∏ j, mass (x j)
def shrink (a b : Fin 2) : ℝ := if a = b then 1 else 1/3

theorem mass_pos (a : Fin 2) : 0 < mass a := by
  have hp : 0 < t := by unfold t; positivity
  have ht : t < 1 := by nlinarith [threshold_sq]
  unfold mass
  split <;> linarith

theorem diag_pos (x : Bits n) : 0 < diagMass x :=
  Finset.prod_pos fun _ _ => mass_pos _

theorem local_sq (a b : Fin 2) :
    Complex.normSq (Qubit.ρ t t t a b) = mass a * mass b * shrink a b := by
  fin_cases a <;> fin_cases b <;>
    norm_num [mass, shrink, Qubit.ρ_eq, Complex.normSq_apply, Complex.div_re,
      Complex.div_im] <;> nlinarith [threshold_sq]

theorem input_diag (x : Bits n) : input n x x = (diagMass x : ℂ) := by
  rw [input,piKron_apply,diagMass,Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  generalize x j = a
  fin_cases a <;> simp [mass,Qubit.ρ_eq]

theorem input_star (x y : Bits n) : input n y x = star (input n x y) := by
  simp only [input, piKron_apply, star_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  generalize x j = a
  generalize y j = b
  fin_cases a <;> fin_cases b <;> simp [Qubit.ρ_eq]
  ring

theorem input_sq (x y : Bits n) :
    Complex.normSq (input n x y) =
      diagMass x * diagMass y * ∏ j, shrink (x j) (y j) := by
  simp only [input,piKron_apply,map_prod,local_sq,Finset.prod_mul_distrib,diagMass]

theorem shrink_bound (x y : Bits n) {i j : Fin n} (h : i ≠ j)
    (hi : x i ≠ y i) (hj : x j ≠ y j) :
    (∏ k, shrink (x k) (y k)) ≤ 1/9 := by
  have aux := Finset.prod_le_prod_of_subset_of_le_one
    (Finset.subset_univ ({i,j} : Finset (Fin n)))
    (f := fun k => shrink (x k) (y k)) (fun k _ => by unfold shrink; split <;> norm_num)
    (fun k _ _ => by unfold shrink; split <;> norm_num)
  exact aux.trans (by norm_num [h,hi,hj,shrink])

/-- A single differing bit fixes the ratio of the two diagonal entries.
Two or more differing bits suppress the squared coherence by at least nine. -/
theorem alternative {x y : Bits n} (hne : x ≠ y) :
    (7 * (diagMass x - diagMass y)^2 = (diagMass x + diagMass y)^2 ∧
      3 * Complex.normSq (input n x y) = diagMass x * diagMass y) ∨
    9 * Complex.normSq (input n x y) ≤ diagMass x * diagMass y := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  rw [input_sq]
  by_cases h : ∃ j, i ≠ j ∧ x j ≠ y j
  · right
    obtain ⟨j,hj,h'⟩ := h
    have aux := mul_le_mul_of_nonneg_left (shrink_bound x y hj hi h')
      (mul_pos (diag_pos x) (diag_pos y)).le
    linarith
  left
  push Not at h
  have hx : ∏ j ∈ Finset.univ.erase i, mass (x j) =
      ∏ j ∈ Finset.univ.erase i, mass (y j) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [h j (Finset.mem_erase.mp hj).1.symm]
  have he : ∏ j ∈ Finset.univ.erase i, shrink (x j) (y j) = 1 := by
    refine Finset.prod_eq_one fun j hj => ?_
    rw [h j (Finset.mem_erase.mp hj).1.symm]
    simp [shrink]
  constructor
  · rw [diagMass,diagMass,← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ (fun j => mass (y j)) (Finset.mem_univ i),hx,
        ← sub_mul, ← add_mul, mul_pow, mul_pow, ← mul_assoc]
    congr 1
    generalize x i = a at hi ⊢
    generalize y i = b at hi ⊢
    fin_cases a <;> fin_cases b <;> (first | exact False.elim (hi rfl) | (norm_num [mass]; nlinarith [threshold_sq]))
  · rw [← Finset.mul_prod_erase Finset.univ (fun j => shrink (x j) (y j))
      (Finset.mem_univ i), he,shrink, if_neg hi]
    ring

theorem numerical {p q w s : ℝ} (hs : s^2 = 7) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : (7*(p-q)^2 = (p+q)^2 ∧ 3*w = p*q) ∨ 9*w ≤ p*q) :
    56*w ≤ (3*(p+q) - s*(p-q))^2 ∧ 0 ≤ 3*(p+q) - s*(p-q) := by
  have hsq : (s*(p-q))^2 = 7*(p-q)^2 := by rw [mul_pow,hs]
  have hnon : 0 ≤ 3*(p+q) - s*(p-q) := by
    nlinarith [mul_nonneg hp hq,sq_nonneg (p-q)]
  refine ⟨?_,hnon⟩
  rcases h with ⟨h1,h2⟩|h
  · have hn : s*(p-q) ≤ p+q := by nlinarith
    have hle := pow_le_pow_left₀ (show 0 ≤ 2*(p+q) by linarith)
      (show 2*(p+q) ≤ 3*(p+q) - s*(p-q) by linarith) 2
    nlinarith
  have he : (3*(p+q)-s*(p-q))^2 = (s*(p+q)-3*(p-q))^2 + 8*p*q := by
    linear_combination ((p-q)^2-(p+q)^2)*hs
  nlinarith [sq_nonneg (s*(p+q)-3*(p-q)),mul_nonneg hp hq]

def twoRows (U : Register (m+1)) : Prop :=
  ∃ x : Fin 2 → Bits (m+1), x 0 ≠ x 1 ∧ ∃ u : Fin 2 → ℂ,
    (∀ i, Complex.normSq (u i) = 1) ∧
    ∀ i j, U (keep i) j = if j = x i then u i else 0

theorem entries {U : Register (m+1)} {x : Fin 2 → Bits (m+1)} {u : Fin 2 → ℂ}
    (hu : ∀ i j, U (keep i) j = if j = x i then u i else 0) (a b : Fin 2) :
    Magic.accepted U a b = u a * input (m+1) (x a) (x b) * star (u b) := by
  change (U * input (m+1) * Uᴴ) (keep a) (keep b) = _
  simp [Matrix.mul_apply,conjTranspose_apply,hu,ite_mul,mul_ite,apply_ite (starRingEnd ℂ)]

theorem no_gain {U : Register (m+1)} (h : twoRows U) : ¬ improves U := by
  obtain ⟨x,hx,u,hu,hrows⟩ := h
  let p := diagMass (x 0)
  let q := diagMass (x 1)
  let z := Magic.accepted U 0 1
  have hp : 0 < p := diag_pos _
  have hq : 0 < q := diag_pos _
  have d (a) : Magic.accepted U a a = (diagMass (x a) : ℂ) := by
    rw [entries hrows, input_diag,mul_right_comm, Complex.star_def,
      Complex.mul_conj,hu,Complex.ofReal_one,one_mul]
  have adj : Magic.accepted U 1 0 = star z := by
    simp only [z,entries hrows, input_star (x 0) (x 1),star_mul,star_star]
    ring
  have sq : Complex.normSq z = Complex.normSq (input (m+1) (x 0) (x 1)) := by
    simp [z,entries hrows,hu]
  have num := numerical sqrt_seven hp.le hq.le (alternative hx)
  rw [← sq] at num
  have b : (Real.sqrt 7 * (2*(z.re-z.im)))^2 ≤ 56*Complex.normSq z := by
    rw [mul_pow,sqrt_seven,Complex.normSq_apply]
    nlinarith [sq_nonneg (z.re+z.im)]
  have bound : Real.sqrt 7 * (2*(z.re-z.im)) ≤ 3*(p+q)-Real.sqrt 7*(p-q) := by
    nlinarith [num.2,b.trans num.1]
  have a : (axis * Magic.accepted U).trace.re = p-q+2*(z.re-z.im) := by
    rw [axis,Matrix.trace_fin_two,Matrix.mul_apply,Matrix.mul_apply,Fin.sum_univ_two,
      Fin.sum_univ_two,d,d,adj]
    simp [Qubit.σx,Qubit.σy,Qubit.σz,p,q,z]
    ring
  have b' : (Magic.accepted U).trace.re = p+q := by
    simp [Matrix.trace_fin_two,d,p,q]
  rintro ⟨_,hg⟩
  rw [a,b'] at hg
  linarith

#print axioms no_gain
end Product
end
end A40
