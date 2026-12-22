import A40.Positive

/-!
# An all-size obstruction from the support of the retained rows

Off-diagonal correlations of the physical input decay by a factor of
1/√3 for each differing bit. After rescaling the diagonal, the witness
for strict gain multiplies cross-row correlations by √7. This gives a
sufficient criterion depending only on which words occur in the rows.
-/
open A40 A40.ManyBitPauli Matrix UnsolvedTargets
namespace A40.Dominance
noncomputable section
variable {n m : ℕ}

theorem nonneg {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : ι → ι → ℂ) (d : ι → ℝ) (w : ι → ι → ℝ)
    (hd : ∀ i, 0 ≤ d i) (diag : ∀ i, (M i i).re = d i)
    (hs : ∀ i j, w i j = w j i)
    (hm : ∀ i j, i ≠ j → 2*‖M i j‖ ≤ w i j * (d i + d j))
    (hw : ∀ i, (∑ j, if i = j then 0 else w i j) ≤ 1) :
    0 ≤ ∑ i, ∑ j, (M i j).re := by
  let g (i j : ι) := if i = j then (0:ℝ) else w i j
  have aux (i j : ι) :
      (if i = j then 2*d i else 0) - g i j*d i - g j i*d j ≤ 2 * (M i j).re := by
    by_cases h : i = j
    · subst j; simp [g,diag]
    have hz := Complex.re_le_norm (-(M i j))
    rw [Complex.neg_re,norm_neg] at hz
    simp only [g,if_neg h,if_neg (Ne.symm h),hs j i]
    linarith [hm i j h]
  have h := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    Finset.sum_le_sum (s:=Finset.univ) fun j _ => aux i j
  have hg : ∑ i, ∑ j, g i j*d i ≤ ∑ i, d i := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_of_le_one_left (hd i) (hw i)
  have hswap : (∑ i, ∑ j, g j i*d j) = ∑ i, ∑ j, g i j*d i := Finset.sum_comm
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum,hswap] at h
  simp at h
  rw [← Finset.mul_sum] at h
  linarith

def W : BitMat := (3:ℂ) • (1:BitMat) - (Real.sqrt 7 : ℂ) • axis
def a (b : Fin 2) := if b = 0 then 3 - Real.sqrt 7 else 3 + Real.sqrt 7
def factor (b c : Fin 2) : ℝ := if b = c then 1 else Real.sqrt 7

theorem a_pos (b) : 0 < a b := by
  unfold a
  split <;> nlinarith [sqrt_seven, Real.sqrt_nonneg 7]

theorem W_diag (b) : W b b = (a b : ℂ) := by
  fin_cases b <;> norm_num [a,W,axis,Qubit.σx,Qubit.σy,Qubit.σz,Matrix.one_apply]

theorem W_norm (b c : Fin 2) :
    Complex.normSq (W c b) = factor b c ^ 2 * (a b * a c) := by
  fin_cases b <;> fin_cases c <;>
    norm_num [W,axis,Qubit.σx,Qubit.σy,Qubit.σz,Matrix.one_apply,Complex.normSq_apply,
      factor,a] <;> nlinarith [sqrt_seven]

def distance (x y : Bits n) := (Finset.univ.filter (fun i => x i ≠ y i)).card

def decay (x y : Bits n) := Real.sqrt ((1/3:ℝ) ^ distance x y)

theorem decay_sq (x y : Bits n) :
    Complex.normSq (input n x y) = Product.diagMass x * Product.diagMass y * decay x y ^ 2 := by
  rw [Product.input_sq,decay,Real.sq_sqrt (by positivity), distance,← Finset.prod_const,
    Finset.prod_filter]
  simp [Product.shrink]

abbrev Site (m : ℕ) := Fin 2 × Bits (m+1)
def row (U : Register (m+1)) (i : Site m) : ℂ := U (keep i.1) i.2
def entry (U : Register (m+1)) (i j : Site m) : ℂ :=
  W j.1 i.1 * (row U i * input (m+1) i.2 j.2 * star (row U j))
def mass (U : Register (m+1)) (i : Site m) : ℝ :=
  a i.1 * Product.diagMass i.2 * Complex.normSq (row U i)
def weightOf (U : Register (m+1)) (i j : Site m) :=
  if row U i = 0 ∨ row U j = 0 then 0 else factor i.1 j.1 * decay i.2 j.2

theorem mass_nn (U : Register (m+1)) (i : Site m) : 0 ≤ mass U i :=
  mul_nonneg (mul_pos (a_pos _) (Product.diag_pos _)).le (Complex.normSq_nonneg _)

theorem entry_diag (U : Register (m+1)) (i : Site m) : (entry U i i).re = mass U i := by
  rw [entry,mass,W_diag,Product.input_diag,mul_right_comm (row U i), Complex.star_def,
    Complex.mul_conj]
  simp
  ring

theorem weight_sym (U : Register (m+1)) (i j : Site m) : weightOf U i j = weightOf U j i := by
  simp only [weightOf,factor,decay,distance]
  simp only [or_comm,ne_comm,eq_comm]

theorem entry_le (U : Register (m+1)) (i j : Site m) :
    2*‖entry U i j‖ ≤ weightOf U i j * (mass U i + mass U j) := by
  unfold weightOf
  split
  next h => rcases h with h|h <;> simp [entry,h]
  have hp := mass_nn U i
  have hq := mass_nn U j
  have hf : 0 ≤ factor i.1 j.1 := by unfold factor; split <;> positivity
  have hr : 0 ≤ decay i.2 j.2 := by unfold decay; positivity
  have he : ‖entry U i j‖ ^ 2 =
      (factor i.1 j.1 * decay i.2 j.2)^2 * (mass U i * mass U j) := by
    rw [← Complex.normSq_eq_norm_sq]
    simp only [entry,map_mul,W_norm,Complex.star_def,Complex.normSq_conj,decay_sq,mass]
    ring
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,he]
  nlinarith [mul_nonneg (sq_nonneg (factor i.1 j.1 * decay i.2 j.2))
    (sq_nonneg (mass U i - mass U j))]

theorem sum_entry (U : Register (m+1)) :
    ∑ i, ∑ j, (entry U i j).re = 3*(Magic.accepted U).trace.re -
      Real.sqrt 7*(axis * Magic.accepted U).trace.re := by
  have eq : (∑ i, ∑ j, entry U i j) = (W * Magic.accepted U).trace := by
    rw [Matrix.trace_mul_comm,Matrix.trace]
    simp only [Fintype.sum_prod_type,diag_apply]
    change _ = ∑ b : Fin 2, (block (U * input (m+1) * Uᴴ) * W) b b
    simp only [entry,row,block,Matrix.mul_apply,submatrix_apply,conjTranspose_apply,Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    ring
  rw [W,sub_mul,Matrix.smul_mul,Matrix.smul_mul,one_mul,Matrix.trace_sub,Matrix.trace_smul,
    Matrix.trace_smul,smul_eq_mul,smul_eq_mul] at eq
  simp only [← Complex.re_sum,eq,Complex.sub_re,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re]
  norm_num

def dominated (U : Register (m+1)) : Prop :=
  ∀ i, (∑ j, if i = j then 0 else weightOf U i j) ≤ 1

theorem no_gain {U : Register (m+1)} (h : dominated U) : ¬ improves U := by
  have he := nonneg (entry U) (mass U) (weightOf U) (mass_nn U) (entry_diag U)
    (weight_sym U) (fun i j _ => entry_le U i j) h
  rw [sum_entry] at he
  exact fun g => (not_lt.mpr (sub_nonneg.mp he)) g.2

#print axioms no_gain
end
end A40.Dominance
