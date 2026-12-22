import A40.Product
import A40.Cosets

/-!
# Strict positivity of postselection

At this noise level the input has an invertible square factor. In
particular even a very unlikely branch has a well-defined normalized
output. The proof applies to every unitary, independently of its
action on Pauli operators.
-/
open A40 A40.ManyBitPauli Matrix UnsolvedTargets
namespace A40
noncomputable section
variable {m n : ℕ}

theorem axis_star : axisᴴ = axis := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [axis,Qubit.σx,Qubit.σy,Qubit.σz]

theorem axis_sq : axis * axis = (3 : ℂ) • (1 : BitMat) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [axis, Qubit.σx,Qubit.σy,Qubit.σz, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.one_apply,Complex.I_mul_I] <;> ring_nf <;> norm_num [Complex.I_sq]

theorem t_pos : 0 < t := by unfold t; positivity

theorem factor_single : ∃ R V : BitMat, R * Rᴴ = Qubit.ρ t t t ∧ R * V = 1 := by
  let a : ℝ := Real.sqrt ((1+2*t)/4)
  let b : ℝ := t / (4*a)
  have hp := t_pos
  have ap : 0 < a := by unfold a; positivity
  have aa : a^2 = (1+2*t)/4 := Real.sq_sqrt (by positivity)
  have ab : 2*a*b = t/2 := by unfold b; field_simp; ring
  have bb : 3*b^2 = (1-2*t)/4 := by
    apply mul_left_cancel₀ (show (4*a^2) ≠ 0 by positivity)
    rw [show 4*a^2 * (3*b^2) = 3*(2*a*b)^2 by ring,ab,aa]
    nlinarith [threshold_sq]
  have c₀ : (a:ℂ)*(a:ℂ) + b*b*3 = 1/2 := by
    simpa using congrArg Complex.ofReal (show a*a + b*b*3 = 1/2 by nlinarith)
  have c₁ : (a:ℂ)*b + b*a = 1/2*(t:ℂ) := by
    simpa using congrArg Complex.ofReal (show a*b + b*a = 1/2*t by nlinarith)
  have c₂ : (a:ℂ)*(a:ℂ) + (-b)*b*3 = (t:ℂ) := by
    exact_mod_cast (show a*a + (-b)*b*3 = t by nlinarith)
  have c₃ : (a:ℂ)*b + (-b)*a = 0 := by ring
  let R : BitMat := (a:ℂ) • (1:BitMat) + (b:ℂ) • axis
  refine ⟨R,(t:ℂ)⁻¹ • ((a:ℂ) • (1:BitMat) + (-(b:ℂ)) • axis),?_,?_⟩
  · have he : Rᴴ = R := by simp [R,axis_star]
    rw [he]
    have hr : Qubit.ρ t t t = (1/2:ℂ) • (1:BitMat) + ((1/2:ℂ)*t) • axis := by
      simp only [Qubit.ρ,axis,smul_add,mul_smul]
      abel
    unfold R
    simp only [add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,
      axis_sq,smul_smul,hr]
    rw [← c₁,← c₀,add_smul,add_smul,← mul_assoc (b:ℂ) b 3]
    abel
  · rw [Matrix.mul_smul]
    have h : R * ((a:ℂ) • (1:BitMat) + (-(b:ℂ)) • axis) = (t:ℂ) • (1:BitMat) := by
      simp only [R,add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,axis_sq,smul_smul]
      have he := congrArg (fun c : ℂ => c • axis) c₃
      simp only [add_smul,zero_smul] at he
      rw [← c₂,add_smul,← mul_assoc (-(b:ℂ)) b 3]
      rw [add_assoc,← add_assoc (((a:ℂ)*b) • axis),he,zero_add]
    rw [h,inv_smul_smul₀ (by exact_mod_cast hp.ne' : (t:ℂ) ≠ 0)]

theorem factor_input (n : ℕ) : ∃ R V : Register n, R * Rᴴ = input n ∧ R * V = 1 := by
  obtain ⟨r,v,hr,hv⟩ := factor_single
  exact ⟨piKron (fun _ => r),piKron (fun _ => v), by rw [piKron_star,piKron_mul]; simp [hr,input],
    by rw [piKron_mul]; simp [hv,piKron_one]⟩

theorem accepted_factor {U : Register (m+1)} (hu : U * Uᴴ = 1) :
    ∃ W : Register (m+1), Magic.accepted U = block (W * Wᴴ) ∧
      ∀ i, 0 < ((W * Wᴴ) i i).re := by
  obtain ⟨R,V,hR,hV⟩ := factor_input (m+1)
  let W := U * R
  have inv : W * (V * Uᴴ) = 1 := by simp [W,Matrix.mul_assoc, ← Matrix.mul_assoc R V,hV,hu]
  have eq : U * input (m+1) * Uᴴ = W * Wᴴ := by
    simp [W, ← hR,Matrix.mul_assoc]
  refine ⟨W,congrArg block eq,fun i => ?_⟩
  have nz : ∃ j, W i j ≠ 0 := by
    by_contra! he
    have := congrArg (fun M : Register (m+1) => M i i) inv
    simp [Matrix.mul_apply,he] at this
  obtain ⟨j,hj⟩ := nz
  simp only [Matrix.mul_apply,conjTranspose_apply, Complex.star_def,
    Complex.mul_conj,Complex.re_sum,Complex.ofReal_re]
  exact Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _)
    ⟨j,Finset.mem_univ _,Complex.normSq_pos.mpr hj⟩

theorem success_diag {U : Register (m+1)} (hu : U * Uᴴ = 1) (i : Fin 2) :
    0 < (Magic.accepted U i i).re := by
  obtain ⟨W,he,hp⟩ := accepted_factor hu
  rw [he]
  exact hp (keep i)

theorem accepted_star {U : Register (m+1)} (hu : U * Uᴴ = 1) :
    Magic.accepted U 1 0 = star (Magic.accepted U 0 1) := by
  obtain ⟨W,he,_⟩ := accepted_factor hu
  rw [he]
  change (W * Wᴴ) (keep 1) (keep 0) = ((W * Wᴴ)ᴴ) (keep 1) (keep 0)
  rw [conjTranspose_mul,conjTranspose_conjTranspose]

theorem success_pos {U : Register (m+1)} (hu : U * Uᴴ = 1) :
    0 < (Magic.accepted U).trace.re := by
  rw [Matrix.trace_fin_two,Complex.add_re]
  exact add_pos (success_diag hu 0) (success_diag hu 1)

theorem coset_pos {R : Action (m+1)} (hr : R.law) : 0 < coset R 0 := by
  obtain ⟨F,hF,inv⟩ := Action.exists_inverse hr
  obtain ⟨U,hu,hD⟩ := Action.realize hF
  have eq := scaled hD false
  simp [test,tally_cosets hr inv] at eq
  rw [← eq]
  exact mul_pos (by positivity) (success_pos hu.2.1)

#print axioms success_pos
#print axioms coset_pos
end
end A40
