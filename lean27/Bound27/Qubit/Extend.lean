import Bound27.Factor

/-!
# The self-dual code with the output as root

For a Hermitian self-orthogonal code `C` of dimension `m` on `n = 2m + 1` sites and a word
`y` of norm one orthogonal to `C`, the code `D = {(a, a y + c) : a ∈ 𝔽₄, c ∈ C}` on the
sites `Option (Fin n)` (the root is `none`) is self-dual (`extend_selfDual`), and
`target D none s t = 3 (A(t) + s B₁(t))` where `A = wEval C` and
`B₁(t) = ∑_{c ∈ C} (-t²)^{wt(y + c)/2}` (`target_extend`).
-/

namespace Bound27.Qubit
open Theory.HermitianCode Finset

noncomputable section

variable {n : ℕ}

/-- The code `{(a, a y + c)}`: the root `none` carries `a`. -/
def extend (C : Code (Fin n)) (y : Fin n → Letter) : Code (Option (Fin n)) where
  carrier := {x | (fun i => x (some i)) - x none • y ∈ C}
  add_mem' {a b} ha hb := by
    have := C.add_mem ha hb
    show (fun i => (a + b) (some i)) - (a + b) none • y ∈ C
    convert this using 1
    funext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  zero_mem' := by
    simp only [Set.mem_setOf_eq, Pi.zero_apply, zero_smul, sub_zero]
    exact C.zero_mem
  smul_mem' c x hx := by
    have := C.smul_mem c hx
    show (fun i => (c • x) (some i)) - (c • x) none • y ∈ C
    convert this using 1
    funext i
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring

variable {C : Code (Fin n)} {y : Fin n → Letter}

/-- The pair `(a, c)` of a word `(a, a y + c)` of the extension. -/
def extendEquiv (C : Code (Fin n)) (y : Fin n → Letter) : extend C y ≃ Letter × C where
  toFun x := (x.val none, ⟨(fun i => x.val (some i)) - x.val none • y, x.property⟩)
  invFun p := ⟨fun o => o.elim p.1 (fun i => p.1 * y i + p.2.val i), by
    change (fun i => p.1 * y i + p.2.val i) - p.1 • y ∈ C
    convert p.2.property using 1
    funext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring⟩
  left_inv x := by
    apply Subtype.ext
    funext o
    cases o with
    | none => rfl
    | some i =>
      simp only [Option.elim, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
  right_inv p := by
    refine Prod.ext rfl (Subtype.ext ?_)
    funext i
    simp only [Option.elim, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

theorem weight_option (f : Option (Fin n) → Letter) :
    weight f = (if f none = 0 then 0 else 1) + weight (fun i => f (some i)) := by
  classical
  simp only [weight, card_filter]
  rw [Fintype.sum_option]
  congr 1
  split_ifs <;> simp_all

theorem weight_smul {a : Letter} (ha : a ≠ 0) (z : Fin n → Letter) : weight (a • z) = weight z := by
  classical
  simp only [weight]
  congr 1
  ext i
  simp [ha]

theorem weight_odd_of_norm {z : Fin n → Letter} (h : Theory.HermitianCode.inner z z = 1) :
    weight z % 2 = 1 := by
  rw [self_weight] at h
  rcases Nat.even_or_odd (weight z) with ⟨j, hj⟩ | ⟨j, hj⟩
  · exfalso
    rw [hj, Nat.cast_add, twice] at h
    exact zero_ne_one h
  · omega

/-- `B₁(t) = ∑_{c ∈ C} (-t²)^{wt(y + c)/2}`. -/
def wOdd (C : Code (Fin n)) [Fintype C] (y : Fin n → Letter) (t : ℝ) : ℝ :=
  ∑ c : C, (-t ^ 2) ^ (weight (y + c.val) / 2)

theorem inner_y_c (hC : Isotropic C) (hyy : Theory.HermitianCode.inner y y = 1)
    (hyC : ∀ x ∈ C, Theory.HermitianCode.inner y x = 0) {c : Fin n → Letter} (hc : c ∈ C) :
    Theory.HermitianCode.inner (y + c) (y + c) = 1 := by
  have h1 := hyC c hc
  have h2 : Theory.HermitianCode.inner c y = 0 := by rw [Theory.HermitianCode.inner_flip, h1]; ring
  rw [Theory.HermitianCode.inner_add_left, Theory.HermitianCode.inner_add_right, Theory.HermitianCode.inner_add_right, hyy, h1, h2, hC c hc c hc]
  ring

theorem extend_iso (hC : Isotropic C) (hyy : Theory.HermitianCode.inner y y = 1)
    (hyC : ∀ x ∈ C, Theory.HermitianCode.inner y x = 0) : Isotropic (extend C y) := by
  intro x hx x' hx'
  set a := x none
  set a' := x' none
  set c := (fun i => x (some i)) - a • y
  set c' := (fun i => x' (some i)) - a' • y
  have hxs : (fun i => x (some i)) = a • y + c := by simp [c]
  have hxs' : (fun i => x' (some i)) = a' • y + c' := by simp [c']
  have hcy : Theory.HermitianCode.inner c y = 0 := by rw [Theory.HermitianCode.inner_flip, hyC c hx]; ring
  have hsplit : Theory.HermitianCode.inner x x' =
      a ^ 2 * a' + Theory.HermitianCode.inner (fun i => x (some i)) (fun i => x' (some i)) := by
    simp only [Theory.HermitianCode.inner]
    rw [Fintype.sum_option]
  rw [hsplit, hxs, hxs', Theory.HermitianCode.inner_add_left,
    Theory.HermitianCode.inner_add_right, Theory.HermitianCode.inner_add_right]
  simp only [Theory.HermitianCode.inner_smul_left, Theory.HermitianCode.inner_smul_right]
  rw [hyy, hyC c' hx', hcy, hC c hx c' hx']
  simp only [mul_one, mul_zero, add_zero]
  rw [mul_comm a' (a ^ 2)]
  exact twice _

theorem extend_selfDual (hC : Isotropic C) (hyy : Theory.HermitianCode.inner y y = 1)
    (hyC : ∀ x ∈ C, Theory.HermitianCode.inner y x = 0)
    (hlen : n = 2 * Module.finrank Letter C + 1) : SelfDual (extend C y) := by
  classical
  refine ⟨extend_iso hC hyy hyC, ?_⟩
  have hc := Fintype.card_congr (extendEquiv C y)
  rw [Fintype.card_prod, Module.card_eq_pow_finrank (K := Letter) (V := extend C y),
    Module.card_eq_pow_finrank (K := Letter) (V := C), letters_card, ← pow_succ'] at hc
  have hf : Module.finrank Letter (extend C y) = Module.finrank Letter C + 1 :=
    Nat.pow_right_injective (by norm_num : 2 ≤ 4) hc
  rw [Fintype.card_option, Fintype.card_fin]
  omega

/-- Multiplication by a nonzero letter permutes the code. -/
def scaleEquiv (C : Code (Fin n)) {a : Letter} (ha : a ≠ 0) : C ≃ C where
  toFun c := ⟨a⁻¹ • c.val, C.smul_mem _ c.property⟩
  invFun c := ⟨a • c.val, C.smul_mem _ c.property⟩
  left_inv c := Subtype.ext (by
    show a • (a⁻¹ • c.val) = c.val
    rw [smul_smul, mul_inv_cancel₀ ha, one_smul])
  right_inv c := Subtype.ext (by
    show a⁻¹ • (a • c.val) = c.val
    rw [smul_smul, inv_mul_cancel₀ ha, one_smul])

theorem card_nonzero : (univ.filter fun a : Letter => ¬a = 0).card = 3 := by decide +kernel

/-- **The target of the extension.** `3A + sB = 3 (A(t) + s B₁(t))`. -/
theorem target_extend [Fintype C] [Fintype (extend C y)] (hC : Isotropic C)
    (hyy : Theory.HermitianCode.inner y y = 1)
    (hyC : ∀ x ∈ C, Theory.HermitianCode.inner y x = 0) (s t : ℝ) :
    target (extend C y) none s t = 3 * wEval C t + 3 * s * wOdd C y t := by
  classical
  rw [target]
  rw [Fintype.sum_equiv (extendEquiv C y) _
    (fun p : Letter × C => if p.1 = 0 then 3 * (-t ^ 2) ^ (weight p.2.val / 2)
      else s * (-t ^ 2) ^ (weight (y + p.1⁻¹ • p.2.val) / 2)) ?_]
  · rw [Fintype.sum_prod_type]
    have inner_sum : ∀ a : Letter, ∑ c : C, (if a = 0 then 3 * (-t ^ 2) ^ (weight c.val / 2)
        else s * (-t ^ 2) ^ (weight (y + a⁻¹ • c.val) / 2)) =
        if a = 0 then 3 * wEval C t else s * wOdd C y t := by
      intro a
      by_cases ha : a = 0
      · simp only [ha, if_true, wEval, mul_sum]
      · simp only [ha, if_false, wOdd, mul_sum]
        exact Fintype.sum_equiv (scaleEquiv C ha) _ _ (fun c => rfl)
    rw [Finset.sum_congr rfl fun a _ => inner_sum a, sum_ite, sum_const, sum_const,
      filter_eq' univ (0 : Letter), if_pos (mem_univ _), card_singleton,
      card_nonzero]
    simp only [one_smul, nsmul_eq_mul]
    push_cast
    ring
  · intro x
    have hx := x.property
    simp only [extendEquiv, Equiv.coe_fn_mk]
    rw [weight_option]
    by_cases ha : x.val none = 0
    · simp only [ha, if_true, zero_add, zero_smul, sub_zero]
    · simp only [ha, if_false]
      set a := x.val none
      set c := (fun i => x.val (some i)) - a • y
      have hxs : (fun i => x.val (some i)) = a • (y + a⁻¹ • c) := by
        simp [c, smul_add, smul_smul, ha]
      have hodd : weight (y + a⁻¹ • c) % 2 = 1 :=
        weight_odd_of_norm (inner_y_c hC hyy hyC (C.smul_mem a⁻¹ hx))
      rw [hxs, weight_smul ha]
      congr 2
      omega

end

end Bound27.Qubit
