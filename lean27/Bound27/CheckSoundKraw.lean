import Bound27.Basic

/-!
# Arithmetic facts for the soundness of the checker

Krawtchouk numbers as coefficients and their size, the vanishing of the top
interpolation weight for odd `N`, the size of an interpolated moment, one
step of the Kronecker substitution, and bit extraction from a packed natural.
-/

namespace Bound27.Check
open Theory.HermitianCode Finset Polynomial

/-! ## Krawtchouk numbers -/

theorem coeff_one_add_C_mul_X_pow (a : ℤ) (m b : ℕ) :
    ((1 + C a * X) ^ m : ℤ[X]).coeff b = a ^ b * (m.choose b : ℤ) := by
  rw [add_comm, add_pow, finsetSum_coeff]
  have h : ∀ k ∈ range (m+1), ((C a * X) ^ k * 1 ^ (m - k) * (m.choose k : ℤ[X])).coeff b =
      if b = k then a ^ k * (m.choose k : ℤ) else 0 := by
    intro k _
    rw [show (C a * X) ^ k * 1 ^ (m - k) * (m.choose k : ℤ[X]) =
        C (a ^ k * (m.choose k : ℤ)) * X ^ k by
      rw [C_mul, C_pow, map_natCast]; ring]
    exact coeff_C_mul_X_pow _ _ _
  rw [sum_congr rfl h, sum_ite_eq]
  split_ifs with hb
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (by simp at hb; omega)]; simp

/-- The coefficient of `z^j` in `(1-z)^u (1+cz)^(n-u)`. -/
theorem coeff_kpoly (c : ℤ) (n u j : ℕ) :
    ((1 + C (-1) * X) ^ u * (1 + C c * X) ^ (n - u) : ℤ[X]).coeff j =
      ∑ a ∈ range (j+1), (-1) ^ a * c ^ (j - a) * ((u.choose a : ℤ) * (n - u).choose (j - a)) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun a _ => ?_
  simp only [coeff_one_add_C_mul_X_pow]
  ring

theorem kraw4_eq_coeff (n u j : ℕ) :
    kraw4 n u j = ((1 + C (-1) * X) ^ u * (1 + C 3 * X) ^ (n - u) : ℤ[X]).coeff j := by
  rw [coeff_kpoly]; rfl

theorem kraw_eq_coeff (n u j : ℕ) :
    kraw n u j = ((1 + C (-1) * X) ^ u * (1 + C 1 * X) ^ (n - u) : ℤ[X]).coeff j := by
  rw [coeff_kpoly]
  unfold kraw
  refine sum_congr rfl fun a _ => ?_
  ring

theorem choose_mul_pow_le (m b c : ℕ) : m.choose b * c ^ b ≤ (c + 1) ^ m := by
  rcases le_or_gt b m with h | h
  · rw [add_pow]
    simp only [one_pow, mul_one]
    calc m.choose b * c ^ b = c ^ b * m.choose b := mul_comm _ _
      _ ≤ ∑ k ∈ range (m+1), c ^ k * m.choose k :=
        single_le_sum (f := fun k => c ^ k * m.choose k) (fun _ _ => Nat.zero_le _)
          (mem_range.2 (by omega))
  · rw [Nat.choose_eq_zero_of_lt h]; simp

theorem sum_choose_le (u j : ℕ) : ∑ a ∈ range (j+1), u.choose a ≤ 2 ^ u := by
  calc ∑ a ∈ range (j+1), u.choose a ≤ ∑ a ∈ range (u + 1 + j), u.choose a :=
        sum_le_sum_of_subset (range_subset_range.2 (by omega))
    _ = 2 ^ u := by
        rw [sum_range_add, Nat.sum_range_choose,
          sum_eq_zero (fun x _ => Nat.choose_eq_zero_of_lt (by omega)), add_zero]

theorem abs_kgen_le (c n u j : ℕ) :
    |∑ a ∈ range (j+1), (-1 : ℤ) ^ a * (c : ℤ) ^ (j - a) * ((u.choose a : ℤ) * (n - u).choose (j - a))|
      ≤ 2 ^ u * (c + 1) ^ (n - u) := by
  calc _ ≤ ∑ a ∈ range (j+1),
        |(-1 : ℤ) ^ a * (c : ℤ) ^ (j - a) * ((u.choose a : ℤ) * (n - u).choose (j - a))| :=
        abs_sum_le_sum_abs _ _
    _ = ∑ a ∈ range (j+1), ((u.choose a * ((n - u).choose (j - a) * c ^ (j - a)) : ℕ) : ℤ) := by
        refine sum_congr rfl fun a _ => ?_
        rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_pow]
        simp only [abs_neg, abs_one, one_pow, Nat.abs_cast]
        push_cast; ring
    _ ≤ ∑ a ∈ range (j+1), ((u.choose a * (c + 1) ^ (n - u) : ℕ) : ℤ) := by
        refine sum_le_sum fun a _ => ?_
        exact_mod_cast Nat.mul_le_mul_left _ (choose_mul_pow_le _ _ _)
    _ = (((∑ a ∈ range (j+1), u.choose a) * (c + 1) ^ (n - u) : ℕ) : ℤ) := by
        rw [sum_mul]; push_cast; rfl
    _ ≤ 2 ^ u * (c + 1) ^ (n - u) := by
        have := Nat.mul_le_mul_right ((c + 1) ^ (n - u)) (sum_choose_le u j)
        exact_mod_cast this

theorem abs_kraw4_le {n u : ℕ} (hu : u ≤ n) (j : ℕ) : |kraw4 n u j| ≤ 4 ^ n := by
  have h := abs_kgen_le 3 n u j
  have e : kraw4 n u j = ∑ a ∈ range (j+1),
      (-1 : ℤ) ^ a * ((3 : ℕ) : ℤ) ^ (j - a) * ((u.choose a : ℤ) * (n - u).choose (j - a)) := rfl
  rw [e]
  refine h.trans ?_
  have h1 : (2 : ℤ) ^ u ≤ 4 ^ u := pow_le_pow_left₀ (by norm_num) (by norm_num) u
  calc (2 : ℤ) ^ u * (((3 : ℕ) : ℤ) + 1) ^ (n - u) = 2 ^ u * 4 ^ (n - u) := by norm_num
    _ ≤ 4 ^ u * 4 ^ (n - u) := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = 4 ^ n := by rw [← pow_add]; congr 1; omega

theorem abs_kraw_le {n u : ℕ} (hu : u ≤ n) (j : ℕ) : |kraw n u j| ≤ 2 ^ n := by
  have h := abs_kgen_le 1 n u j
  have e : kraw n u j = ∑ a ∈ range (j+1),
      (-1 : ℤ) ^ a * ((1 : ℕ) : ℤ) ^ (j - a) * ((u.choose a : ℤ) * (n - u).choose (j - a)) := by
    unfold kraw; refine sum_congr rfl fun a _ => ?_; simp
  rw [e]
  refine h.trans (le_of_eq ?_)
  norm_num; rw [← pow_add]; congr 1; omega

/-! ## Interpolation weights -/

/-- With vanishing odd moments, the weight at the node `m + 1` of the nodes
`-m, …, m + 1` is zero. -/
theorem top_weight_zero (m : ℕ) (α V : ℕ → ℤ)
    (hV : ∀ d ≤ 2*m+1, ∑ e ∈ range (2*m+2), α e * ((e : ℤ) - m) ^ d = V d)
    (hodd : ∀ d, d % 2 = 1 → V d = 0) : α (2*m+1) = 0 := by
  set R : ℤ[X] := ∏ i ∈ range m, (X - C (((i : ℤ) + 1) ^ 2)) with hR
  have hdeg : R.natDegree < m + 1 := by
    have := natDegree_prod_le (range m) (fun i : ℕ => (X - C (((i : ℤ) + 1) ^ 2) : ℤ[X]))
    rw [← hR] at this
    simp only [natDegree_X_sub_C, sum_const, card_range, smul_eq_mul, mul_one] at this
    omega
  have hev : ∀ z : ℤ, z * R.eval (z ^ 2) = ∑ j ∈ range (m+1), R.coeff j * z ^ (2*j+1) := by
    intro z
    rw [eval_eq_sum_range' hdeg, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    ring
  have hprod : ∀ z : ℤ, R.eval (z ^ 2) = ∏ i ∈ range m, (z ^ 2 - ((i : ℤ) + 1) ^ 2) := by
    intro z; rw [hR, eval_prod]; simp
  have key : ∑ e ∈ range (2*m+2), α e * (((e : ℤ) - m) * R.eval (((e : ℤ) - m) ^ 2)) = 0 := by
    simp_rw [hev, mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun j hj => ?_
    rw [mem_range] at hj
    have : ∑ e ∈ range (2*m+2), α e * (R.coeff j * ((e : ℤ) - m) ^ (2*j+1)) =
        R.coeff j * ∑ e ∈ range (2*m+2), α e * ((e : ℤ) - m) ^ (2*j+1) := by
      rw [mul_sum]; refine sum_congr rfl fun e _ => ?_; ring
    rw [this, hV _ (by omega), hodd _ (by omega), mul_zero]
  have hz : ∀ e < 2*m+1, ((e : ℤ) - m) * R.eval (((e : ℤ) - m) ^ 2) = 0 := by
    intro e he
    rw [hprod]
    rcases lt_trichotomy e m with h | h | h
    · apply mul_eq_zero_of_right
      apply prod_eq_zero (i := m - e - 1) (mem_range.2 (by omega))
      have : ((m - e - 1 : ℕ) : ℤ) + 1 = m - e := by push_cast [Nat.sub_sub, Nat.cast_sub (by omega : e + 1 ≤ m)]; ring
      rw [this]; ring
    · subst h; simp
    · apply mul_eq_zero_of_right
      apply prod_eq_zero (i := e - m - 1) (mem_range.2 (by omega))
      have : ((e - m - 1 : ℕ) : ℤ) + 1 = e - m := by push_cast [Nat.sub_sub, Nat.cast_sub (by omega : m + 1 ≤ e)]; ring
      rw [this]; ring
  rw [sum_range_succ, sum_eq_zero (fun e he => by rw [hz e (mem_range.1 he), mul_zero]),
    zero_add, hprod] at key
  have hpos : 0 < (((2*m+1 : ℕ) : ℤ) - m) * ∏ i ∈ range m,
      ((((2*m+1 : ℕ) : ℤ) - m) ^ 2 - ((i : ℤ) + 1) ^ 2) := by
    apply mul_pos (by push_cast; omega)
    apply prod_pos
    intro i hi
    rw [mem_range] at hi
    have hi' : (i : ℤ) + 1 ≤ m := by exact_mod_cast hi
    push_cast
    nlinarith
  rcases mul_eq_zero.1 key with h | h
  · exact h
  · exact absurd h (ne_of_gt hpos)

/-- An interpolated moment is bounded by the absolute weights, when the top
weight vanishes for odd `N`. -/
theorem interp_bound (N d : ℕ) (hN : 2 ≤ N) (hd : d ≤ N) (α : ℕ → ℤ)
    (htop : N % 2 = 1 → α N = 0) :
    |∑ e ∈ range (N+1), α e * ((e : ℤ) - ((N/2 : ℕ) : ℤ)) ^ d|
      ≤ (∑ e ∈ range (N+1), |α e|) * ((N/2 : ℕ) : ℤ) ^ N := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun e he => ?_
  rw [mem_range] at he
  rw [abs_mul, abs_pow]
  by_cases h0 : α e = 0
  · simp [h0]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hN2 : (1 : ℤ) ≤ ((N/2 : ℕ) : ℤ) := by
    have : 1 ≤ N/2 := by omega
    exact_mod_cast this
  have he' : e ≤ 2 * (N/2) := by
    by_cases hp : N % 2 = 1
    · have : e ≠ N := fun h => h0 (h ▸ htop hp)
      omega
    · omega
  have hz : |(e : ℤ) - ((N/2 : ℕ) : ℤ)| ≤ ((N/2 : ℕ) : ℤ) := by
    rw [abs_le]; constructor <;> omega
  calc |(e : ℤ) - ((N/2 : ℕ) : ℤ)| ^ d ≤ ((N/2 : ℕ) : ℤ) ^ d :=
        pow_le_pow_left₀ (abs_nonneg _) hz d
    _ ≤ ((N/2 : ℕ) : ℤ) ^ N := pow_le_pow_right₀ hN2 hd

/-! ## Kronecker substitution -/

theorem kron_step {α : Type*} [CommRing α] (X : α) (S T G : ℕ) (hT : 0 < T) (a b : ℕ → α) :
    (∑ t ∈ range T, a t * X ^ (S * t)) * (∑ c ∈ range G, b c * X ^ (S * T * c)) =
      ∑ col ∈ range (T * G), a (col % T) * b (col / T) * X ^ (S * col) := by
  induction G with
  | zero => simp
  | succ G ih =>
    rw [sum_range_succ, mul_add, ih, Nat.mul_succ, sum_range_add, sum_mul]
    congr 1
    refine sum_congr rfl fun t ht => ?_
    rw [mem_range] at ht
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ht, Nat.mul_add_div hT, Nat.div_eq_of_lt ht, add_zero,
      mul_add, pow_add]
    ring

/-! ## Bits of a packed natural -/

theorem testBit_top {B e : ℕ} (hB : 0 < B) (he : e < 2 ^ B) :
    e.testBit (B - 1) = decide (2 ^ (B - 1) ≤ e) := by
  have hB' : 2 ^ B = 2 * 2 ^ (B - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hpos : 0 < 2 ^ (B - 1) := by positivity
  have hdecomp : e = 2 ^ (B - 1) * (e / 2 ^ (B - 1)) + e % 2 ^ (B - 1) := (Nat.div_add_mod _ _).symm
  rw [hdecomp, Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ hpos), if_neg (lt_irrefl _), Nat.sub_self,
    Nat.testBit_zero]
  have hq : e / 2 ^ (B - 1) < 2 := by
    rw [Nat.div_lt_iff_lt_mul hpos]; omega
  have : 2 ^ (B - 1) ≤ e ↔ 1 ≤ e / 2 ^ (B - 1) := by
    rw [Nat.le_div_iff_mul_le hpos]; simp
  rw [← hdecomp]
  by_cases h : 2 ^ (B - 1) ≤ e
  · have h1 : e / 2 ^ (B - 1) = 1 := by have := this.1 h; omega
    simp [h1, h]
  · have h1 : e / 2 ^ (B - 1) = 0 := by
      have : ¬ 1 ≤ e / 2 ^ (B - 1) := fun h' => h (this.2 h')
      exact Nat.lt_one_iff.mp (not_le.mp this)
    simp [h1, h]

theorem testBit_pack (B : ℕ) (hB : 0 < B) :
    ∀ (G : ℕ) (e : ℕ → ℕ), (∀ c < G, e c < 2 ^ B) → ∀ col < G,
      (∑ c ∈ range G, e c * 2 ^ (B * c)).testBit (B * col + (B - 1)) = decide (2 ^ (B - 1) ≤ e col) := by
  intro G
  induction G with
  | zero => intro e _ col h; omega
  | succ G ih =>
    intro e he col hcol
    have hsplit : ∑ c ∈ range (G+1), e c * 2 ^ (B * c) =
        2 ^ B * (∑ c ∈ range G, e (c+1) * 2 ^ (B * c)) + e 0 := by
      rw [sum_range_succ', mul_sum]
      congr 1
      · refine sum_congr rfl fun c _ => ?_
        rw [Nat.mul_succ, pow_add]; ring
      · simp
    rw [hsplit, Nat.testBit_two_pow_mul_add _ (he 0 (by omega))]
    rcases col with _ | col
    · rw [if_pos (by omega)]
      simpa using testBit_top hB (he 0 (by omega))
    · rw [if_neg (by rw [Nat.mul_succ]; omega)]
      have : B * (col + 1) + (B - 1) - B = B * col + (B - 1) := by rw [Nat.mul_succ]; omega
      rw [this]
      exact ih (fun c => e (c+1)) (fun c hc => he (c+1) (by omega)) col (by omega)

end Bound27.Check
