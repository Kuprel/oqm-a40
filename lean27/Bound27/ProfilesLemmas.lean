import Bound27.ProfilesDefs

/-!
# Lemmas for the local coset profiles

* coefficient lists and `Profile.get`;
* the letter codes `0, 1, 2, 3` (addition is `xor`);
* cosets: translation and scaling do not change `cosetCount`;
* split weights for `markGroups`.
-/

namespace Bound27
open Theory.HermitianCode Finset

/-! ## Coefficient lists -/

theorem getD_padd : ∀ (p q : List ℕ) (t : ℕ), (padd p q).getD t 0 = p.getD t 0 + q.getD t 0
  | [], q, t => by simp only [padd, List.getD_nil, zero_add]
  | a :: p, [], t => by simp only [padd, List.getD_nil, add_zero]
  | a :: p, b :: q, 0 => by simp only [padd, List.getD_cons_zero]
  | a :: p, b :: q, t+1 => by simp only [padd, List.getD_cons_succ, getD_padd p q t]

theorem getD_shiftBy (n : ℕ) (p : List ℕ) (t : ℕ) :
    (shiftBy n p).getD t 0 = if n ≤ t then p.getD (t - n) 0 else 0 := by
  induction n generalizing t with
  | zero => simp [shiftBy]
  | succ n ih =>
    cases t with
    | zero => simp [shiftBy, List.replicate_succ]
    | succ t =>
      have := ih t
      simp only [shiftBy, List.replicate_succ, List.cons_append, List.getD_cons_succ] at this ⊢
      rw [this]
      by_cases h : n ≤ t
      · rw [if_pos h, if_pos (by omega)]; congr 1; omega
      · rw [if_neg h, if_neg (by omega)]

theorem getD_sumPolys (ps : List (List ℕ)) (t : ℕ) :
    (sumPolys ps).getD t 0 = (ps.map fun p => p.getD t 0).sum := by
  induction ps with
  | nil => simp [sumPolys]
  | cons p ps ih =>
    simp only [sumPolys, List.foldr_cons] at ih ⊢
    rw [getD_padd, ih, List.map_cons, List.sum_cons]

theorem getD_range_map {α : Type*} (n s : ℕ) (hs : s < n) (f : ℕ → α) (z : α) :
    ((List.range n).map f).getD s z = f s := by
  simp [List.getD_eq_getElem?_getD, hs]

/-! ## `Profile.get` -/

theorem Profile.get_nil (w : List ℕ) : Profile.get [] w = 0 := rfl

theorem Profile.get_cons (k : List ℕ) (c : ℕ) (P : Profile) (w : List ℕ) :
    Profile.get ((k, c) :: P) w = (if k = w then c else 0) + P.get w := by
  unfold Profile.get
  by_cases h : k = w
  · subst h; simp
  · simp [h]

theorem Profile.get_append (P Q : Profile) (w : List ℕ) :
    Profile.get (P ++ Q) w = P.get w + Q.get w := by
  unfold Profile.get
  rw [List.filter_append, List.map_append, List.sum_append]

theorem get_profOf (a : ℕ) (p : List ℕ) (b₀ a' b : ℕ) :
    (profOf a b₀ p).get [a', b] = if a' = a ∧ b₀ ≤ b then p.getD (b - b₀) 0 else 0 := by
  induction p generalizing b₀ with
  | nil => simp [profOf, Profile.get_nil]
  | cons c cs ih =>
    have key : (if a' = a ∧ b₀ ≤ b then (c :: cs).getD (b - b₀) 0 else 0) =
        (if [a, b₀] = [a', b] then c else 0) +
          (if a' = a ∧ b₀ + 1 ≤ b then cs.getD (b - (b₀ + 1)) 0 else 0) := by
      by_cases ha : a' = a
      · subst ha
        rcases Nat.lt_trichotomy b₀ b with hb | hb | hb
        · have : b - b₀ = (b - (b₀ + 1)) + 1 := by omega
          rw [this, List.getD_cons_succ]
          simp [show b₀ ≠ b by omega, show b₀ ≤ b by omega, show b₀ + 1 ≤ b by omega]
        · subst hb; simp
        · simp [show b₀ ≠ b by omega, show ¬ b₀ ≤ b by omega, show ¬ b₀ + 1 ≤ b by omega]
      · simp [ha, Ne.symm ha]
    rw [key]
    by_cases hc : c = 0
    · rw [profOf, if_pos hc, ih]; subst hc; simp
    · rw [profOf, if_neg hc, Profile.get_cons, ih]

theorem mem_dedupFirst {α : Type*} [DecidableEq α] {x : α} {l : List α} (h : x ∈ l) :
    x ∈ dedupFirst l := by
  suffices ∀ (l : List α) (acc : List α), x ∈ acc ∨ x ∈ l →
      x ∈ l.foldl (fun acc x => if x ∈ acc then acc else acc ++ [x]) acc from
    this l [] (Or.inr h)
  intro l
  induction l with
  | nil => intro acc h; simpa using h
  | cons y ys ih =>
    intro acc h
    rw [List.foldl_cons]
    apply ih
    rcases h with h | h
    · left; split_ifs <;> simp [h]
    · rcases List.mem_cons.mp h with h | h
      · left; subst h; split_ifs with hy
        · exact hy
        · simp
      · right; exact h

/-! ## Letter codes -/

/-- The letter with code `n` (`0, 1, 2, 3` for `0, 1, ω, ω²`). -/
def letterOf (n : ℕ) : Letter := if h : n < 4 then ofNat4 ⟨n, h⟩ else 0

theorem xor_lt_four {i j : ℕ} (hi : i < 4) (hj : j < 4) : i ^^^ j < 4 := by
  interval_cases i <;> interval_cases j <;> decide

theorem letterOf_xor {i j : ℕ} (hi : i < 4) (hj : j < 4) :
    letterOf (i ^^^ j) = letterOf i + letterOf j := by
  interval_cases i <;> interval_cases j <;> decide

theorem letterOf_sub {i j : ℕ} (hi : i < 4) (hj : j < 4) :
    letterOf i - letterOf j = letterOf (i ^^^ j) := by
  interval_cases i <;> interval_cases j <;> decide

theorem letterOf_eq_zero {i : ℕ} (hi : i < 4) : letterOf i = 0 ↔ i = 0 := by
  interval_cases i <;> decide

theorem letterOf_add_eq_zero {i d : ℕ} (hi : i < 4) (hd : d < 4) :
    letterOf i + letterOf d = 0 ↔ i = d := by
  interval_cases i <;> interval_cases d <;> decide

theorem exists_letterOf (a : Letter) : ∃ i < 4, letterOf i = a := by
  revert a; decide

theorem sum_letters {M : Type*} [AddCommMonoid M] (F : Letter → M) :
    ∑ a, F a = ((List.range 4).map fun x => F (letterOf x)).sum := by
  have hb : Function.Bijective ofNat4 := by decide
  rw [← hb.sum_comp, Fin.sum_univ_four]
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, add_assoc]
  rfl

theorem sub_eq_add' (a b : Letter) : a - b = a + b := by
  revert a b; decide

theorem eq_of_add_eq_zero' {a b : Letter} (h : a + b = 0) : a = b := by
  revert a b; decide

/-! ## Cosets -/

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem profile_smul {b : ℕ} (g : ι → Fin b) (y : ι → Letter) {c : Letter} (hc : c ≠ 0) :
    profile g (c • y) = profile g y := by
  funext i
  unfold profile wtOn
  congr 1
  refine Finset.filter_congr fun j _ => ?_
  simp [hc]

theorem cosetCount_smul (U : Code ι) {b : ℕ} (g : ι → Fin b) (v : ι → Letter)
    (w : Fin b → ℕ) {c : Letter} (hc : c ≠ 0) :
    cosetCount U g (c • v) w = cosetCount U g v w := by
  unfold cosetCount
  refine Finset.card_bij' (fun u _ => ⟨c⁻¹ • u.val, U.smul_mem _ u.2⟩)
    (fun u _ => ⟨c • u.val, U.smul_mem _ u.2⟩) ?_ ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    rw [← hu, ← profile_smul g _ hc, smul_add, smul_smul, mul_inv_cancel₀ hc, one_smul]
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    rw [← hu, ← smul_add, profile_smul g _ hc]
  · intro u _
    ext1; simp [smul_smul, mul_inv_cancel₀ hc]
  · intro u _
    ext1; simp [smul_smul, inv_mul_cancel₀ hc]

theorem cosetCount_add (U : Code ι) {b : ℕ} (g : ι → Fin b) (v : ι → Letter)
    (w : Fin b → ℕ) {u₀ : ι → Letter} (hu₀ : u₀ ∈ U) :
    cosetCount U g (v + u₀) w = cosetCount U g v w := by
  unfold cosetCount
  refine Finset.card_bij' (fun u _ => ⟨u₀ + u.val, U.add_mem hu₀ u.2⟩)
    (fun u _ => ⟨u.val - u₀, U.sub_mem u.2 hu₀⟩) ?_ ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    rw [← hu, add_assoc]
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    rw [← hu]; congr 1; abel
  · intro u _
    ext1; simp
  · intro u _
    ext1; simp

omit [DecidableEq ι] in
theorem Orth.smul {U : Code ι} {v : ι → Letter} (hv : Orth U v) (c : Letter) :
    Orth U (c • v) := by
  intro u hu
  rw [Theory.HermitianCode.inner_smul_right, hv u hu, mul_zero]

omit [DecidableEq ι] in
/-- Orthogonality to a span is orthogonality to its generators. -/
theorem orth_span {S : Set (ι → Letter)} {v : ι → Letter} (h : ∀ s ∈ S, inner s v = 0) :
    Orth (Submodule.span Letter S) v := by
  intro u hu
  induction hu using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp [Theory.HermitianCode.inner]
  | add x y _ _ hx hy => rw [Theory.HermitianCode.inner_add_left, hx, hy, add_zero]
  | smul a x _ hx => rw [Theory.HermitianCode.inner_smul_left, hx, mul_zero]

end

/-! ## Split weights for `markGroups` -/

theorem profile_markGroups_zero {n : ℕ} (mark : Bool) (y : Fin n → Letter) (h : 0 < n) :
    profile (markGroups n mark) y 0 = if mark ∧ y ⟨0, h⟩ ≠ 0 then 1 else 0 := by
  unfold profile wtOn group
  rw [Finset.filter_filter, Finset.card_filter, Finset.sum_eq_single ⟨0, h⟩]
  · simp [markGroups]
  · intro i _ hi
    rw [if_neg]
    simp only [markGroups]
    split_ifs with h2
    · exact absurd (Fin.ext h2.2) hi
    · simp
  · simp

theorem profile_markGroups_add {n : ℕ} (mark : Bool) (y : Fin n → Letter) :
    profile (markGroups n mark) y 0 + profile (markGroups n mark) y 1 =
      (Finset.univ.filter fun i => y i ≠ 0).card := by
  unfold profile wtOn group
  rw [Finset.filter_comm, Finset.filter_comm (p := fun i => markGroups n mark i = 1)]
  rw [← Finset.card_filter_add_card_filter_not (s := Finset.univ.filter fun i => y i ≠ 0)
    (fun i => markGroups n mark i = 0)]
  congr 2
  refine Finset.filter_congr fun i _ => ?_
  simp only [markGroups]
  split_ifs <;> decide

end Bound27
