import Bound27.TetradsD

/-!
# Paired systems of tetrads

A paired system of `k` pairs consists of `2k` distinct sites `a p, b p` with nonzero
letters `s p, t p`. The pair word `pw p` has these two letters, and every sum of two pair
words lies in the code. The system remembers a fixed word `x = pw i0 + pw i1`.
-/

namespace Bound27
open Theory.HermitianCode Finset
set_option linter.unusedSectionVars false

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {C : Code ι}

/-- The word with letters `s, t` at the sites `a, b`. -/
def pairWord (a b : ι) (s t : Letter) : ι → Letter := Pi.single a s + Pi.single b t

theorem pairWord_apply (a b : ι) (s t : Letter) (m : ι) :
    pairWord a b s t m = (if m = a then s else 0) + (if m = b then t else 0) := by
  simp [pairWord, Pi.single_apply]

theorem pairWord_comm (a b : ι) (s t : Letter) : pairWord a b s t = pairWord b a t s :=
  add_comm _ _

theorem inner_pairWord (a b : ι) (s t : Letter) (z : ι → Letter) :
    inner (pairWord a b s t) z = s^2 * z a + t^2 * z b := by
  rw [pairWord, hin_add_left, inner_single_left, inner_single_left]

/-- All sums of two members of a family lie in `C` once the sums with one member do. -/
theorem pair_sums {k : ℕ} (w : Fin k → ι → Letter) (r : Fin k) (h : ∀ j, w r + w j ∈ C)
    (i j : Fin k) : w i + w j ∈ C := by
  have := C.add_mem (h i) (h j)
  rwa [show w r + w i + (w r + w j) = (w r + w r) + (w i + w j) by abel, add_self_fun,
    zero_add] at this

def snoc' {α : Type*} {k : ℕ} (f : Fin k → α) (v : α) : Fin (k+1) → α :=
  fun i => if h : i.val < k then f ⟨i.val, h⟩ else v

@[simp] theorem snoc'_castSucc {α : Type*} {k : ℕ} (f : Fin k → α) (v : α) (p : Fin k) :
    snoc' f v p.castSucc = f p := by simp [snoc']

@[simp] theorem snoc'_last {α : Type*} {k : ℕ} (f : Fin k → α) (v : α) :
    snoc' f v (Fin.last k) = v := by simp [snoc']

structure PairSys (C : Code ι) (x : ι → Letter) (k : ℕ) where
  a : Fin k → ι
  b : Fin k → ι
  s : Fin k → Letter
  t : Fin k → Letter
  inj : Function.Injective (Sum.elim a b)
  s_ne : ∀ p, s p ≠ 0
  t_ne : ∀ p, t p ≠ 0
  i0 : Fin k
  i1 : Fin k
  i01 : i0 ≠ i1
  hx : x = pairWord (a i0) (b i0) (s i0) (t i0) + pairWord (a i1) (b i1) (s i1) (t i1)
  mem : ∀ p q, pairWord (a p) (b p) (s p) (t p) + pairWord (a q) (b q) (s q) (t q) ∈ C

namespace PairSys
variable {x : ι → Letter} {k : ℕ} (P : PairSys C x k)

def pw (p : Fin k) : ι → Letter := pairWord (P.a p) (P.b p) (P.s p) (P.t p)

theorem hx' : x = P.pw P.i0 + P.pw P.i1 := P.hx
theorem mem' (p q : Fin k) : P.pw p + P.pw q ∈ C := P.mem p q
theorem x_mem (P : PairSys C x k) : x ∈ C := P.hx' ▸ P.mem' _ _

theorem a_inj {p q : Fin k} : P.a p = P.a q ↔ p = q :=
  ⟨fun h => Sum.inl_injective (P.inj (show Sum.elim P.a P.b (.inl p) = Sum.elim P.a P.b (.inl q)
    from h)), fun h => h ▸ rfl⟩
theorem b_inj {p q : Fin k} : P.b p = P.b q ↔ p = q :=
  ⟨fun h => Sum.inr_injective (P.inj (show Sum.elim P.a P.b (.inr p) = Sum.elim P.a P.b (.inr q)
    from h)), fun h => h ▸ rfl⟩
theorem a_ne_b (p q : Fin k) : P.a p ≠ P.b q := fun h =>
  Sum.inl_ne_inr (P.inj (show Sum.elim P.a P.b (.inl p) = Sum.elim P.a P.b (.inr q) from h))
theorem b_ne_a (p q : Fin k) : P.b p ≠ P.a q := fun h => P.a_ne_b q p h.symm

theorem pw_apply (p : Fin k) (m : ι) :
    P.pw p m = (if m = P.a p then P.s p else 0) + (if m = P.b p then P.t p else 0) :=
  pairWord_apply _ _ _ _ _

theorem pw_a (p q : Fin k) : P.pw p (P.a q) = if q = p then P.s p else 0 := by
  rw [pw_apply]
  by_cases h : q = p
  · subst h; simp [P.a_ne_b]
  · simp [h, P.a_inj, P.a_ne_b]

theorem pw_b (p q : Fin k) : P.pw p (P.b q) = if q = p then P.t p else 0 := by
  rw [pw_apply]
  by_cases h : q = p
  · subst h; simp [P.b_ne_a]
  · simp [h, P.b_inj, P.b_ne_a]

theorem inner_pw (p : Fin k) (z : ι → Letter) :
    inner (P.pw p) z = (P.s p)^2 * z (P.a p) + (P.t p)^2 * z (P.b p) :=
  inner_pairWord _ _ _ _ _

theorem pw2_ne {p q : Fin k} (hpq : p ≠ q) {m : ι} :
    (P.pw p + P.pw q) m ≠ 0 ↔ (m = P.a p ∨ m = P.b p ∨ m = P.a q ∨ m = P.b q) := by
  rw [Pi.add_apply, pw_apply, pw_apply]
  by_cases h1 : m = P.a p
  · subst h1; simp [P.a_ne_b, P.a_inj, hpq, P.s_ne]
  by_cases h2 : m = P.b p
  · subst h2; simp [P.b_ne_a, P.b_inj, hpq, P.t_ne]
  by_cases h3 : m = P.a q
  · subst h3; simp [P.a_ne_b, P.a_inj, Ne.symm hpq, P.s_ne]
  by_cases h4 : m = P.b q
  · subst h4; simp [P.b_ne_a, P.b_inj, Ne.symm hpq, P.t_ne]
  simp [h1, h2, h3, h4]

theorem card4 {p q : Fin k} (hpq : p ≠ q) :
    ({P.a p, P.b p, P.a q, P.b q} : Finset ι).card = 4 := by
  rw [card_insert_of_notMem, card_insert_of_notMem, card_pair (P.a_ne_b q q)]
  · simp [P.b_inj, P.b_ne_a, hpq]
  · simp [P.a_inj, P.a_ne_b, hpq]

theorem weight_pw2 {p q : Fin k} (hpq : p ≠ q) : weight (P.pw p + P.pw q) = 4 := by
  rw [weight_eq, ← P.card4 hpq]
  congr 1
  ext m
  rw [mem_supp, P.pw2_ne hpq]
  simp

/-- The pairs where a fixed flag is set exchange their two sites. -/
def swap (f : Fin k → Bool) : PairSys C x k where
  a p := if f p then P.b p else P.a p
  b p := if f p then P.a p else P.b p
  s p := if f p then P.t p else P.s p
  t p := if f p then P.s p else P.t p
  inj := by
    let σ : Fin k ⊕ Fin k → Fin k ⊕ Fin k :=
      fun v => Sum.elim (fun p => if f p then .inr p else .inl p)
        (fun p => if f p then .inl p else .inr p) v
    have hσ : Function.Involutive σ := by
      rintro (p | p) <;> cases hp : f p <;> simp [σ, hp]
    have heq : Sum.elim (fun p => if f p then P.b p else P.a p)
        (fun p => if f p then P.a p else P.b p) = Sum.elim P.a P.b ∘ σ := by
      funext v; rcases v with p | p <;> cases hp : f p <;> simp [σ, hp]
    rw [heq]
    exact P.inj.comp hσ.injective
  s_ne p := by split_ifs; exacts [P.t_ne p, P.s_ne p]
  t_ne p := by split_ifs; exacts [P.s_ne p, P.t_ne p]
  i0 := P.i0
  i1 := P.i1
  i01 := P.i01
  hx := by
    refine P.hx.trans ?_
    congr 1 <;> split_ifs <;> first | rfl | exact pairWord_comm _ _ _ _
  mem p q := by
    have := P.mem p q
    convert this using 2 <;> split_ifs <;> first | rfl | exact (pairWord_comm _ _ _ _).symm

theorem swap_pw (f : Fin k → Bool) (p : Fin k) : (P.swap f).pw p = P.pw p := by
  simp only [pw, swap]
  split_ifs
  · exact (pairWord_comm _ _ _ _).symm
  · rfl

/-- Adjoin a new pair `o1, o2`. -/
def extend (o1 o2 : ι) (α β : Letter) (hα : α ≠ 0) (hβ : β ≠ 0) (ho : o1 ≠ o2)
    (h1 : ∀ q, P.a q ≠ o1 ∧ P.b q ≠ o1) (h2 : ∀ q, P.a q ≠ o2 ∧ P.b q ≠ o2)
    (hmem : ∀ q, P.pw q + pairWord o1 o2 α β ∈ C) : PairSys C x (k+1) where
  a := snoc' P.a o1
  b := snoc' P.b o2
  s := snoc' P.s α
  t := snoc' P.t β
  inj := by
    apply Function.Injective.sumElim
    · intro i j hij
      rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl <;>
        rcases Fin.eq_castSucc_or_eq_last j with ⟨j, rfl⟩ | rfl <;>
        simp only [snoc'_castSucc, snoc'_last] at hij
      · rw [P.a_inj.mp hij]
      · exact absurd hij (h1 i).1
      · exact absurd hij.symm (h1 j).1
      · rfl
    · intro i j hij
      rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl <;>
        rcases Fin.eq_castSucc_or_eq_last j with ⟨j, rfl⟩ | rfl <;>
        simp only [snoc'_castSucc, snoc'_last] at hij
      · rw [P.b_inj.mp hij]
      · exact absurd hij (h2 i).2
      · exact absurd hij.symm (h2 j).2
      · rfl
    · intro i j
      rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl <;>
        rcases Fin.eq_castSucc_or_eq_last j with ⟨j, rfl⟩ | rfl <;>
        simp only [snoc'_castSucc, snoc'_last]
      · exact P.a_ne_b i j
      · exact (h2 i).1
      · exact fun h => (h1 j).2 h.symm
      · exact ho
  s_ne i := by
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl <;> simp [P.s_ne, hα]
  t_ne i := by
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl <;> simp [P.t_ne, hβ]
  i0 := P.i0.castSucc
  i1 := P.i1.castSucc
  i01 := fun h => P.i01 (Fin.castSucc_injective _ h)
  hx := by simp only [snoc'_castSucc]; exact P.hx
  mem i j := by
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl <;>
      rcases Fin.eq_castSucc_or_eq_last j with ⟨j, rfl⟩ | rfl <;>
      simp only [snoc'_castSucc, snoc'_last]
    · exact P.mem i j
    · exact hmem i
    · rw [add_comm]; exact hmem j
    · rw [add_self_fun]; exact C.zero_mem

/-- At most `card ι / 2` pairs. -/
theorem two_k_le (P : PairSys C x k) : 2 * k ≤ Fintype.card ι := by
  have := Fintype.card_le_of_injective _ P.inj
  simp only [Fintype.card_sum, Fintype.card_fin] at this
  omega

end PairSys

/-- A weight-four word gives a system of two pairs. -/
theorem PairSys.base {x : ι → Letter} (hx : x ∈ C) (wx : weight x = 4) :
    Nonempty (PairSys C x 2) := by
  rw [weight_eq] at wx
  obtain ⟨m1, T, hm1, hT, hTc⟩ := card_eq_succ.mp wx
  obtain ⟨m2, m3, m4, h23, h24, h34, rfl⟩ := card_eq_three.mp hTc
  simp only [mem_insert, mem_singleton, not_or] at hm1
  obtain ⟨h12, h13, h14⟩ := hm1
  have hin : ∀ m, m ∈ supp x ↔ m = m1 ∨ m = m2 ∨ m = m3 ∨ m = m4 := by
    intro m; rw [← hT]; simp
  have hne : ∀ m, m = m1 ∨ m = m2 ∨ m = m3 ∨ m = m4 → x m ≠ 0 := fun m hm =>
    mem_supp.mp ((hin m).mpr hm)
  have hxeq : x = pairWord m1 m2 (x m1) (x m2) + pairWord m3 m4 (x m3) (x m4) := by
    funext m
    simp only [Pi.add_apply, pairWord_apply]
    by_cases e1 : m = m1
    · subst e1; simp [h12, h13, h14]
    by_cases e2 : m = m2
    · subst e2; simp [e1, h23, h24]
    by_cases e3 : m = m3
    · subst e3; simp [e1, e2, h34]
    by_cases e4 : m = m4
    · subst e4; simp [e1, e2, e3]
    simp only [e1, e2, e3, e4, if_false, add_zero]
    by_contra h
    rcases (hin m).mp (mem_supp.mpr h) with h' | h' | h' | h' <;> contradiction
  refine ⟨{
    a := ![m1, m3]
    b := ![m2, m4]
    s := ![x m1, x m3]
    t := ![x m2, x m4]
    inj := ?_
    s_ne := ?_
    t_ne := ?_
    i0 := 0
    i1 := 1
    i01 := by decide
    hx := by simpa using hxeq
    mem := ?_ }⟩
  · have d := And.intro h12 (And.intro h13 (And.intro h14 (And.intro h23 (And.intro h24 h34))))
    apply Function.Injective.sumElim
    · intro i j h; fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> simp [h] at d
    · intro i j h; fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> simp [h] at d
    · intro i j h; fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> simp [h] at d
  · intro p; fin_cases p <;> simp [hne]
  · intro p; fin_cases p <;> simp [hne]
  · intro p q
    have hx' : pairWord m1 m2 (x m1) (x m2) + pairWord m3 m4 (x m3) (x m4) ∈ C := hxeq ▸ hx
    fin_cases p <;> fin_cases q <;> simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
      Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, add_self_fun]
    · exact C.zero_mem
    · exact hx'
    · rw [add_comm]; exact hx'
    · exact C.zero_mem

end

end Bound27
