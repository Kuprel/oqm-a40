import Bound27.TreeAux6

/-!
# Helpers for `Tree.lean`: lists

Generic facts about lists used with the enumerations of `Tree.lean`: positions in a list
zipped with running sums (`mem_zip_scanl`), zipped checks (`exists_of_zip_all`), counts
of nonzero entries (`countP_eq_card`), and combinations of rows of codes (`foldl_xor_lt'`).
-/

namespace Bound27
open Theory.HermitianCode Check Design DesignAux

namespace TreeAux

/-- An entry of a list zipped with the running sums of a weight. -/
theorem mem_zip_scanl {α β : Type*} (g : α → β) (f : α → ℕ) :
    ∀ (L : List α) (a : ℕ) (q : β × ℕ),
      q ∈ (L.map g).zip ((L.map f).scanl (· + ·) a) ↔
        ∃ L₁ x L₂, L = L₁ ++ x :: L₂ ∧ q = (g x, a + (L₁.map f).sum)
  | [], a, q => by
    simp only [List.map_nil, List.scanl_nil, List.zip_nil_left, List.not_mem_nil, false_iff]
    rintro ⟨L₁, x, L₂, h, -⟩
    cases L₁ <;> simp at h
  | y :: L, a, q => by
    rw [List.map_cons, List.map_cons, List.scanl_cons, List.zip_cons_cons, List.mem_cons,
      mem_zip_scanl g f L (a + f y) q]
    constructor
    · rintro (rfl | ⟨L₁, x, L₂, rfl, rfl⟩)
      · exact ⟨[], y, L, rfl, by simp⟩
      · refine ⟨y :: L₁, x, L₂, rfl, ?_⟩
        simp only [List.map_cons, List.sum_cons, Prod.mk.injEq, true_and]
        omega
    · rintro ⟨L₁, x, L₂, h, rfl⟩
      cases L₁ with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        left
        simp
      | cons w L₁ =>
        simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        right
        refine ⟨L₁, x, L₂, rfl, ?_⟩
        simp only [List.map_cons, List.sum_cons, Prod.mk.injEq, true_and]
        omega

/-- A check on a list zipped with a list of the same length. -/
theorem exists_of_zip_all {α β : Type*} {p : α × β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, l₁.length = l₂.length → (∀ q ∈ l₁.zip l₂, p q) →
      ∀ a ∈ l₁, ∃ b ∈ l₂, p (a, b)
  | [], _, _, _, a, ha => by simp at ha
  | _ :: _, [], hl, _, _, _ => by simp at hl
  | x :: l₁, y :: l₂, hl, h, a, ha => by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨y, List.mem_cons_self, h _ List.mem_cons_self⟩
    · obtain ⟨b, hb, hp⟩ := exists_of_zip_all (by simpa using hl)
        (fun q hq => h q (List.mem_cons_of_mem _ hq)) a ha
      exact ⟨b, List.mem_cons_of_mem _ hb, hp⟩

/-- The number of nonzero entries of a list, as the number of their positions. -/
theorem countP_eq_card : ∀ (l : List ℕ) (off : ℕ) (S : Finset ℕ),
    (∀ j < l.length, (off + j ∈ S ↔ l.getD j 0 ≠ 0)) →
    l.countP (· != 0) = (S.filter fun j => off ≤ j ∧ j < off + l.length).card
  | [], off, S, _ => by
    simp only [List.countP_nil, List.length_nil, add_zero]
    symm
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ h
    omega
  | a :: l, off, S, h => by
    have ih := countP_eq_card l (off + 1) S (fun j hj => by
      have := h (j + 1) (by simp; omega)
      rwa [show off + (j + 1) = off + 1 + j by omega, List.getD_cons_succ] at this)
    have h0 := h 0 (by simp)
    simp only [add_zero, List.getD_cons_zero] at h0
    rw [List.countP_cons, ih, List.length_cons]
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := S.filter fun j => off ≤ j ∧ j < off + (l.length + 1)) (fun j => j = off)
    have e1 : (S.filter fun j => off ≤ j ∧ j < off + (l.length + 1)).filter (fun j => j = off) =
        S.filter (fun j => j = off) := by
      rw [Finset.filter_filter]
      apply Finset.filter_congr
      intro j _
      omega
    have e2 : (S.filter fun j => off ≤ j ∧ j < off + (l.length + 1)).filter (fun j => ¬ j = off) =
        S.filter (fun j => off + 1 ≤ j ∧ j < off + 1 + l.length) := by
      rw [Finset.filter_filter]
      apply Finset.filter_congr
      intro j _
      omega
    rw [e1, e2] at hsplit
    rw [← hsplit]
    have e3 : (S.filter fun j => j = off).card = if a != 0 then 1 else 0 := by
      by_cases ha : a = 0
      · have : off ∉ S := fun h' => h0.mp h' ha
        simp only [ha, bne_self_eq_false, Bool.false_eq_true, if_false]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro j hj hjo
        subst hjo
        exact this hj
      · have : off ∈ S := h0.mpr ha
        rw [Finset.filter_eq' S off, if_pos this, Finset.card_singleton]
        simp [ha]
    rw [e3]
    omega

/-- A combination of codes is a code. -/
theorem foldl_xor_lt' {α : Type*} (f : α → ℕ) (l : List α) (hl : ∀ a ∈ l, f a < 4) (s : ℕ)
    (hs : s < 4) : l.foldl (fun acc a => acc ^^^ f a) s < 4 := by
  induction l generalizing s with
  | nil => exact hs
  | cons p l ih =>
    rw [List.foldl_cons]
    exact ih (fun q hq => hl q (List.mem_cons_of_mem _ hq)) _
      (Nat.xor_lt_two_pow (n := 2) hs (hl p List.mem_cons_self))

theorem lin_lt (n : ℕ) (cs : List ℕ) (rows : List (List ℕ)) (hc : ∀ c ∈ cs, c < 4)
    (hr : ∀ r ∈ rows, ∀ a ∈ r, a < 4) :
    ∀ a ∈ (List.range n).map (fun j =>
      (cs.zip rows).foldl (fun acc q => acc ^^^ mul4 q.1 (q.2.getD j 0)) 0), a < 4 := by
  intro a ha
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp ha
  refine foldl_xor_lt' (fun q : ℕ × List ℕ => mul4 q.1 (q.2.getD j 0)) _ (fun q hq => ?_) 0
    (by norm_num)
  have h1 := hc _ (List.of_mem_zip hq).1
  have h2 : q.2.getD j 0 < 4 := by
    rw [List.getD_eq_getElem?_getD]
    cases h : q.2[j]? with
    | none => simp
    | some b => exact hr _ (List.of_mem_zip hq).2 b (List.mem_of_getElem? h)
  exact mul4_lt h1 h2

theorem length_flatMap_replicate (hs : List ℕ) (f : ℕ → ℕ) :
    (hs.flatMap fun h => List.replicate (f h) h).length = (hs.map f).sum := by
  induction hs with
  | nil => rfl
  | cons h hs ih => simp [List.flatMap_cons, ih]

theorem sum_flatMap_replicate (hs : List ℕ) (f : ℕ → ℕ) :
    (hs.flatMap fun h => List.replicate (f h) h).sum = (hs.map fun h => f h * h).sum := by
  induction hs with
  | nil => rfl
  | cons h hs ih => simp [List.flatMap_cons, ih, List.sum_replicate]

end TreeAux

end Bound27
