import Bound27.SixWords
import Bound27.TreeAux1

/-!
# Helpers for `Tree.lean`: the standard rows and normal forms of the blocks

* `spanV_blockRows`: the rows `blockRows t` span the code of the block;
* `rep_facts`: each normal form `rep t h` has `t.size` codes, exactly `h` of them nonzero.
-/

namespace Bound27
open Theory.HermitianCode Check Design DesignAux

namespace TreeAux
set_option linter.unusedSectionVars false

theorem hits_d6 (k : ℕ) : hits (.d (k + 6)) = [] := by
  simp [hits]

theorem hits_nodup : ∀ t : BlockType, (hits t).Nodup := by
  intro t
  rcases t with k | _ | _
  · match k with
    | 0 | 1 | 2 | 3 | 4 | 5 => decide
    | k + 6 => rw [hits_d6]; exact List.nodup_nil
  · decide
  · decide

theorem rep_facts : ∀ t : BlockType, ∀ h ∈ hits t, (rep t h).length = t.size ∧
    (∀ a ∈ rep t h, a < 4) ∧
    (Finset.univ.filter fun j : Fin t.size => (rep t h).getD j 0 ≠ 0).card = h := by
  intro t h hh
  rcases t with k | _ | _
  · rcases k with _ | _ | _ | _ | _ | _ | k
    · simp [hits] at hh
    · simp [hits] at hh
    · simp only [hits, List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl <;> decide
    · simp only [hits, List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl <;> decide
    · simp only [hits, List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl <;> decide
    · simp only [hits, List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl <;> decide
    · rw [hits_d6] at hh; simp at hh
  · simp only [hits, List.mem_cons, List.not_mem_nil, or_false] at hh
    subst hh; decide
  · simp only [hits, List.mem_cons, List.not_mem_nil, or_false] at hh
    subst hh; decide

theorem blockRows_facts : ∀ t : BlockType, ∀ r ∈ blockRows t, r.length = t.size ∧
    ∀ a ∈ r, a < 4 := by
  intro t r hr
  rcases t with k | _ | _
  · simp only [blockRows, List.mem_map, List.mem_range] at hr
    obtain ⟨j, -, rfl⟩ := hr
    refine ⟨by simp [BlockType.size], ?_⟩
    intro a ha
    simp only [List.mem_map, List.mem_range] at ha
    obtain ⟨i, -, rfl⟩ := ha
    split_ifs <;> norm_num
  · simp only [blockRows, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> decide
  · simp only [blockRows, List.mem_map, List.mem_range] at hr
    obtain ⟨b, -, rfl⟩ := hr
    refine ⟨by simp [BlockType.size], ?_⟩
    intro a ha
    simp only [List.mem_map, List.mem_range] at ha
    obtain ⟨i, -, rfl⟩ := ha
    have := Nat.mod_lt ((i + 1) >>> b) (show 0 < 2 by norm_num)
    omega

theorem vec_map_range (n : ℕ) (f : ℕ → ℕ) :
    vec n ((List.range n).map f) = fun j : Fin n => L4 (f j.val) := by
  funext j
  simp only [vec]
  rw [getD_eq_getElem' _ _ (by simp), List.getElem_map, List.getElem_range]

theorem L4_ite (c : Prop) [Decidable c] : L4 (if c then 1 else 0) = if c then 1 else 0 := by
  split_ifs <;> rfl

theorem L4_mod_two (a : ℕ) : L4 (a % 2) = if a % 2 = 1 then 1 else 0 := by
  rcases Nat.mod_two_eq_zero_or_one a with h | h <;> rw [h] <;> rfl

theorem spanV_blockRows : ∀ t : BlockType, spanV t.size (blockRows t) = t.code := by
  intro t
  rcases t with k | _ | _
  · show spanV (2 * k) (blockRows (.d k)) = dCode k
    unfold spanV dCode
    congr 1
    ext x
    simp only [blockRows, Set.mem_image, Set.mem_ofPred_eq, List.mem_map, List.mem_range,
      Finset.coe_image, Finset.coe_Icc, Set.mem_Icc]
    constructor
    · rintro ⟨r, ⟨j, hj, rfl⟩, rfl⟩
      refine ⟨j + 1, ⟨by omega, by omega⟩, ?_⟩
      rw [vec_map_range]
      funext i
      rw [L4_ite]
      rfl
    · rintro ⟨j, ⟨h1, h2⟩, rfl⟩
      refine ⟨_, ⟨j - 1, by omega, rfl⟩, ?_⟩
      rw [vec_map_range]
      funext i
      rw [L4_ite]
      simp only [dRow]
      congr 2
      rw [Nat.sub_add_cancel h1]
  · show spanV 5 (blockRows .e5) = e5Code
    unfold spanV e5Code
    congr 1
    ext x
    have h1 : vec 5 [1, 1, 1, 1, 0] = fun i => ofNat4 (![1, 1, 1, 1, 0] i) := by
      funext i; fin_cases i <;> rfl
    have h2 : vec 5 [0, 1, 2, 3, 1] = fun i => ofNat4 (![0, 1, 2, 3, 1] i) := by
      funext i; fin_cases i <;> rfl
    simp only [blockRows, Set.mem_image, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil,
      or_false, e5Rows]
    constructor
    · rintro ⟨r, rfl | rfl, rfl⟩
      · exact Or.inl h1
      · exact Or.inr h2
    · rintro (rfl | rfl)
      · exact ⟨_, Or.inl rfl, h1⟩
      · exact ⟨_, Or.inr rfl, h2⟩
  · show spanV 7 (blockRows .e7) = e7Code
    unfold spanV e7Code
    congr 1
    ext x
    simp only [blockRows, e7Rows, Set.mem_image, Set.mem_ofPred_eq, List.mem_map, List.mem_range]
    have hv : ∀ b, vec 7 ((List.range 7).map fun i => ((i + 1) >>> b) % 2) =
        fun i : Fin 7 => if ((i.val + 1) >>> b) % 2 = 1 then 1 else 0 := by
      intro b
      rw [vec_map_range]
      funext i
      exact L4_mod_two _
    constructor
    · rintro ⟨r, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨b, hb, (hv b).symm⟩
    · rintro ⟨b, hb, rfl⟩
      exact ⟨_, ⟨b, hb, rfl⟩, hv b⟩

end TreeAux

end Bound27
