import Bound27.ProfilesLemmas
import Bound27.ProfilesCheck

/-!
# Coset profiles of `E₅`, `E₇` and the line of length six

A coset is listed explicitly (the code is enumerated as a duplicate-free list
of words), and its profile is compared with the expected one by `decide +kernel`.
For `E₅` and `E₇` every word of the dual is `a • z + u` with `u` in the code,
for one fixed `z`; scaling by `a ≠ 0` gives the same profile as `z + U`.
For the line, translating by a multiple of the all-one word gives `v 0 = 0`,
and scaling makes `v 1` zero or one; the remaining words are checked by `decide +kernel`.
-/

namespace Bound27
open Theory.HermitianCode Finset

/-! ## Counting a coset through a list of the code -/

/-- Split weights of the words `v + u`, `u ∈ lU`. -/
def keysOf {n : ℕ} (mark : Bool) (lU : List (Fin n → Letter)) (v : Fin n → Letter) :
    List (List ℕ) :=
  lU.map fun u => [profile (markGroups n mark) (v + u) 0, profile (markGroups n mark) (v + u) 1]

/-- `P` is the tally of `keys`. -/
def Matches (P : Profile) (keys : List (List ℕ)) : Prop :=
  (∀ k ∈ keys, k ∈ P.map Prod.fst) ∧ ∀ k ∈ P.map Prod.fst, P.get k = keys.count k

instance (P : Profile) (keys : List (List ℕ)) : Decidable (Matches P keys) := by
  unfold Matches; infer_instance

theorem Matches.get_eq {P : Profile} {keys : List (List ℕ)} (h : Matches P keys)
    (k : List ℕ) : P.get k = keys.count k := by
  by_cases hk : k ∈ P.map Prod.fst
  · exact h.2 k hk
  · have hk' : k ∉ keys := fun hk' => hk (h.1 k hk')
    rw [List.count_eq_zero_of_not_mem hk']
    unfold Profile.get
    rw [List.filter_eq_nil_iff.mpr]
    · rfl
    · intro e he hek
      simp only [beq_iff_eq] at hek
      exact hk (List.mem_map.mpr ⟨e, he, hek⟩)

theorem cosetCount_eq_count {n : ℕ} (U : Code (Fin n)) (mark : Bool)
    (lU : List (Fin n → Letter)) (hnd : lU.Nodup) (hmem : ∀ u, u ∈ U ↔ u ∈ lU)
    (v : Fin n → Letter) (w : Fin 2 → ℕ) :
    cosetCount U (markGroups n mark) v w = (keysOf mark lU v).count [w 0, w 1] := by
  classical
  have hkey : ∀ u : Fin n → Letter,
      ([profile (markGroups n mark) (v + u) 0, profile (markGroups n mark) (v + u) 1] ==
        [w 0, w 1]) = decide (profile (markGroups n mark) (v + u) = w) := by
    intro u
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, funext_iff, Fin.forall_fin_two]
    simp
  unfold cosetCount keysOf
  rw [List.count, List.countP_map]
  simp only [Function.comp_def, hkey]
  rw [List.countP_eq_length_filter]
  rw [← List.toFinset_card_of_nodup (hnd.filter _)]
  refine Finset.card_bij (fun u _ => u.val) ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    simp [List.mem_toFinset, (hmem _).mp u.2, hu]
  · intro a _ b _ h
    exact Subtype.ext h
  · intro y hy
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hy
    exact ⟨⟨y, (hmem y).mpr hy.1⟩, by simp [hy.2], rfl⟩

theorem profiles_of_matches {n : ℕ} (U : Code (Fin n)) (mark : Bool)
    (lU : List (Fin n → Letter)) (hnd : lU.Nodup) (hmem : ∀ u, u ∈ U ↔ u ∈ lU)
    (v : Fin n → Letter) {P : Profile} (h : Matches P (keysOf mark lU v)) (w : Fin 2 → ℕ) :
    cosetCount U (markGroups n mark) v w = P.get [w 0, w 1] := by
  rw [cosetCount_eq_count U mark lU hnd hmem, h.get_eq]

/-- The four letters. -/
def letters : List Letter := [0, 1, ⟨0, 1⟩, ⟨1, 1⟩]

theorem mem_letters (a : Letter) : a ∈ letters := by
  revert a; decide

theorem letters_nodup : letters.Nodup := by decide

/-! ## `E₅` -/

def r5a : Fin 5 → Letter := fun i => ofNat4 (![1,1,1,1,0] i)
def r5b : Fin 5 → Letter := fun i => ofNat4 (![0,1,2,3,1] i)

/-- A word of the dual outside `E₅`. -/
def z5 : Fin 5 → Letter := fun i => ofNat4 (![0,1,3,2,0] i)

def list5 : List (Fin 5 → Letter) :=
  (letters ×ˢ letters).map fun q => q.1 • r5a + q.2 • r5b

theorem e5Code_eq_span2 : e5Code = Submodule.span Letter {r5a, r5b} := by
  unfold e5Code e5Rows
  congr 1
  ext x
  simp only [List.mem_cons, List.not_mem_nil, or_false, Set.mem_ofPred_eq, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  rfl

theorem mem_list5 (u : Fin 5 → Letter) : u ∈ e5Code ↔ u ∈ list5 := by
  rw [e5Code_eq_span2, Submodule.mem_span_pair]
  simp only [list5, List.mem_map, List.mem_product, Prod.exists]
  constructor
  · rintro ⟨a, b, rfl⟩
    exact ⟨a, b, ⟨mem_letters a, mem_letters b⟩, rfl⟩
  · rintro ⟨a, b, -, rfl⟩
    exact ⟨a, b, rfl⟩

theorem list5_nodup : list5.Nodup := by
  refine List.Nodup.map ?_ (List.Nodup.product letters_nodup letters_nodup)
  intro q q' h
  have h0 := congrFun h 0
  have h4 := congrFun h 4
  dsimp only at h0 h4
  have e0 : ∀ a b : Letter, (a • r5a + b • r5b) 0 = a := by decide
  have e4 : ∀ a b : Letter, (a • r5a + b • r5b) 4 = b := by decide
  rw [e0, e0] at h0
  rw [e4, e4] at h4
  exact Prod.ext h0 h4

theorem e5_split (v : Fin 5 → Letter) (hv : Orth e5Code v) :
    v - (v 0 + v 1 + v 4) • z5 = v 0 • r5a + v 4 • r5b := by
  have h1 := hv r5a (by rw [e5Code_eq_span2]; exact Submodule.subset_span (by simp))
  have h2 := hv r5b (by rw [e5Code_eq_span2]; exact Submodule.subset_span (by simp))
  have i1 : ∀ v : Fin 5 → Letter, inner r5a v = v 0 + v 1 + v 2 + v 3 := by
    intro v
    simp only [Theory.HermitianCode.inner, Fin.sum_univ_five]
    simp [r5a, ofNat4]
  have i2 : ∀ v : Fin 5 → Letter,
      inner r5b v = v 1 + ⟨1, 1⟩ * v 2 + ⟨0, 1⟩ * v 3 + v 4 := by
    intro v
    simp only [Theory.HermitianCode.inner, Fin.sum_univ_five]
    have s2 : (⟨0, 1⟩ : Letter) ^ 2 = ⟨1, 1⟩ := by decide
    have s3 : (⟨1, 1⟩ : Letter) ^ 2 = ⟨0, 1⟩ := by decide
    simp [r5b, ofNat4, s2, s3]
  rw [i1] at h1
  rw [i2] at h2
  have e0 : v 0 = v 1 + v 2 + v 3 := eq_of_add_eq_zero' (by rw [← h1]; ring)
  have e4 : v 4 = v 1 + ⟨1, 1⟩ * v 2 + ⟨0, 1⟩ * v 3 :=
    eq_of_add_eq_zero' (by rw [← h2]; ring)
  have hvv : v = ![v 1 + v 2 + v 3, v 1, v 2, v 3, v 1 + ⟨1, 1⟩ * v 2 + ⟨0, 1⟩ * v 3] := by
    funext i
    fin_cases i <;> simp [e0, e4]
  have key : ∀ b c d : Letter,
      let x : Fin 5 → Letter := ![b + c + d, b, c, d, b + ⟨1, 1⟩ * c + ⟨0, 1⟩ * d]
      x - (x 0 + x 1 + x 4) • z5 = x 0 • r5a + x 4 • r5b := by
    decide +kernel
  rw [hvv]
  exact key (v 1) (v 2) (v 3)

/-! ## `E₇` -/

theorem two_zero : (2 : Letter) = 0 := by decide

theorem four_zero : (4 : Letter) = 0 := by decide

def r7 (b : ℕ) : Fin 7 → Letter := fun i => if ((i.val + 1) >>> b) % 2 = 1 then 1 else 0

/-- A word of the dual outside `E₇`. -/
def z7 : Fin 7 → Letter := fun i => if i.val < 3 then 1 else 0

def list7 : List (Fin 7 → Letter) :=
  (letters ×ˢ (letters ×ˢ letters)).map fun q => q.1 • r7 0 + q.2.1 • r7 1 + q.2.2 • r7 2

theorem e7Code_eq_span3 : e7Code = Submodule.span Letter {r7 0, r7 1, r7 2} := by
  unfold e7Code e7Rows
  congr 1
  ext x
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons,
    List.map_nil, List.mem_cons, List.not_mem_nil, or_false, Set.mem_ofPred_eq, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  rfl

theorem mem_list7 (u : Fin 7 → Letter) : u ∈ e7Code ↔ u ∈ list7 := by
  rw [e7Code_eq_span3, Submodule.mem_span_insert]
  simp only [Submodule.mem_span_pair, list7, List.mem_map, List.mem_product, Prod.exists]
  constructor
  · rintro ⟨a, z, ⟨b, c, rfl⟩, rfl⟩
    exact ⟨a, b, c, ⟨mem_letters a, mem_letters b, mem_letters c⟩, by rw [add_assoc]⟩
  · rintro ⟨a, b, c, -, rfl⟩
    exact ⟨a, b • r7 1 + c • r7 2, ⟨b, c, rfl⟩, by rw [add_assoc]⟩

theorem list7_nodup : list7.Nodup := by
  refine List.Nodup.map ?_
    (List.Nodup.product letters_nodup (List.Nodup.product letters_nodup letters_nodup))
  intro q q' h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h3 := congrFun h 3
  dsimp only at h0 h1 h3
  have e0 : ∀ a b c : Letter, (a • r7 0 + b • r7 1 + c • r7 2) 0 = a := by decide
  have e1 : ∀ a b c : Letter, (a • r7 0 + b • r7 1 + c • r7 2) 1 = b := by decide
  have e3 : ∀ a b c : Letter, (a • r7 0 + b • r7 1 + c • r7 2) 3 = c := by decide
  rw [e0, e0] at h0
  rw [e1, e1] at h1
  rw [e3, e3] at h3
  exact Prod.ext h0 (Prod.ext h1 h3)

theorem e7_split (v : Fin 7 → Letter) (hv : Orth e7Code v) :
    v - (v 2 + v 4 + v 5) • z7 =
      (v 6 + v 5) • r7 0 + (v 6 + v 4) • r7 1 + (v 4 + v 5 + v 6) • r7 2 := by
  have h0 := hv (r7 0) (by rw [e7Code_eq_span3]; exact Submodule.subset_span (by simp))
  have h1 := hv (r7 1) (by rw [e7Code_eq_span3]; exact Submodule.subset_span (by simp))
  have h2 := hv (r7 2) (by rw [e7Code_eq_span3]; exact Submodule.subset_span (by simp))
  simp only [Theory.HermitianCode.inner, Fin.sum_univ_seven] at h0 h1 h2
  simp [r7] at h0 h1 h2
  have e0 : v 0 = v 2 + v 4 + v 6 := eq_of_add_eq_zero' (by rw [← h0]; ring)
  have e1 : v 1 = v 2 + v 5 + v 6 := eq_of_add_eq_zero' (by rw [← h1]; ring)
  have e3 : v 3 = v 4 + v 5 + v 6 := eq_of_add_eq_zero' (by rw [← h2]; ring)
  have hvv : v = ![v 2 + v 4 + v 6, v 2 + v 5 + v 6, v 2, v 4 + v 5 + v 6, v 4, v 5, v 6] := by
    funext i
    fin_cases i <;> simp [e0, e1, e3]
  rw [hvv]
  funext i
  fin_cases i <;> simp [z7, r7] <;> (rw [← sub_eq_zero]; ring_nf; simp [two_zero])

/-! ## Assembly for `E₅` and `E₇` -/

/-- If `v - a • z ∈ U`, the coset of `v` has the profile of `U` (when `a = 0`) or of `z + U`. -/
theorem profiles_of_split {n : ℕ} (U : Code (Fin n)) (mark : Bool) (lU : List (Fin n → Letter))
    (hnd : lU.Nodup) (hmem : ∀ u, u ∈ U ↔ u ∈ lU) (z : Fin n → Letter) {Ps : List Profile}
    {P0 P1 : Profile} (h0 : P0 ∈ Ps) (h1 : P1 ∈ Ps)
    (m0 : Matches P0 (keysOf mark lU 0)) (m1 : Matches P1 (keysOf mark lU z))
    (v : Fin n → Letter) (a : Letter) (hv : v - a • z ∈ U) :
    ∃ P ∈ Ps, ∀ w : Fin 2 → ℕ, cosetCount U (markGroups n mark) v w = P.get [w 0, w 1] := by
  have hc : ∀ w, cosetCount U (markGroups n mark) v w =
      cosetCount U (markGroups n mark) (a • z) w := by
    intro w
    rw [← cosetCount_add U _ (a • z) w hv, add_sub_cancel]
  by_cases ha : a = 0
  · refine ⟨P0, h0, fun w => ?_⟩
    rw [hc, ha, zero_smul]
    exact profiles_of_matches U mark lU hnd hmem 0 m0 w
  · refine ⟨P1, h1, fun w => ?_⟩
    rw [hc, cosetCount_smul _ _ _ _ ha]
    exact profiles_of_matches U mark lU hnd hmem z m1 w

theorem e5_profiles (mark : Bool) (v : Fin 5 → Letter) (hv : Orth e5Code v) :
    ∃ P ∈ exceptionalProfiles5 mark, ∀ w : Fin 2 → ℕ,
      cosetCount e5Code (markGroups 5 mark) v w = P.get [w 0, w 1] := by
  have hu : v - (v 0 + v 1 + v 4) • z5 ∈ e5Code := by
    rw [e5_split v hv, mem_list5]
    exact List.mem_map.mpr ⟨(v 0, v 4), List.mem_product.mpr ⟨mem_letters _, mem_letters _⟩, rfl⟩
  cases mark
  · exact profiles_of_split (P0 := [([0, 0], 1), ([0, 4], 15)])
      (P1 := [([0, 3], 10), ([0, 5], 6)]) e5Code false list5 list5_nodup mem_list5 z5
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) v _ hu
  · exact profiles_of_split (P0 := [([0, 0], 1), ([0, 4], 3), ([1, 3], 12)])
      (P1 := [([0, 3], 4), ([1, 2], 6), ([1, 4], 6)]) e5Code true list5 list5_nodup mem_list5 z5
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) v _ hu

theorem e7_profiles (mark : Bool) (v : Fin 7 → Letter) (hv : Orth e7Code v) :
    ∃ P ∈ exceptionalProfiles7 mark, ∀ w : Fin 2 → ℕ,
      cosetCount e7Code (markGroups 7 mark) v w = P.get [w 0, w 1] := by
  have hu : v - (v 2 + v 4 + v 5) • z7 ∈ e7Code := by
    rw [e7_split v hv, mem_list7]
    exact List.mem_map.mpr ⟨(v 6 + v 5, v 6 + v 4, v 4 + v 5 + v 6),
      List.mem_product.mpr ⟨mem_letters _, List.mem_product.mpr ⟨mem_letters _, mem_letters _⟩⟩,
      rfl⟩
  cases mark
  · exact profiles_of_split (P0 := [([0, 0], 1), ([0, 4], 21), ([0, 6], 42)])
      (P1 := [([0, 3], 7), ([0, 5], 42), ([0, 7], 15)]) e7Code false list7 list7_nodup
      mem_list7 z7 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v _ hu
  · exact profiles_of_split
      (P0 := [([0, 0], 1), ([0, 4], 9), ([0, 6], 6), ([1, 3], 12), ([1, 5], 36)])
      (P1 := [([0, 3], 4), ([0, 5], 12), ([1, 2], 3), ([1, 4], 30), ([1, 6], 15)]) e7Code true
      list7 list7_nodup mem_list7 z7 (by decide) (by decide) (by decide +kernel) (by decide +kernel) v _ hu

/-! ## The line of length six -/

def list6 : List (Fin 6 → Letter) := letters.map fun a => a • ones 6

theorem mem_list6 (u : Fin 6 → Letter) : u ∈ lineCode 6 ↔ u ∈ list6 := by
  unfold lineCode
  rw [Submodule.mem_span_singleton]
  simp only [list6, List.mem_map]
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨a, mem_letters a, rfl⟩
  · rintro ⟨a, -, rfl⟩; exact ⟨a, rfl⟩

theorem list6_nodup : list6.Nodup := by
  refine List.Nodup.map (fun a b h => ?_) letters_nodup
  have := congrFun h 0
  simpa [ones] using this

theorem line_key (mark : Bool) : ∀ b c d e : Letter, (b = 0 ∨ b = 1) →
    ∃ P ∈ lineProfiles 6 mark, Matches P (keysOf mark list6 ![0, b, c, d, e, b + c + d + e]) := by
  cases mark
  · rw [lineProfiles_6_false]; decide +kernel
  · rw [lineProfiles_6_true]; decide +kernel

/-- Scaling makes the entry at site `1` zero or one. -/
theorem line_key' (mark : Bool) (b c d e : Letter) :
    ∃ P ∈ lineProfiles 6 mark, ∀ w : Fin 2 → ℕ,
      cosetCount (lineCode 6) (markGroups 6 mark) ![0, b, c, d, e, b + c + d + e] w =
        P.get [w 0, w 1] := by
  by_cases hb : b = 0
  · obtain ⟨P, hP, hm⟩ := line_key mark b c d e (Or.inl hb)
    exact ⟨P, hP, profiles_of_matches _ mark list6 list6_nodup mem_list6 _ hm⟩
  · obtain ⟨P, hP, hm⟩ := line_key mark 1 (b⁻¹ * c) (b⁻¹ * d) (b⁻¹ * e) (Or.inr rfl)
    refine ⟨P, hP, fun w => ?_⟩
    have hs : b⁻¹ • ![0, b, c, d, e, b + c + d + e] =
        ![0, 1, b⁻¹ * c, b⁻¹ * d, b⁻¹ * e, 1 + b⁻¹ * c + b⁻¹ * d + b⁻¹ * e] := by
      funext i
      fin_cases i <;> simp [inv_mul_cancel₀ hb, mul_add]
    rw [← cosetCount_smul _ _ _ w (inv_ne_zero hb), hs]
    exact profiles_of_matches _ mark list6 list6_nodup mem_list6 _ hm w

theorem line_profiles (mark : Bool) (v : Fin 6 → Letter) (hv : Orth (lineCode 6) v) :
    ∃ P ∈ lineProfiles 6 mark, ∀ w : Fin 2 → ℕ,
      cosetCount (lineCode 6) (markGroups 6 mark) v w = P.get [w 0, w 1] := by
  have h := hv (ones 6) (Submodule.subset_span rfl)
  simp only [Theory.HermitianCode.inner, Fin.sum_univ_six, ones, one_pow, one_mul] at h
  have e5 : v 5 = v 0 + v 1 + v 2 + v 3 + v 4 := eq_of_add_eq_zero' (by rw [← h]; ring)
  have hvv : v = ![0, v 1 + v 0, v 2 + v 0, v 3 + v 0, v 4 + v 0,
      (v 1 + v 0) + (v 2 + v 0) + (v 3 + v 0) + (v 4 + v 0)] + v 0 • ones 6 := by
    funext i
    fin_cases i <;> simp [ones, e5] <;> (rw [← sub_eq_zero]; ring_nf; simp [two_zero, four_zero])
  have hmem1 : v 0 • ones 6 ∈ lineCode 6 :=
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  obtain ⟨P, hP, hm⟩ := line_key' mark (v 1 + v 0) (v 2 + v 0) (v 3 + v 0) (v 4 + v 0)
  refine ⟨P, hP, fun w => ?_⟩
  rw [hvv, cosetCount_add _ _ _ w hmem1]
  exact hm w

end Bound27
