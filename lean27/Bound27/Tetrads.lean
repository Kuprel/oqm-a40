import Bound27.TetradsE5
import Bound27.TetradsFacts

/-!
# The weight-four components

Section 3 of `../from-mac/research/README.md`. After removing self-dual factors on two,
six or eight sites, every weight-four word lies in a monomially embedded block of type
`D_{2k}`, `E₅` or `E₇` inside the code, and every weight-four word of the code meeting the
block lies in it.

The proof takes a paired system containing the word with the largest number of pairs
(`PairSys`). If a weight-four word meets it outside its subcode, `PairSys.analysis` gives
either a larger paired system, which is excluded, or a block `E₇`, or a word meeting a
tetrad of the system in three sites, which generates a block `E₅`. The blocks `E₅` and `E₇`
are closed by `closure_odd`, using the hypotheses on six and eight sites.
-/

namespace Bound27
open Theory.HermitianCode Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {C : Code ι}

/-- What remains after removing self-dual factors on two, six or eight sites. -/
structure Reduced (C : Code ι) : Prop where
  iso : Isotropic C
  no2 : ∀ x ∈ C, weight x ≠ 2
  no6 : ∀ S : Finset ι, S.card = 6 → Module.finrank Letter (supported C S) < 3
  no8 : ∀ S : Finset ι, S.card = 8 → Module.finrank Letter (supported C S) < 4

/-! ## The standard blocks -/

/-- The standard blocks are isotropic. -/
theorem BlockType.isotropic_code (t : BlockType) : Isotropic t.code := by
  cases t with
  | d k => exact dCode_iso k
  | e5 => exact e5Code_iso
  | e7 => exact e7Code_iso

/-- A standard block has `3 * t.lines` words of weight four: each tetrad spans three. -/
theorem BlockType.count_four (t : BlockType) : count t.code 4 = 3 * t.lines := by
  cases t with
  | d k => exact dCode_count_four k
  | e5 => exact e5_count
  | e7 => exact e7_count

/-- Every standard site of a valid block lies in the support of a weight-four word. -/
theorem BlockType.site_covered (t : BlockType) (ht : t.Valid) (i : Fin t.size) :
    ∃ u ∈ t.code, weight u = 4 ∧ u i ≠ 0 := by
  cases t with
  | d k => exact dCode_covered ht i
  | e5 => exact e5_covered i
  | e7 => exact e7_covered i

/-! ## Closure of the odd blocks -/

theorem Reduced.e5_closed (h : Reduced C) (e : Embed 5 ι) (hle : e.image e5Code ≤ C) :
    ∀ y ∈ C, weight y = 4 → (∃ i, y (e.site i) ≠ 0) → y ∈ e.image e5Code :=
  fun _ hy wy meet => closure_odd e5Code_iso e5Code_finrank rfl e5_sep h.iso
    (fun S hS => h.no6 S hS) e hle hy wy meet

theorem Reduced.e7_closed (h : Reduced C) (e : Embed 7 ι) (hle : e.image e7Code ≤ C) :
    ∀ y ∈ C, weight y = 4 → (∃ i, y (e.site i) ≠ 0) → y ∈ e.image e7Code :=
  fun _ hy wy meet => closure_odd e7Code_iso e7Code_finrank rfl e7_sep h.iso
    (fun S hS => h.no8 S hS) e hle hy wy meet

/-- Every weight-four word lies in a block of standard type, embedded monomially,
inside the code, and every weight-four word of the code that meets the block lies in it. -/
theorem tetrad_block (h : Reduced C) {x : ι → Letter} (hx : x ∈ C) (w4 : weight x = 4) :
    ∃ (t : BlockType) (e : Embed t.size ι), t.Valid ∧ x ∈ e.image t.code ∧
      e.image t.code ≤ C ∧
      ∀ y ∈ C, weight y = 4 → (∃ i, y (e.site i) ≠ 0) → y ∈ e.image t.code := by
  classical
  -- a paired system containing `x` with the largest number of pairs
  have h2 : Nonempty (PairSys C x 2) := PairSys.base hx w4
  have hcard : 2 ≤ Fintype.card ι := by
    obtain ⟨P⟩ := h2; have := P.two_k_le; omega
  obtain ⟨K, hK2, hK, hmax⟩ : ∃ K, 2 ≤ K ∧ Nonempty (PairSys C x K) ∧
      ¬ Nonempty (PairSys C x (K+1)) := by
    refine ⟨Nat.findGreatest (fun k => Nonempty (PairSys C x k)) (Fintype.card ι),
      Nat.le_findGreatest (P := fun k => Nonempty (PairSys C x k)) hcard h2,
      Nat.findGreatest_spec (P := fun k => Nonempty (PairSys C x k)) hcard h2, ?_⟩
    rintro ⟨P'⟩
    have := P'.two_k_le
    exact Nat.findGreatest_is_greatest (P := fun k => Nonempty (PairSys C x k))
      (Nat.lt_succ_self _) (by omega) ⟨P'⟩
  obtain ⟨P⟩ := hK
  by_cases hclosed : ∀ y ∈ C, weight y = 4 → (∃ p, y (P.a p) ≠ 0 ∨ y (P.b p) ≠ 0) →
      ∃ p q, ∃ c : Letter, y = c • (P.pw p + P.pw q)
  · -- the paired system is closed: a block `D_{2K}`
    obtain ⟨e, hsite, hpw, hle⟩ := P.toEmbed
    refine ⟨BlockType.d K, e, hK2, ?_, hle, ?_⟩
    · exact P.hx' ▸ hpw _ _
    · rintro y hy wy ⟨i, hi⟩
      obtain ⟨p, hp | hp⟩ := hsite i
      · obtain ⟨p', q', c, rfl⟩ := hclosed y hy wy ⟨p, Or.inl (hp ▸ hi)⟩
        exact Submodule.smul_mem _ c (hpw p' q')
      · obtain ⟨p', q', c, rfl⟩ := hclosed y hy wy ⟨p, Or.inr (hp ▸ hi)⟩
        exact Submodule.smul_mem _ c (hpw p' q')
  · push Not at hclosed
    obtain ⟨y, hy, wy, hmeet, hnot⟩ := hclosed
    rcases P.analysis h.iso h.no2 h.no8 hy wy hmeet with hR | hR | hR | hR
    · obtain ⟨p, q, c, hc⟩ := hR
      exact absurd hc (hnot p q c)
    · exact absurd hR hmax
    · -- a tetrad of the system meets `y` in three sites: a block `E₅`
      obtain ⟨p, q, hpq, h3⟩ := hR
      obtain ⟨e, hte, hle⟩ := e5_of_overlap h.iso (P.mem' p q) hy (P.weight_pw2 hpq) wy h3
      have hcl := h.e5_closed e hle
      refine ⟨BlockType.e5, e, trivial, ?_, hle, hcl⟩
      obtain ⟨i, hi⟩ : ∃ i, e.site i = P.a p :=
        e.site_of_mem_image hte ((P.pw2_ne hpq).mpr (Or.inl rfl))
      have hin : ∀ r, P.pw r + P.pw p ∈ e.image e5Code := by
        intro r
        by_cases hr : r = p
        · rw [hr, add_self_fun]; exact Submodule.zero_mem _
        · exact hcl _ (P.mem' r p) (P.weight_pw2 hr)
            ⟨i, by rw [hi]; exact (P.pw2_ne hr).mpr (Or.inr (Or.inr (Or.inl rfl)))⟩
      have hsum := Submodule.add_mem _ (hin P.i0) (hin P.i1)
      rw [show P.pw P.i0 + P.pw p + (P.pw P.i1 + P.pw p) =
        P.pw P.i0 + P.pw P.i1 + (P.pw p + P.pw p) by abel, add_self_fun, add_zero] at hsum
      exact P.hx' ▸ hsum
    · -- a block `E₇`
      obtain ⟨e, hxe, hle⟩ := hR
      exact ⟨BlockType.e7, e, trivial, hxe, hle, h.e7_closed e hle⟩

end Bound27
