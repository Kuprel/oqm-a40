import Bound27.Marked
import Bound27.SixAux2
import Bound27.SixAux3

/-!
# Weight-six words through a root in no tetrad

Facts 1–3 of the 25-input and 27-input write-ups, for the block types that occur in the
case trees (`D₄`, `D₆`, `D₈`, `D₁₀`, `E₅`, `E₇`):

* `least_six` (Fact 1): such a word has least weight in its coset of any
  subcode of `D` vanishing at the root.
* `normal_form` (Facts 2, 3): on a block it meets, it is the fixed vector
  `rep t h` for an embedding of the block with the same code and sites; `h` is
  one of the meeting numbers `hits t`.

The finite facts behind `normal_form` are in `SixAux1.lean` (`D₄`, `D₆`, `E₅`, kernel
enumeration), `SixAux2.lean` (`D_{2k}` for `k ≥ 4`, by the pair sums) and `SixAux3.lean`
(`E₇`, kernel enumeration).
-/

namespace Bound27
open Theory.HermitianCode Check

/-- Meeting numbers: least weights (at most five) of the nonzero cosets. -/
def hits : BlockType → List ℕ
  | .d 2 => [2, 3]
  | .d 3 => [2, 3, 4]
  | .d 4 => [2, 4, 5]
  | .d 5 => [2, 5]
  | .e5 => [3]
  | .e7 => [3]
  | _ => []

/-- Normal forms, as letter codes (`designs.REPS`). -/
def rep : BlockType → ℕ → List ℕ
  | .d 2, 2 => [1, 1, 0, 0]
  | .d 2, 3 => [1, 2, 3, 0]
  | .d 3, 2 => [1, 1, 0, 0, 0, 0]
  | .d 3, 3 => [0, 1, 0, 1, 0, 1]
  | .d 3, 4 => [2, 3, 0, 1, 0, 1]
  | .d 4, 2 => [1, 1, 0, 0, 0, 0, 0, 0]
  | .d 4, 4 => [0, 1, 0, 1, 0, 1, 0, 1]
  | .d 4, 5 => [2, 3, 0, 1, 0, 1, 0, 1]
  | .d 5, 2 => [1, 1, 0, 0, 0, 0, 0, 0, 0, 0]
  | .d 5, 5 => [0, 1, 0, 1, 0, 1, 0, 1, 0, 1]
  | .e5, 3 => [0, 0, 1, 1, 1]
  | .e7, 3 => [0, 0, 1, 0, 1, 1, 0]
  | _, _ => []

/-- The standard rows of a block type as letter codes (those of `Standard.lean`). -/
def blockRows : BlockType → List (List ℕ)
  | .d k => (List.range (k - 1)).map fun j =>
      (List.range (2 * k)).map fun i => if i / 2 = 0 ∨ i / 2 = j + 1 then 1 else 0
  | .e5 => [[1, 1, 1, 1, 0], [0, 1, 2, 3, 1]]
  | .e7 => (List.range 3).map fun b => (List.range 7).map fun i => ((i + 1) >>> b) % 2

/-! ## The finite facts on the standard blocks -/

/-- A word on the standard sites of `t`, orthogonal to `t.code`, of weight between one and
five and of least weight in its coset, is `rep t h` under a symmetry of `t.code`. -/
def NFin (t : BlockType) : Prop :=
  ∀ y : Fin t.size → Letter, Orth t.code y → 1 ≤ weight y → weight y ≤ 5 →
    (∀ u ∈ t.code, weight y ≤ weight (y + u)) →
    ∃ h ∈ hits t, ∃ f : Embed t.size (Fin t.size), f.image t.code ≤ t.code ∧
      ∀ j, y (f.site j) = f.scale j * codeLetter ((rep t h).getD j 0)

theorem nfin_of_table {t : BlockType} {tab : List SxEntry}
    (htab : ∀ y : Fin t.size → Letter, Orth t.code y → 1 ≤ weight y → weight y ≤ 5 →
      (∀ u ∈ t.code, weight y ≤ weight (y + u)) →
      ∃ m ∈ tab, ∃ f : Embed t.size (Fin t.size), f.image t.code ≤ t.code ∧
        ∀ j, y (f.site j) = f.scale j * sxL (m.2.2.getD j.val 0))
    (hrep : ∀ m ∈ tab, ∃ h ∈ hits t, rep t h = m.2.2) : NFin t := by
  intro y hy h1 h5 hl
  obtain ⟨m, hm, f, hf, hfy⟩ := htab y hy h1 h5 hl
  obtain ⟨h, hh, hr⟩ := hrep m hm
  exact ⟨h, hh, f, hf, fun j => by rw [hfy j, hr]; rfl⟩

theorem nfin_d2 : NFin (.d 2) :=
  nfin_of_table (fun _ hy h1 h5 hl => sxD4_nf hy h1 h5 hl) (by decide +kernel)

theorem nfin_d3 : NFin (.d 3) :=
  nfin_of_table (fun _ hy h1 h5 hl => sxD6_nf hy h1 h5 hl) (by decide +kernel)

theorem nfin_e5 : NFin .e5 :=
  nfin_of_table (fun _ hy h1 h5 hl => sxE5_nf hy h1 h5 hl) (by decide +kernel)

theorem nfin_e7 : NFin .e7 :=
  nfin_of_table (fun _ hy h1 h5 hl => sxE7_nf hy h1 h5 hl) (by decide +kernel)

theorem nfin_d4 : NFin (.d 4) := by
  intro y hy h1 h5 hl
  have r2 : ∀ j : Fin (2*4), sxR2 4 j = codeLetter ((rep (.d 4) 2).getD j 0) := by decide
  have r4 : ∀ j : Fin (2*4), sxRK 4 j = codeLetter ((rep (.d 4) 4).getD j 0) := by decide
  have r5 : ∀ j : Fin (2*4), sxRK1 4 j = codeLetter ((rep (.d 4) 5).getD j 0) := by decide
  obtain ⟨f, hf, h | h | ⟨-, h⟩⟩ := sxD_nf (k := 4) (by norm_num) hy h1 h5 hl
  · exact ⟨2, by decide, f, hf, fun j => by rw [h j, r2 j]⟩
  · exact ⟨4, by decide, f, hf, fun j => by rw [h j, r4 j]⟩
  · exact ⟨5, by decide, f, hf, fun j => by rw [h j, r5 j]⟩

theorem nfin_d5 : NFin (.d 5) := by
  intro y hy h1 h5 hl
  have r2 : ∀ j : Fin (2*5), sxR2 5 j = codeLetter ((rep (.d 5) 2).getD j 0) := by decide
  have r5 : ∀ j : Fin (2*5), sxRK 5 j = codeLetter ((rep (.d 5) 5).getD j 0) := by decide
  obtain ⟨f, hf, h | h | ⟨hw, -⟩⟩ := sxD_nf (k := 5) (by norm_num) hy h1 h5 hl
  · exact ⟨2, by decide, f, hf, fun j => by rw [h j, r2 j]⟩
  · exact ⟨5, by decide, f, hf, fun j => by rw [h j, r5 j]⟩
  · exact absurd (hw.symm.trans_le h5) (by norm_num)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : Code ι}

/-- **Fact 1.** -/
theorem least_six (hD : SelfDual D) (hred : Reduced D) (F : BlockFamily D) (root : ι)
    (hroot : ∀ b ∈ F.blocks, root ∉ bsites b) {U : Code ι} (hU : U ≤ D)
    (hU0 : ∀ u ∈ U, u root = 0) {x : ι → Letter} (hx : x ∈ D) (hw : weight x = 6)
    (hxr : x root ≠ 0) : ∀ u ∈ U, 6 ≤ weight (x + u) := by
  intro u hu
  by_contra hlt
  have hxu : x + u ∈ D := D.add_mem hx (hU hu)
  have hr : (x + u) root ≠ 0 := by
    rw [Pi.add_apply, hU0 u hu, add_zero]; exact hxr
  have he : 2 * (weight (x + u) / 2) = weight (x + u) := even_weight hred.iso ⟨x + u, hxu⟩
  have h2 := hred.no2 _ hxu
  have h0 : weight (x + u) ≠ 0 := fun h => hr (by rw [weight_zero_iff.mp h]; rfl)
  have h4 : weight (x + u) = 4 := by omega
  obtain ⟨b, hb, hyb⟩ := F.complete _ hxu h4
  exact hroot b hb (mem_bsites_of_mem hyb hr)

/-- Facts 2 and 3 for a block whose type satisfies the finite fact. -/
theorem normal_form_of (hD : SelfDual D) (hred : Reduced D) (F : BlockFamily D) (root : ι)
    (hroot : ∀ b ∈ F.blocks, root ∉ bsites b) {t : BlockType} {e : Embed t.size ι}
    (hb : ⟨t, e⟩ ∈ F.blocks) (hfin : NFin t)
    {x : ι → Letter} (hx : x ∈ D) (hw : weight x = 6) (hxr : x root ≠ 0)
    (hmeet : ∃ i ∈ bsites ⟨t, e⟩, x i ≠ 0) :
    ∃ h ∈ hits t, ∃ e' : Embed t.size ι, e'.image t.code = bcode ⟨t, e⟩ ∧
      Finset.univ.image e'.site = bsites ⟨t, e⟩ ∧
      ∀ j, x (e'.site j) = e'.scale j * codeLetter ((rep t h).getD j 0) := by
  have hle : e.image t.code ≤ D := F.le _ hb
  have hrs : root ∉ Finset.univ.image e.site := hroot _ hb
  have hoff : ∀ i, e.site i ≠ root := fun i h =>
    hrs (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have horth : Orth t.code (e.pull x) := orth_pull hD e hle hx
  have hsplit := e.weight_split x
  have hro : root ∈ e.outside x := by
    simp only [Embed.outside, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hxr, hoff⟩
  have h5 : weight (e.pull x) ≤ 5 := by
    have := Finset.card_pos.mpr ⟨_, hro⟩; omega
  have h1 : 1 ≤ weight (e.pull x) := by
    obtain ⟨i, hi, hxi⟩ := hmeet
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hi
    rw [weight_eq]
    exact Finset.card_pos.mpr ⟨j, mem_supp.mpr (e.pull_ne.mpr hxi)⟩
  have hl : ∀ u ∈ t.code, weight (e.pull x) ≤ weight (e.pull x + u) := by
    intro u hu
    have h6 := least_six hD hred F root hroot hle (fun v hv => e.image_supp _ v hv root hrs)
      hx hw hxr (e.toLin u) (e.toLin_mem_image hu)
    have hs2 := e.weight_split (x + e.toLin u)
    rw [e.pull_add, e.pull_toLin] at hs2
    have hout : e.outside (x + e.toLin u) = e.outside x := by
      ext m
      simp only [Embed.outside, Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply]
      constructor
      · rintro ⟨h, hm⟩; rw [e.toLin_off u hm, add_zero] at h; exact ⟨h, hm⟩
      · rintro ⟨h, hm⟩; rw [e.toLin_off u hm, add_zero]; exact ⟨h, hm⟩
    rw [hout] at hs2
    omega
  obtain ⟨h, hh, f, hf, hy⟩ := hfin _ horth h1 h5 hl
  refine ⟨h, hh, e.comp f, (Embed.sym e f hf).1, (Embed.sym e f hf).2, fun j => ?_⟩
  have hxj : x (e.site (f.site j)) = e.scale (f.site j) * e.pull x (f.site j) := by
    simp only [Embed.pull]; rw [letter_mul_sq _ _ (e.scale_ne _)]
  show x (e.site (f.site j)) = (e.scale (f.site j) * f.scale j) * _
  rw [hxj, hy j, mul_assoc]

/-- **Facts 2 and 3.** -/
theorem normal_form (hD : SelfDual D) (hred : Reduced D) (F : BlockFamily D) (root : ι)
    (hroot : ∀ b ∈ F.blocks, root ∉ bsites b) {b : Σ t : BlockType, Embed t.size ι}
    (hb : b ∈ F.blocks)
    (ht : b.1 = .d 2 ∨ b.1 = .d 3 ∨ b.1 = .d 4 ∨ b.1 = .d 5 ∨ b.1 = .e5 ∨ b.1 = .e7)
    {x : ι → Letter} (hx : x ∈ D) (hw : weight x = 6) (hxr : x root ≠ 0)
    (hmeet : ∃ i ∈ bsites b, x i ≠ 0) :
    ∃ h ∈ hits b.1, ∃ e' : Embed b.1.size ι, e'.image b.1.code = bcode b ∧
      Finset.univ.image e'.site = bsites b ∧
      ∀ j, x (e'.site j) = e'.scale j * codeLetter ((rep b.1 h).getD j 0) := by
  obtain ⟨t, e⟩ := b
  have hfin : NFin t := by
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [nfin_d2, nfin_d3, nfin_d4, nfin_d5, nfin_e5, nfin_e7]
  exact normal_form_of hD hred F root hroot hb hfin hx hw hxr hmeet

end Bound27
