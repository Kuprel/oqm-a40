import Bound27.Layout

/-!
# Systems without blocks

* `small_sound`: the root alone and the other sites, minimum 2 (any code) or 3
  (no weight-two word). These cover the lengths up to 10.
* `tetradFree_sound`: a reduced code with no weight-four word, split by its
  weight-six words: one through the root (`sixIn`), one but none through the
  root (`sixOut`), or none (`eight`, minimum 8). This is the tetrad-free case at
  length 24.
-/

namespace Bound27
open Theory.HermitianCode Check

def smallMeta (m : ℕ) : Meta := ⟨[.s1], m, none, []⟩
def sixIn : Meta := ⟨[.w6], 6, none, []⟩
def sixOut : Meta := ⟨[.s1, .w6], 6, none, []⟩
def eightMeta : Meta := ⟨[.s1], 8, none, []⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : Code ι}

namespace SmallProof

/-- What `Entry.ok` says, unpacked. -/
theorem ok_spec {e : Entry} (h : e.ok = true) :
    e.sys.parts.length = e.info.marks.length + 1 ∧
    ((e.info.marks.zip e.sys.parts).zipIdx.all fun x => x.1.1.partOK (x.2 == 0) x.1.2) = true ∧
    (e.sys.parts.getLast?.any fun p =>
      restPartOK (e.sys.N - (e.info.marks.map Mark.size).sum) p) = true ∧
    filterOK e.info.minimum e.info.excl e.sys = true ∧
    (e.info.cap = none → e.sys.capTerms = []) ∧
    (∀ sg k, k < e.sys.N / 2 → ∃ c ∈ e.certs, c.sign = sg ∧ c.k = k) := by
  unfold Entry.ok at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, -⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  refine ⟨h1, h2, h4, h5, fun hc => ?_, fun sg k hk => ?_⟩
  · rw [hc] at h6
    simpa using h6
  · simp only [List.all_eq_true, List.mem_range, List.any_eq_true, Bool.and_eq_true,
      beq_iff_eq] at h7
    exact h7 k hk sg (by cases sg <;> simp)

/-- A checked entry with no cap, no exclusions and a minimum other than four, whose
minimum no nonzero word undercuts, bounds every code it marks. -/
theorem finish [Fintype D] (hD : SelfDual D) (root : ι) {it : ITab} (e : Entry)
    (hit : itabOK e.sys.N it = true) (hchk : checkSys it e.sys e.certs = true)
    (hN : e.sys.N = Fintype.card ι) (hok : e.ok = true) (hcap : e.info.cap = none)
    (hex : e.info.excl = []) (h4 : e.info.minimum ≠ 4) (M : Marking D e.sys root)
    (hmin : ∀ x ∈ D, x ≠ 0 → weight x < e.info.minimum → False) :
    ∀ sg k, k < e.sys.N / 2 → 0 ≤ Lcode D root e.sys.N sg k := by
  obtain ⟨-, -, -, hf, hc, hcert⟩ := ok_spec hok
  have hs := sysOK_of_checkSys hchk
  have hcol := M.hcol hD hs e.info.minimum e.info.excl hf
    (fun x hx h0 hw => (hmin x hx h0 hw).elim) (fun h => (h4 h).elim)
    (by rw [hex]; simp)
  have hC : 0 ≤ (e.sys.cols.map fun c => M.weight c * caprow e.sys c).sum := by
    simp [caprow, hc hcap]
  intro sg k hk
  obtain ⟨c, hcm, rfl, rfl⟩ := hcert sg k hk
  exact lcode_nonneg hchk hit M hD hN hcol hC c hcm

omit [DecidableEq ι] in
/-- A nonzero word of a self-dual code has even positive weight. -/
theorem weight_even_pos (hD : SelfDual D) {x : ι → Letter} (hx : x ∈ D) (h0 : x ≠ 0) :
    2 * (weight x / 2) = weight x ∧ 0 < weight x := by
  refine ⟨even_weight hD.iso ⟨x, hx⟩, ?_⟩
  rw [Nat.pos_iff_ne_zero]
  intro hw
  apply h0
  funext i
  have := Finset.card_eq_zero.mp hw
  show x i = 0
  by_contra hi
  have hm : i ∈ (Finset.univ.filter fun i => x i ≠ 0) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
  rw [this] at hm
  simp at hm

/-- A weight-six word is the image of the all-one word under an embedding of its
support; standard site 0 goes to `r` when `r` is in the support. -/
theorem exists_embed {x : ι → Letter} (hx : weight x = 6) (r : ι) :
    ∃ emb : Embed 6 ι, emb.toLin (ones 6) = x ∧
      Finset.univ.image emb.site = Finset.univ.filter (fun i => x i ≠ 0) ∧
      (x r ≠ 0 → emb.site 0 = r) := by
  set S := Finset.univ.filter (fun i => x i ≠ 0) with hS
  have hc : S.card = 6 := hx
  have key : ∃ τ : Fin 6 ≃ S, x r ≠ 0 → (τ 0).val = r := by
    let σ : Fin 6 ≃ S := (S.equivFinOfCardEq hc).symm
    by_cases hr : x r ≠ 0
    · have hrS : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩
      refine ⟨(Equiv.swap 0 (σ.symm ⟨r, hrS⟩)).trans σ, fun _ => ?_⟩
      simp
    · exact ⟨σ, fun h => absurd h hr⟩
  obtain ⟨τ, hτ⟩ := key
  have hmemS : ∀ i, (τ i).val ∈ S := fun i => (τ i).prop
  have hne : ∀ i, x (τ i).val ≠ 0 := fun i => (Finset.mem_filter.mp (hmemS i)).2
  refine ⟨⟨fun i => (τ i).val, Subtype.val_injective.comp τ.injective, fun i => x (τ i).val, hne⟩,
    ?_, ?_, hτ⟩
  · funext j
    simp only [Embed.toLin, LinearMap.coe_mk, AddHom.coe_mk, ones, mul_one]
    by_cases hj : j ∈ S
    · rw [Finset.sum_eq_single (τ.symm ⟨j, hj⟩)]
      · simp
      · intro b _ hb
        rw [if_neg]
        intro h
        apply hb
        apply τ.injective
        apply Subtype.ext
        simp [h]
      · simp
    · rw [Finset.sum_eq_zero]
      · by_contra h
        exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm h⟩)
      · intro i _
        rw [if_neg]
        intro h
        exact hj (h ▸ hmemS i)
  · ext j
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact hmemS i
    · intro hj
      exact ⟨τ.symm ⟨j, hj⟩, by simp⟩

omit [Fintype ι] in
theorem image_line_le {emb : Embed 6 ι} {x : ι → Letter} (h : emb.toLin (ones 6) = x)
    (hx : x ∈ D) : emb.image (lineCode 6) ≤ D := by
  rw [Embed.image, lineCode, Submodule.map_le_iff_le_comap, Submodule.span_singleton_le_iff_mem,
    Submodule.mem_comap, h]
  exact hx

/-- The root alone and the other sites. -/
noncomputable def twoMarking (root : ι) (s : Sys) (p0 p1 : Part) (hps : s.parts = [p0, p1])
    (h0 : singlePartOK p0 = true) (h1 : restPartOK ({root} : Finset ι)ᶜ.card p1 = true) :
    Marking D s root where
  parts := [⟨p0, singleLocal root p0 h0⟩, ⟨p1, restLocal ({root} : Finset ι)ᶜ p1 h1⟩]
  fst := by simp [hps]
  disjoint := by
    refine List.pairwise_pair.mpr ?_
    show Disjoint ({root} : Finset ι) ({root} : Finset ι)ᶜ
    exact Finset.disjoint_left.mpr fun a ha hb => Finset.mem_compl.mp hb ha
  cover := fun i => by
    by_cases h : i = root
    · exact ⟨_, List.mem_cons.mpr (Or.inl rfl), by simp [singleLocal, h]⟩
    · exact ⟨_, List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))),
        by simp [restLocal, h]⟩
  root_mem := ⟨by simp, by simp [singleLocal], rfl⟩

/-- The root's weight-six word and the other sites. -/
noncomputable def lineMarking (hD : SelfDual D) (root : ι) (s : Sys) (p0 p1 : Part)
    (hps : s.parts = [p0, p1]) (emb : Embed 6 ι) (hle : emb.image (lineCode 6) ≤ D)
    (hroot : emb.site 0 = root) (h0 : linePartOK true p0 = true)
    (h1 : restPartOK (Finset.univ.image emb.site)ᶜ.card p1 = true) : Marking D s root where
  parts := [⟨p0, lineLocal hD emb hle true p0 h0⟩,
    ⟨p1, restLocal (Finset.univ.image emb.site)ᶜ p1 h1⟩]
  fst := by simp [hps]
  disjoint := by
    refine List.pairwise_pair.mpr ?_
    show Disjoint (Finset.univ.image emb.site) (Finset.univ.image emb.site)ᶜ
    exact Finset.disjoint_left.mpr fun a ha hb => Finset.mem_compl.mp hb ha
  cover := fun i => by
    by_cases h : i ∈ Finset.univ.image emb.site
    · exact ⟨_, List.mem_cons.mpr (Or.inl rfl), h⟩
    · exact ⟨_, List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))),
        Finset.mem_compl.mpr h⟩
  root_mem := ⟨by simp, by
      show root ∈ Finset.univ.image emb.site
      rw [← hroot]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _), by
      show blockGrp emb true root = 0
      rw [← hroot, blockGrp_site]
      simp⟩

/-- The root alone, a weight-six word away from it, and the other sites. -/
noncomputable def sixOutMarking (hD : SelfDual D) (root : ι) (s : Sys) (p0 p1 p2 : Part)
    (hps : s.parts = [p0, p1, p2]) (emb : Embed 6 ι) (hle : emb.image (lineCode 6) ≤ D)
    (hroot : root ∉ Finset.univ.image emb.site) (h0 : singlePartOK p0 = true)
    (h1 : linePartOK false p1 = true)
    (h2 : restPartOK (insert root (Finset.univ.image emb.site))ᶜ.card p2 = true) :
    Marking D s root where
  parts := [⟨p0, singleLocal root p0 h0⟩, ⟨p1, lineLocal hD emb hle false p1 h1⟩,
    ⟨p2, restLocal (insert root (Finset.univ.image emb.site))ᶜ p2 h2⟩]
  fst := by simp [hps]
  disjoint := by
    refine List.Pairwise.cons ?_ (List.pairwise_pair.mpr ?_)
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · show Disjoint ({root} : Finset ι) (Finset.univ.image emb.site)
        exact Finset.disjoint_singleton_left.mpr hroot
      · rcases List.mem_singleton.mp hb with rfl
        show Disjoint ({root} : Finset ι) (insert root (Finset.univ.image emb.site))ᶜ
        exact Finset.disjoint_singleton_left.mpr fun h =>
          (Finset.mem_compl.mp h) (Finset.mem_insert_self _ _)
    · show Disjoint (Finset.univ.image emb.site) (insert root (Finset.univ.image emb.site))ᶜ
      exact Finset.disjoint_left.mpr fun a ha hb =>
        (Finset.mem_compl.mp hb) (Finset.mem_insert_of_mem ha)
  cover := fun i => by
    by_cases h : i = root
    · exact ⟨_, List.mem_cons.mpr (Or.inl rfl), by simp [singleLocal, h]⟩
    by_cases h' : i ∈ Finset.univ.image emb.site
    · exact ⟨_, List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))), h'⟩
    · exact ⟨_, List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr
        (List.mem_cons.mpr (Or.inl rfl))))), by simp [restLocal, h, h']⟩
  root_mem := ⟨by simp, by simp [singleLocal], rfl⟩

end SmallProof

open SmallProof in
/-- **Small lengths.** -/
theorem small_sound [Fintype D] (hD : SelfDual D) (root : ι) {it : ITab} (e : Entry)
    (hit : itabOK e.sys.N it = true) (hchk : checkSys it e.sys e.certs = true)
    (hN : e.sys.N = Fintype.card ι) (hok : e.ok = true)
    (hm : e.info = smallMeta 2 ∨ (e.info = smallMeta 3 ∧ ∀ x ∈ D, weight x ≠ 2)) :
    ∀ sg k, k < e.sys.N / 2 → 0 ≤ Lcode D root e.sys.N sg k := by
  have hinfo : e.info.cap = none ∧ e.info.excl = [] ∧ e.info.marks = [.s1] ∧
      (e.info.minimum = 2 ∨ (e.info.minimum = 3 ∧ ∀ x ∈ D, weight x ≠ 2)) := by
    rcases hm with h | ⟨h, h'⟩ <;> rw [h]
    · exact ⟨rfl, rfl, rfl, Or.inl rfl⟩
    · exact ⟨rfl, rfl, rfl, Or.inr ⟨rfl, h'⟩⟩
  obtain ⟨hcap, hex, hmarks, hmin⟩ := hinfo
  obtain ⟨hlen, hpart, hrest, -, -, -⟩ := ok_spec hok
  rw [hmarks] at hlen hpart hrest
  obtain ⟨p0, p1, hps⟩ := List.length_eq_two.mp hlen
  rw [hps] at hpart hrest
  have h0 : singlePartOK p0 = true := by simpa [Mark.partOK] using hpart
  have h1 : restPartOK (e.sys.N - 1) p1 = true := by simpa [Mark.size] using hrest
  have hcR : ({root} : Finset ι)ᶜ.card = e.sys.N - 1 := by
    rw [Finset.card_compl, Finset.card_singleton, hN]
  rw [← hcR] at h1
  refine finish hD root e hit hchk hN hok hcap hex (by rcases hmin with h | ⟨h, -⟩ <;> omega)
    (twoMarking root e.sys p0 p1 hps h0 h1) ?_
  intro x hx hx0 hw
  obtain ⟨hev, hpos⟩ := weight_even_pos hD hx hx0
  rcases hmin with h | ⟨h, h'⟩ <;> rw [h] at hw
  · omega
  · exact h' x hx (by omega)

open SmallProof in
/-- **No tetrads.** -/
theorem tetradFree_sound [Fintype D] (hD : SelfDual D) (hred : Reduced D)
    (hfree : ∀ x ∈ D, weight x ≠ 4) (root : ι) {it : ITab} (e₁ e₂ e₃ : Entry)
    (hit : itabOK (Fintype.card ι) it = true)
    (hchk₁ : checkSys it e₁.sys e₁.certs = true) (hchk₂ : checkSys it e₂.sys e₂.certs = true)
    (hchk₃ : checkSys it e₃.sys e₃.certs = true)
    (hN₁ : e₁.sys.N = Fintype.card ι) (hN₂ : e₂.sys.N = Fintype.card ι)
    (hN₃ : e₃.sys.N = Fintype.card ι)
    (hok₁ : e₁.ok = true) (hok₂ : e₂.ok = true) (hok₃ : e₃.ok = true)
    (hm₁ : e₁.info = sixIn) (hm₂ : e₂.info = sixOut) (hm₃ : e₃.info = eightMeta) :
    ∀ sg k, k < Fintype.card ι / 2 → 0 ≤ Lcode D root (Fintype.card ι) sg k := by
  have hw6 : ∀ x ∈ D, x ≠ 0 → weight x < 6 → False := by
    intro x hx hx0 hw
    obtain ⟨hev, hpos⟩ := weight_even_pos hD hx hx0
    have h2 := hred.no2 x hx
    have h4 := hfree x hx
    omega
  by_cases hin : ∃ x ∈ D, weight x = 6 ∧ x root ≠ 0
  · -- a weight-six word through the root
    obtain ⟨x, hx, hw, hr⟩ := hin
    obtain ⟨emb, hlin, -, hroot⟩ := exists_embed hw root
    have hle := image_line_le hlin hx
    obtain ⟨hlen, hpart, hrest, -, -, -⟩ := ok_spec hok₁
    rw [hm₁] at hlen hpart hrest
    obtain ⟨p0, p1, hps⟩ := List.length_eq_two.mp hlen
    rw [hps] at hpart hrest
    have h0 : linePartOK true p0 = true := by simpa [sixIn, Mark.partOK] using hpart
    have h1 : restPartOK (e₁.sys.N - 6) p1 = true := by simpa [sixIn, Mark.size] using hrest
    have hcR : (Finset.univ.image emb.site)ᶜ.card = e₁.sys.N - 6 := by
      rw [Finset.card_compl, Embed.card_image, hN₁]
    rw [← hcR] at h1
    have := finish hD root e₁ (by rw [hN₁]; exact hit) hchk₁ hN₁ hok₁ (by rw [hm₁]; rfl)
      (by rw [hm₁]; rfl) (by rw [hm₁]; decide)
      (lineMarking hD root e₁.sys p0 p1 hps emb hle (hroot hr) h0 h1) (by rw [hm₁]; exact hw6)
    rwa [hN₁] at this
  by_cases hout : ∃ x ∈ D, weight x = 6
  · -- a weight-six word, none through the root
    obtain ⟨x, hx, hw⟩ := hout
    have hr : x root = 0 := by
      by_contra h
      exact hin ⟨x, hx, hw, h⟩
    obtain ⟨emb, hlin, himg, -⟩ := exists_embed hw root
    have hle := image_line_le hlin hx
    have hroot : root ∉ Finset.univ.image emb.site := by
      rw [himg]
      simp [hr]
    obtain ⟨hlen, hpart, hrest, -, -, -⟩ := ok_spec hok₂
    rw [hm₂] at hlen hpart hrest
    obtain ⟨p0, p1, p2, hps⟩ := List.length_eq_three.mp hlen
    rw [hps] at hpart hrest
    have h01 : singlePartOK p0 = true ∧ linePartOK false p1 = true := by
      simpa [sixOut, Mark.partOK] using hpart
    have h2 : restPartOK (e₂.sys.N - 7) p2 = true := by simpa [sixOut, Mark.size] using hrest
    have hcR : (insert root (Finset.univ.image emb.site))ᶜ.card = e₂.sys.N - 7 := by
      rw [Finset.card_compl, Finset.card_insert_of_notMem hroot, Embed.card_image, hN₂]
    rw [← hcR] at h2
    have := finish hD root e₂ (by rw [hN₂]; exact hit) hchk₂ hN₂ hok₂ (by rw [hm₂]; rfl)
      (by rw [hm₂]; rfl) (by rw [hm₂]; decide)
      (sixOutMarking hD root e₂.sys p0 p1 p2 hps emb hle hroot h01.1 h01.2 h2)
      (by rw [hm₂]; exact hw6)
    rwa [hN₂] at this
  · -- no weight-six word: minimum eight
    obtain ⟨hlen, hpart, hrest, -, -, -⟩ := ok_spec hok₃
    rw [hm₃] at hlen hpart hrest
    obtain ⟨p0, p1, hps⟩ := List.length_eq_two.mp hlen
    rw [hps] at hpart hrest
    have h0 : singlePartOK p0 = true := by simpa [eightMeta, Mark.partOK] using hpart
    have h1 : restPartOK (e₃.sys.N - 1) p1 = true := by simpa [eightMeta, Mark.size] using hrest
    have hcR : ({root} : Finset ι)ᶜ.card = e₃.sys.N - 1 := by
      rw [Finset.card_compl, Finset.card_singleton, hN₃]
    rw [← hcR] at h1
    have := finish hD root e₃ (by rw [hN₃]; exact hit) hchk₃ hN₃ hok₃ (by rw [hm₃]; rfl)
      (by rw [hm₃]; rfl) (by rw [hm₃]; decide) (twoMarking root e₃.sys p0 p1 hps h0 h1) (by
        rw [hm₃]
        intro x hx hx0 hw
        obtain ⟨hev, hpos⟩ := weight_even_pos hD hx hx0
        have h2 := hred.no2 x hx
        have h4 := hfree x hx
        have h6 : weight x ≠ 6 := fun h => hout ⟨x, hx, h⟩
        change weight x < 8 at hw
        omega)
    rwa [hN₃] at this

end Bound27
