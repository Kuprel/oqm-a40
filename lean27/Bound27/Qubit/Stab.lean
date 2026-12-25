import Bound27.Qubit.Strings

/-!
# From the stabilizer group to a Hermitian self-orthogonal code over `𝔽₄`

For a stabilizer group `G` invariant under the cycle `X → Y → Z → X`:

* the labels of its elements form an `𝔽₄`-linear code `code G` (closed under addition by
  the product rule, under multiplication by `ω` by the cycle);
* the element with label `x` is `i^{wt x} P(x)` (`sign_mem`, `mem_iff`): this is where the
  cycle fixes the signs;
* the code is Hermitian self-orthogonal (`code_iso`), because the elements commute;
* the group is the image of the code, so it has as many elements as the code
  (`card_eq`).
-/

namespace Bound27.Qubit
open Matrix Theory.HermitianCode Finset

noncomputable section

variable {n : ℕ} (G : Stabilizer n)

namespace Stabilizer

theorem signed_P {g : Op n} (hg : g ∈ G.S) : ∃ x : Fin n → Letter, g = P x ∨ g = -P x := by
  obtain ⟨s, hs⟩ := G.signed_pauli g hg
  exact ⟨toL ∘ s, by rw [← pauliString_eq]; exact hs⟩

theorem sq_eq_one {g : Op n} (hg : g ∈ G.S) : g * g = 1 := by
  obtain ⟨x, rfl | rfl⟩ := G.signed_P hg
  · exact P_sq x
  · rw [neg_mul_neg, P_sq]

theorem not_both {M : Op n} (h1 : M ∈ G.S) (h2 : -M ∈ G.S) : False := by
  have := G.mul_mem _ h1 _ h2
  rw [mul_neg, G.sq_eq_one h1] at this
  exact G.neg_one_not_mem this

theorem scalar_mem {c : ℂ} (h : c • (1 : Op n) ∈ G.S) : c = 1 := by
  obtain ⟨x, hx | hx⟩ := G.signed_P h
  · have e : c • P 0 = (1 : ℂ) • P x := by rw [P_zero, one_smul]; exact hx
    exact (smul_P_inj e one_ne_zero).2
  · have e : c • P 0 = (-1 : ℂ) • P x := by rw [P_zero, neg_one_smul]; exact hx
    have hc := (smul_P_inj e (by norm_num)).2
    subst hc
    exact absurd (by simpa using h) G.neg_one_not_mem

end Stabilizer

/-- The labels of the elements of the stabilizer group. -/
def codeSet : Set (Fin n → Letter) := {x | P x ∈ G.S ∨ -P x ∈ G.S}

namespace Stabilizer

theorem codeSet_of_mem {g : Op n} (hg : g ∈ G.S) :
    ∃ x ∈ codeSet G, g = P x ∨ g = -P x := by
  obtain ⟨x, hx⟩ := G.signed_P hg
  refine ⟨x, ?_, hx⟩
  rcases hx with rfl | rfl
  · exact Or.inl hg
  · exact Or.inr hg

/-- Some sign `ε = ±1` puts `ε P x` in the group. -/
theorem exists_sign {x : Fin n → Letter} (hx : x ∈ codeSet G) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ ε • P x ∈ G.S := by
  rcases hx with h | h
  · exact ⟨1, Or.inl rfl, by rwa [one_smul]⟩
  · exact ⟨-1, Or.inr rfl, by rwa [neg_one_smul]⟩

theorem add_mem' {x y : Fin n → Letter} (hx : x ∈ codeSet G) (hy : y ∈ codeSet G) :
    x + y ∈ codeSet G := by
  obtain ⟨ε, hε, hεx⟩ := G.exists_sign hx
  obtain ⟨δ, hδ, hδy⟩ := G.exists_sign hy
  have hm := G.mul_mem _ hεx _ hδy
  obtain ⟨z, hz, hz'⟩ := G.codeSet_of_mem hm
  rw [smul_mul_smul_comm, P_mul, smul_smul] at hm hz'
  have hd : ∀ e : ℂ, (e = 1 ∨ e = -1) → e ≠ 0 := by
    rintro e (rfl | rfl) <;> norm_num
  rcases hz' with h | h
  · have := (smul_P_inj (h.trans (one_smul ℂ (P z)).symm) one_ne_zero).1
    rw [this]; exact hz
  · have := (smul_P_inj (h.trans (neg_one_smul ℂ (P z)).symm) (by norm_num)).1
    rw [this]; exact hz

theorem rot_mem' (hcyc : CycleInvariant G) {x : Fin n → Letter} (hx : x ∈ codeSet G) :
    rot • x ∈ codeSet G := by
  have h := hcyc (fromL ∘ x)
  rw [← P_eq_pauliString, cycle_eq] at h
  rcases hx with hx | hx
  · exact Or.inl (h.1 hx)
  · exact Or.inr (h.2 hx)

end Stabilizer

/-- The code of a cycle-invariant stabilizer group: the labels of its elements. -/
def code (hcyc : CycleInvariant G) : Code (Fin n) where
  carrier := codeSet G
  add_mem' := G.add_mem'
  zero_mem' := Or.inl (by rw [P_zero]; exact G.one_mem)
  smul_mem' a x hx := by
    have h0 : (0 : Fin n → Letter) ∈ codeSet G := Or.inl (by rw [P_zero]; exact G.one_mem)
    rcases letter_cases a with rfl | rfl | rfl | rfl
    · rw [zero_smul]; exact h0
    · rw [one_smul]; exact hx
    · exact G.rot_mem' hcyc hx
    · rw [pow_two, mul_smul]; exact G.rot_mem' hcyc (G.rot_mem' hcyc hx)

variable {G}

theorem mem_code {hcyc : CycleInvariant G} {x : Fin n → Letter} :
    x ∈ code G hcyc ↔ P x ∈ G.S ∨ -P x ∈ G.S := Iff.rfl

namespace Stabilizer

theorem rot_smul_mem (hcyc : CycleInvariant G) {x : Fin n → Letter} {ε : ℂ}
    (hε : ε = 1 ∨ ε = -1) (h : ε • P x ∈ G.S) : ε • P (rot • x) ∈ G.S := by
  have hc := hcyc (fromL ∘ x)
  rw [← P_eq_pauliString, cycle_eq] at hc
  rcases hε with rfl | rfl
  · rw [one_smul] at h ⊢; exact hc.1 h
  · rw [neg_one_smul] at h ⊢; exact hc.2 h

/-- **The signs.** The element with label `x` is `i^{wt x} P(x)`. -/
theorem sign_mem (hcyc : CycleInvariant G) {x : Fin n → Letter} (hx : x ∈ code G hcyc) :
    Complex.I ^ weight x • P x ∈ G.S := by
  obtain ⟨ε, hε, h⟩ := G.exists_sign hx
  have h1 := G.rot_smul_mem hcyc hε h
  have h2 := G.rot_smul_mem hcyc hε h1
  have hm := G.mul_mem _ h _ h1
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  rw [smul_mul_smul_comm, hεε, one_smul, P_mul_rot] at hm
  rw [smul_smul, ← pow_two] at h2
  have hs := G.mul_mem _ hm _ h2
  rw [smul_mul_smul_comm, P_sq] at hs
  have he := G.scalar_mem hs
  have : Complex.I ^ weight x = ε := by
    calc Complex.I ^ weight x = Complex.I ^ weight x * ε * ε := by rw [mul_assoc, hεε, mul_one]
      _ = ε := by rw [he, one_mul]
  rw [this]; exact h

/-- **Self-orthogonality.** -/
theorem code_iso (hcyc : CycleInvariant G) : Isotropic (code G hcyc) := by
  have hε : ∀ x ∈ code G hcyc, ∀ y ∈ code G hcyc, εZ (inner x y) = 1 := by
    intro x hx y hy
    have gx := G.sign_mem hcyc hx
    have gy := G.sign_mem hcyc hy
    have h1 := G.mul_mem _ gx _ gy
    have h2 := G.mul_mem _ gy _ gx
    have e : (Complex.I ^ weight y • P y) * (Complex.I ^ weight x • P x) =
        (εZ (Theory.HermitianCode.inner x y) : ℂ) •
          ((Complex.I ^ weight x • P x) * (Complex.I ^ weight y • P y)) := by
      rw [smul_mul_smul_comm, smul_mul_smul_comm, P_comm x y, smul_smul, smul_smul]
      congr 1
      ring
    rw [e] at h2
    by_contra hne
    have hm : εZ (Theory.HermitianCode.inner x y) = -1 :=
      (εZ_cases _).resolve_left hne
    rw [hm, Int.cast_neg, Int.cast_one, neg_one_smul] at h2
    exact G.not_both h1 h2
  intro x hx y hy
  have a := hε x hx y hy
  have b := hε (rot • x) ((code G hcyc).smul_mem rot hx) y hy
  rw [Theory.HermitianCode.inner_smul_left] at b
  have key : ∀ z : Letter, εZ z = 1 → εZ (rot ^ 2 * z) = 1 → z = 0 := by decide +kernel
  exact key _ a b

theorem even_weight' (hcyc : CycleInvariant G) {x : Fin n → Letter} (hx : x ∈ code G hcyc) :
    2 * (weight x / 2) = weight x :=
  even_weight (G.code_iso hcyc) ⟨x, hx⟩

theorem I_pow_sign (hcyc : CycleInvariant G) {x : Fin n → Letter} (hx : x ∈ code G hcyc) :
    Complex.I ^ weight x = 1 ∨ Complex.I ^ weight x = -1 := by
  rw [← G.even_weight' hcyc hx, pow_mul, Complex.I_sq]
  exact neg_one_pow_eq_or ℂ _

/-- Every element of the group is `i^{wt x} P(x)` for its label `x`. -/
theorem mem_eq (hcyc : CycleInvariant G) {g : Op n} (hg : g ∈ G.S) :
    ∃ x ∈ code G hcyc, g = Complex.I ^ weight x • P x := by
  obtain ⟨x, hx, hgx⟩ := G.codeSet_of_mem hg
  refine ⟨x, hx, ?_⟩
  have hs := G.sign_mem hcyc hx
  rcases G.I_pow_sign hcyc hx with h | h <;> rw [h] at hs ⊢ <;> rcases hgx with rfl | rfl
  · rw [one_smul]
  · rw [one_smul] at hs; exact absurd hg (fun h' => G.not_both hs h')
  · rw [neg_one_smul] at hs; exact absurd hs (fun h' => G.not_both hg h')
  · rw [neg_one_smul]

end Stabilizer

/-- The labels in the code are exactly the image of the group. -/
theorem S_eq_image (hcyc : CycleInvariant G) [DecidableEq (Op n)]
    [DecidablePred (· ∈ code G hcyc)] :
    G.S = (univ.filter (· ∈ code G hcyc)).image (fun x => Complex.I ^ weight x • P x) := by
  ext g
  simp only [mem_image, mem_filter, mem_univ, true_and]
  constructor
  · intro hg
    obtain ⟨x, hx, rfl⟩ := G.mem_eq hcyc hg
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact G.sign_mem hcyc hx

theorem I_pow_ne_zero (k : ℕ) : Complex.I ^ k ≠ 0 := pow_ne_zero _ Complex.I_ne_zero

theorem card_eq (hcyc : CycleInvariant G) [Fintype (code G hcyc)] :
    G.S.card = Fintype.card (code G hcyc) := by
  classical
  rw [S_eq_image hcyc, card_image_of_injOn]
  · rw [Fintype.card_subtype]
  · intro x _ y _ hxy
    exact (smul_P_inj hxy (I_pow_ne_zero _)).1

end

end Bound27.Qubit
