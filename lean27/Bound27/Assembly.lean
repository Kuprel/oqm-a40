import Bound27.Main
import Bound27.Small
import Bound27.Tree

/-!
# One length at a time

A `Plan` for reduced codes on `N` sites lists the systems of each kind: direct ones
(minimum four), all-marked ones, the two for a root in a lone `D₄`, the three for a code
with no tetrad (24 sites), and the case trees for a root in no tetrad. `Plan.ok` is decided
by the kernel: every layout on `N` sites is covered, the trees pass. The systems' own
checks (`Entry.ok`, `checkSys`) and the designs' coset checks come as hypotheses, from the
data modules.

`plan_sound` gives `ReducedBound N`; `small_bound` gives `SmallBound N` from the system of
a small length.
-/

namespace Bound27
open Theory.HermitianCode Check Design

structure Plan where
  direct : List Entry
  allm : List Entry
  lone : List Entry
  tfree : List Entry
  es0 : List Entry
  designs : List (Data × Part)
  esD : List DEntry
  nodes : List TNode
  tops : List TTop

/-- The layouts that a direct system need not cover. -/
def Plan.skip (P : Plan) (ℓ : Layout) : Bool :=
  P.allm.any (·.info.allMarked ℓ) ||
  (!P.lone.isEmpty && ℓ == Bound27.lone) ||
  (!P.tfree.isEmpty && ℓ == ⟨none, []⟩) ||
  P.tops.any fun t => ℓ.root == none && decide (ℓ.others.Perm (t.others.flatMap Mark.blocks))

/-- Coverage and the trees. -/
def Plan.ok (N : ℕ) (P : Plan) : Bool :=
  coverExcept N (P.direct.map Entry.info) P.skip &&
  treeOK N P.designs P.esD P.nodes && P.tops.all (·.ok N P.designs P.es0 P.nodes)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : Code ι}

/-! ## Helpers -/

theorem layout_beq_congr {ℓ ℓ' ℓ₀ : Layout} (h0 : ℓ₀.others = []) (hr : ℓ.root = ℓ'.root)
    (hp : ℓ.others.Perm ℓ'.others) : (ℓ == ℓ₀) = (ℓ' == ℓ₀) := by
  obtain ⟨r, os⟩ := ℓ
  obtain ⟨r', os'⟩ := ℓ'
  obtain ⟨r0, os0⟩ := ℓ₀
  simp only at h0 hr hp
  subst h0 hr
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  simp only [Layout.mk.injEq]
  constructor
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, List.perm_nil.mp hp.symm⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, List.perm_nil.mp hp⟩

theorem Plan.skip_perm (P : Plan) (ℓ ℓ' : Layout) (hr : ℓ.root = ℓ'.root)
    (hp : ℓ.others.Perm ℓ'.others) : P.skip ℓ = P.skip ℓ' := by
  have h1 : ∀ e : Entry, e.info.allMarked ℓ = e.info.allMarked ℓ' :=
    fun e => Meta.allMarked_perm e.info hr hp
  have h4 : ∀ t : TTop, (ℓ.root == none && decide (ℓ.others.Perm (t.others.flatMap Mark.blocks))) =
      (ℓ'.root == none && decide (ℓ'.others.Perm (t.others.flatMap Mark.blocks))) := by
    intro t
    rw [hr]
    congr 1
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
    exact ⟨fun h => hp.symm.trans h, fun h => hp.trans h⟩
  simp only [Plan.skip, h1, h4, layout_beq_congr (ℓ₀ := Bound27.lone) rfl hr hp,
    layout_beq_congr (ℓ₀ := ⟨none, []⟩) rfl hr hp]

theorem not_mem_of_root_none {ι : Type*} [Fintype ι] [DecidableEq ι] {D : Code ι}
    (F : BlockFamily D) (root : ι) (h : (layoutOf F root).root = none) :
    ∀ b ∈ F.blocks, root ∉ bsites b := by
  intro b hb hr
  cases hf : F.blocks.find? (fun b => decide (root ∈ bsites b)) with
  | none =>
    have := List.find?_eq_none.mp hf b hb
    simp [hr] at this
  | some rb => simp [layoutOf, hf] at h

theorem others_of_root_none {ι : Type*} [Fintype ι] [DecidableEq ι] {D : Code ι}
    (F : BlockFamily D) (root : ι) (h : (layoutOf F root).root = none) :
    (layoutOf F root).others = F.blocks.map (·.1) := by
  have hf : F.blocks.filter (fun b => decide (root ∉ bsites b)) = F.blocks :=
    List.filter_eq_self.mpr fun b hb => by simpa using not_mem_of_root_none F root h b hb
  show (F.blocks.filter _).map _ = _
  rw [hf]

/-- **A plan that passes bounds every reduced code of its length.** -/
theorem plan_sound (N : ℕ) {it : ITab} (P : Plan) (hit : itabOK N it = true)
    (hok : P.ok N = true)
    (hE : ∀ e ∈ P.direct ++ P.allm ++ P.lone ++ P.tfree ++ P.es0,
      e.sys.N = N ∧ e.ok = true ∧ checkSys it e.sys e.certs = true)
    (hD : ∀ e ∈ P.esD, e.sys.N = N ∧ checkSys it e.sys e.certs = true)
    (hdes : ∀ d ∈ P.designs,
      shapeOK d.1 d.2 = true ∧ repsOK d.1 d.2 0 (4 ^ d.1.reps.length) = true)
    (hlone : P.lone = [] ∨ ∃ e₁ e₂, P.lone = [e₁, e₂] ∧ e₁.info = loneW6 ∧ e₂.info = loneFree)
    (htf : P.tfree = [] ∨ ∃ e₁ e₂ e₃, P.tfree = [e₁, e₂, e₃] ∧ e₁.info = sixIn ∧
      e₂.info = sixOut ∧ e₃.info = eightMeta) :
    ReducedBound N := by
  unfold ReducedBound
  intro ι _ _ D _ hSD hred hcard root sg k hk
  obtain ⟨F⟩ := blockFamily hred
  subst hcard
  unfold Plan.ok at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨hcov, htree⟩, htops⟩ := hok
  have hEd : ∀ e ∈ P.direct, e.sys.N = Fintype.card ι ∧ e.ok = true ∧
      checkSys it e.sys e.certs = true := fun e he => hE e (by simp [he])
  have hEa : ∀ e ∈ P.allm, e.sys.N = Fintype.card ι ∧ e.ok = true ∧
      checkSys it e.sys e.certs = true := fun e he => hE e (by simp [he])
  have hEl : ∀ e ∈ P.lone, e.sys.N = Fintype.card ι ∧ e.ok = true ∧
      checkSys it e.sys e.certs = true := fun e he => hE e (by simp [he])
  have hEt : ∀ e ∈ P.tfree, e.sys.N = Fintype.card ι ∧ e.ok = true ∧
      checkSys it e.sys e.certs = true := fun e he => hE e (by simp [he])
  have hE0 : ∀ e ∈ P.es0, e.sys.N = Fintype.card ι ∧ e.ok = true ∧
      checkSys it e.sys e.certs = true := fun e he => hE e (by simp [he])
  cases hsk : P.skip (layoutOf F root) with
  | false =>
    exact direct_cover hSD hred F root P.direct P.skip hit (fun e he => (hEd e he).2.2)
      (fun e he => (hEd e he).1) (fun e he => (hEd e he).2.1) hcov (Plan.skip_perm P) hsk sg k hk
  | true =>
    simp only [Plan.skip, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, beq_iff_eq,
      decide_eq_true_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hsk
    rcases hsk with ((⟨e, he, ha⟩ | ⟨hne, hl⟩) | ⟨hne, hl⟩) | ⟨t, ht, hr, hp⟩
    · obtain ⟨hN, hok, hchk⟩ := hEa e he
      have := allMarked_sound hSD hred F root e (by rw [hN]; exact hit) hchk hN hok ha sg k
        (by rw [hN]; exact hk)
      rwa [hN] at this
    · rcases hlone with h | ⟨e₁, e₂, h, hm₁, hm₂⟩
      · exact absurd h hne
      · have h₁ : e₁ ∈ P.lone := by simp [h]
        have h₂ : e₂ ∈ P.lone := by simp [h]
        exact lone_sound hSD hred F root e₁ e₂ hit (hEl e₁ h₁).2.2 (hEl e₂ h₂).2.2 (hEl e₁ h₁).1
          (hEl e₂ h₂).1 (hEl e₁ h₁).2.1 (hEl e₂ h₂).2.1 hm₁ hm₂ hl sg k hk
    · rcases htf with h | ⟨e₁, e₂, e₃, h, hm₁, hm₂, hm₃⟩
      · exact absurd h hne
      · have h₁ : e₁ ∈ P.tfree := by simp [h]
        have h₂ : e₂ ∈ P.tfree := by simp [h]
        have h₃ : e₃ ∈ P.tfree := by simp [h]
        have hr : (layoutOf F root).root = none := by rw [hl]
        have hnil : F.blocks = [] := by
          have := others_of_root_none F root hr
          rw [hl] at this
          exact List.map_eq_nil_iff.mp this.symm
        have hfree : ∀ x ∈ D, weight x ≠ 4 := by
          intro x hx wx
          obtain ⟨b, hb, -⟩ := F.complete x hx wx
          rw [hnil] at hb
          simp at hb
        exact tetradFree_sound hSD hred hfree root e₁ e₂ e₃ hit (hEt e₁ h₁).2.2 (hEt e₂ h₂).2.2
          (hEt e₃ h₃).2.2 (hEt e₁ h₁).1 (hEt e₂ h₂).1 (hEt e₃ h₃).1 (hEt e₁ h₁).2.1
          (hEt e₂ h₂).2.1 (hEt e₃ h₃).2.1 hm₁ hm₂ hm₃ sg k hk
    · have hroot := not_mem_of_root_none F root hr
      have hlay : (F.blocks.map (·.1)).Perm (t.others.flatMap Mark.blocks) := by
        rw [← others_of_root_none F root hr]
        exact hp
      exact singleton_sound hSD hred F root hroot P.designs P.es0 P.esD P.nodes t hit
        (fun e he => (hE0 e he).2.2) (fun e he => (hE0 e he).1) (fun e he => (hD e he).2)
        (fun e he => (hD e he).1) hdes htree (List.all_eq_true.mp htops t ht) hlay sg k hk

/-- **A small length.** -/
theorem small_bound (N m : ℕ) {it : ITab} (e : Entry) (hit : itabOK N it = true)
    (hN : e.sys.N = N) (hok : e.ok = true) (hchk : checkSys it e.sys e.certs = true)
    (hm : e.info = smallMeta m) (hm2 : m = 2 ∨ (m = 3 ∧ N ≠ 2)) :
    SmallBound N := by
  unfold SmallBound
  intro ι _ _ D _ hD hw hcard root sg k hk
  have hm' : e.info = smallMeta 2 ∨ (e.info = smallMeta 3 ∧ ∀ x ∈ D, weight x ≠ 2) := by
    rcases hm2 with rfl | ⟨rfl, hN2⟩
    · exact Or.inl hm
    · refine Or.inr ⟨hm, ?_⟩
      rcases hw with h | h
      · exact absurd h hN2
      · exact h
  have := small_sound hD root e (by rw [hN]; exact hit) hchk (hN.trans hcard.symm) hok hm' sg k
    (by rw [hN]; exact hk)
  rwa [hN] at this

/-- No self-dual code has odd length. -/
theorem small_odd (N : ℕ) (hN : N % 2 = 1) : SmallBound N := by
  unfold SmallBound
  intro ι _ _ D _ hD _ hcard
  exfalso
  have := hD.half
  omega

theorem reduced_odd (N : ℕ) (hN : N % 2 = 1) : ReducedBound N := by
  unfold ReducedBound
  intro ι _ _ D _ hD _ hcard
  exfalso
  have := hD.half
  omega

/-- No code with a root has length zero. -/
theorem small_zero : SmallBound 0 := by
  unfold SmallBound
  intro ι _ _ D _ _ _ hcard root
  exfalso
  have := Fintype.card_pos_iff.mpr ⟨root⟩
  omega

end Bound27
