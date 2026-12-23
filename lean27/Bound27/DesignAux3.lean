import Bound27.DesignAux1

/-!
# Triangular families and the orthogonal space

A triangular family of code lists is linearly independent. If the rows are
isotropic, the representatives orthogonal to the rows, and the two lists
together have `n - k` members (`k` rows), they span the whole orthogonal space
of the row span, which has dimension at most `n - k`.
-/

namespace Bound27.DesignAux
open Theory.HermitianCode Check Design

variable {n : ℕ}

/-- The orthogonal space of `U` for the Hermitian form. -/
def orth (U : Submodule Letter (Fin n → Letter)) : Submodule Letter (Fin n → Letter) where
  carrier := {y | ∀ u ∈ U, inner u y = 0}
  add_mem' := by
    intro y z hy hz u hu
    rw [Theory.HermitianCode.inner_add_right, hy u hu, hz u hu, add_zero]
  zero_mem' := by intro u _; simp [Theory.HermitianCode.inner]
  smul_mem' := by
    intro a y hy u hu
    rw [Theory.HermitianCode.inner_smul_right, hy u hu, mul_zero]

lemma finrank_orth_add (U : Submodule Letter (Fin n → Letter)) :
    Module.finrank Letter (orth U) + Module.finrank Letter U ≤ n := by
  classical
  let B : LinearMap.BilinForm Letter (Fin n → Letter) := dotProductBilin Letter Letter
  have hn : B.Nondegenerate := by
    constructor
    · intro x e
      funext i
      have q : x ⬝ᵥ Pi.single i 1 = 0 := e (Pi.single i 1)
      simpa [dotProduct_single] using q
    · intro x e
      funext i
      have q : Pi.single i 1 ⬝ᵥ x = 0 := e (Pi.single i 1)
      simpa [single_dotProduct] using q
  let f : orth U → B.orthogonal U := fun y => ⟨fun i => y.val i ^ 2, by
    apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
    intro u hu
    change u ⬝ᵥ (fun i => y.val i ^ 2) = 0
    have h1 : inner (y.val) u = (inner u y.val) ^ 2 := inner_flip u y.val
    rw [y.property u hu] at h1
    have h2 : u ⬝ᵥ (fun i => y.val i ^ 2) = inner y.val u := by
      unfold Theory.HermitianCode.inner dotProduct
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [h2, h1]
    ring⟩
  have inj : Function.Injective f := by
    intro x y e
    ext1
    funext i
    have p : x.val i ^ 2 = y.val i ^ 2 := congrFun (congrArg Subtype.val e) i
    rw [← fourth (x.val i), p, fourth]
  have hc := Fintype.card_le_of_injective f inj
  rw [Module.card_eq_pow_finrank (K := Letter) (V := orth U),
    Module.card_eq_pow_finrank (K := Letter) (V := B.orthogonal U),
    letters_card, Nat.pow_le_pow_iff_right (by decide : 1 < 4),
    LinearMap.BilinForm.finrank_orthogonal hn, Module.finrank_pi, Fintype.card_fin] at hc
  have hU : Module.finrank Letter U ≤ n := by
    have := Submodule.finrank_le U
    rwa [Module.finrank_pi, Fintype.card_fin] at this
  omega

lemma range_get_eq (l : List (List ℕ)) :
    Set.range (fun a : Fin l.length => vec n (l.get a)) = vec n '' {v | v ∈ l} := by
  ext x
  simp only [Set.mem_range, Set.mem_image]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨l.get a, List.get_mem l a, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨a, rfl⟩ := List.get_of_mem hv
    exact ⟨a, rfl⟩

lemma triangular_indep (fam : List (List ℕ)) (piv : List ℕ) (hp : ∀ c ∈ piv, c < n)
    (h : triangular fam piv = true) :
    LinearIndependent Letter (fun a : Fin fam.length => vec n (fam.get a)) := by
  induction fam generalizing piv with
  | nil =>
    have : IsEmpty (Fin ([] : List (List ℕ)).length) := ⟨fun a => Fin.elim0 a⟩
    exact linearIndependent_empty_type
  | cons v vs ih =>
    cases piv with
    | nil => simp [triangular] at h
    | cons c cs =>
      simp only [triangular, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
      obtain ⟨⟨hv, hvs⟩, ht⟩ := h
      have hc : c < n := hp c List.mem_cons_self
      have ih' := ih cs (fun c' hc' => hp c' (List.mem_cons_of_mem _ hc')) ht
      have e : (fun a : Fin (v :: vs).length => vec n ((v :: vs).get a)) =
          Fin.cons (vec n v) (fun a : Fin vs.length => vec n (vs.get a)) := by
        funext a; cases a using Fin.cases <;> rfl
      rw [e, linearIndependent_finCons]
      refine ⟨ih', ?_⟩
      intro hmem
      let π : (Fin n → Letter) →ₗ[Letter] Letter := LinearMap.proj (⟨c, hc⟩ : Fin n)
      have hle : Submodule.span Letter (Set.range fun a : Fin vs.length => vec n (vs.get a)) ≤
          LinearMap.ker π := by
        rw [Submodule.span_le]
        rintro _ ⟨a, rfl⟩
        have h0 := hvs _ (List.get_mem vs a)
        simp only [SetLike.mem_coe, LinearMap.mem_ker, π, LinearMap.proj_apply, vec]
        rw [h0]; rfl
      have h1 := hle hmem
      simp only [LinearMap.mem_ker, π, LinearMap.proj_apply, vec] at h1
      rw [hv] at h1
      exact one_ne_zero h1

lemma triangular_take (l1 l2 : List (List ℕ)) (piv : List ℕ)
    (h : triangular (l1 ++ l2) piv = true) : triangular l1 (piv.take l1.length) = true := by
  induction l1 generalizing piv with
  | nil => simp [triangular]
  | cons v vs ih =>
    cases piv with
    | nil => simp [triangular] at h
    | cons c cs =>
      simp only [List.cons_append, triangular, Bool.and_eq_true, List.all_append] at h
      simp only [List.length_cons, List.take_succ_cons, triangular, Bool.and_eq_true]
      exact ⟨⟨h.1.1, h.1.2.1⟩, ih cs h.2⟩

lemma finrank_spanV (l : List (List ℕ)) (piv : List ℕ) (hp : ∀ c ∈ piv, c < n)
    (h : triangular l piv = true) : Module.finrank Letter (spanV n l) = l.length := by
  unfold spanV
  rw [← range_get_eq, finrank_span_eq_card (triangular_indep l piv hp h), Fintype.card_fin]

lemma inner_span_left (l : List (List ℕ)) (y : Fin n → Letter)
    (h : ∀ a ∈ l, inner (vec n a) y = 0) : ∀ u ∈ spanV n l, inner u y = 0 := by
  intro u hu
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    exact h a ha
  | zero => simp [Theory.HermitianCode.inner]
  | add x z _ _ hx hz => rw [Theory.HermitianCode.inner_add_left, hx, hz, add_zero]
  | smul a x _ hx => rw [Theory.HermitianCode.inner_smul_left, hx, mul_zero]

lemma spanV_append (l1 l2 : List (List ℕ)) :
    spanV n (l1 ++ l2) = spanV n l1 ⊔ spanV n l2 := by
  unfold spanV
  rw [← Submodule.span_union, ← Set.image_union]
  congr 2
  ext v; simp

/-- **The rows and representatives span the orthogonal space.** -/
lemma orth_decomp (rows reps : List (List ℕ)) (piv : List ℕ) (hp : ∀ c ∈ piv, c < n)
    (htri : triangular (rows ++ reps) piv = true)
    (hiso : ∀ a ∈ rows, ∀ b ∈ rows, inner (vec n a) (vec n b) = 0)
    (horth : ∀ a ∈ rows, ∀ b ∈ reps, inner (vec n a) (vec n b) = 0)
    (hdim : reps.length + 2 * rows.length = n) (y : Fin n → Letter)
    (hy : y ∈ orth (spanV n rows)) :
    ∃ u0 ∈ spanV n rows, ∃ z ∈ spanV n reps, y = u0 + z := by
  have hk := finrank_spanV rows (piv.take rows.length)
    (fun c hc => hp c (List.mem_of_mem_take hc)) (triangular_take rows reps piv htri)
  have hS := finrank_spanV (rows ++ reps) piv hp htri
  have hle : spanV n (rows ++ reps) ≤ orth (spanV n rows) := by
    unfold spanV
    rw [Submodule.span_le]
    rintro _ ⟨b, hb, rfl⟩
    intro u hu
    refine inner_span_left rows _ (fun a ha => ?_) u hu
    rcases List.mem_append.mp hb with hb | hb
    · exact hiso a ha b hb
    · exact horth a ha b hb
  have hfo := finrank_orth_add (spanV n rows)
  have heq : spanV n (rows ++ reps) = orth (spanV n rows) := by
    apply Submodule.eq_of_le_of_finrank_le hle
    rw [hS, List.length_append]
    omega
  rw [← heq, spanV_append, Submodule.mem_sup] at hy
  obtain ⟨u0, hu0, z, hz, rfl⟩ := hy
  exact ⟨u0, hu0, z, hz, rfl⟩

/-- The number of words of a code of dimension `k`. -/
lemma card_span (U : Submodule Letter (Fin n → Letter)) [DecidablePred (· ∈ U)] :
    (Finset.univ.filter fun u => u ∈ U).card = 4 ^ Module.finrank Letter U := by
  classical
  rw [← letters_card, ← Module.card_eq_pow_finrank (K := Letter) (V := U)]
  rw [Fintype.card_subtype]

/-! ## Lists that enumerate a finite set -/

lemma nodup_of_cover {α : Type*} [DecidableEq α] (l : List α) (s : Finset α)
    (hs : ∀ x ∈ s, x ∈ l) (hlen : l.length ≤ s.card) : l.Nodup := by
  have h1 : s.card ≤ l.toFinset.card :=
    Finset.card_le_card (fun x hx => List.mem_toFinset.mpr (hs x hx))
  rw [List.card_toFinset] at h1
  have h2 : l.dedup = l := (List.dedup_sublist l).eq_of_length (by
    have := (List.dedup_sublist l).length_le
    omega)
  rw [← h2]
  exact List.nodup_dedup l

lemma length_filter_eq_sum {α : Type*} (l : List α) (Q : α → Prop) [DecidablePred Q] :
    (l.filter fun x => decide (Q x)).length = (l.map fun x => if Q x then 1 else 0).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : Q a
    · simp [h, ih]; ring
    · simp [h, ih]

lemma card_filter_list {α : Type*} [Fintype α] [DecidableEq α] (l : List α) (P : α → Prop)
    [DecidablePred P] (hnd : l.Nodup) (hmem : ∀ x, P x ↔ x ∈ l) (Q : α → Prop)
    [DecidablePred Q] :
    (Finset.univ.filter fun x => P x ∧ Q x).card = (l.map fun x => if Q x then 1 else 0).sum := by
  have e : (Finset.univ.filter fun x => P x ∧ Q x) = (l.filter fun x => decide (Q x)).toFinset := by
    ext x
    simp [hmem]
  rw [e, List.toFinset_card_of_nodup (hnd.filter _), length_filter_eq_sum]

end Bound27.DesignAux
