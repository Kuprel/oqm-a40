import Bound27.CheckSoundSem

/-!
# The walk over a row tree

`rowsT` lists the rows of a tree with their positions, top part first. When
the walk reports a valid tree, its value is `∑ λ ∏ tab_p[j_p]` mapped by any
map `φ` that turns the walk's operations into ring operations, its count is
`∑ |λ|`, and every row has one position in range per part and a multiplier
that passes `ok`.
-/

namespace Bound27.Check
open Finset

mutual
def rowsT : RTree → List (ℤ × List ℕ)
  | .leaf rs => rs.map fun r => (r.2, [r.1])
  | .node ks => rowsK ks
def rowsK : List (ℕ × RTree) → List (ℤ × List ℕ)
  | [] => []
  | k :: ks => (rowsT k.2).map (fun x => (x.1, k.1 :: x.2)) ++ rowsK ks
end

theorem headD_drop {α : Type*} (l : List α) (n : ℕ) (d : α) : (l.drop n).headD d = l.getD n d := by
  induction l generalizing n with
  | nil => simp
  | cons a l ih =>
      rcases n with _ | n
      · simp
      · simp

section Walk

variable {α : Type} {R : Type*} [CommRing R]

/-- `∏_p φ (tab_p[j_p])`, tables and positions top part first. -/
def tprodF (zero : α) (φ : α → R) : List (List α) → List ℕ → R
  | t :: ts, j :: js => φ (t.getD j zero) * tprodF zero φ ts js
  | _, _ => 1

/-- `φ` turns the operations of the walk into ring operations. -/
structure WalkHom (mul add : α → α → α) (zero : α) (sm : ℤ → α → α) (φ : α → R) : Prop where
  mul : ∀ a b, φ (mul a b) = φ a * φ b
  add : ∀ a b, φ (add a b) = φ a + φ b
  zero : φ zero = 0
  sm : ∀ z a, φ (sm z a) = z * φ a

variable {mul add : α → α → α} {zero : α} {sm : ℤ → α → α} {φ : α → R}

theorem walkL_spec (hφ : WalkHom mul add zero sm φ) (ok : ℤ → Bool) (full : List α) (np : ℕ) :
    ∀ (cur : ℕ) (rs : List (ℕ × ℤ)),
      (walkL mul add zero sm ok (full.drop cur) np cur rs).2.2 = true →
      φ (walkL mul add zero sm ok (full.drop cur) np cur rs).1 =
          (rs.map fun r => (r.2 : R) * φ (full.getD r.1 zero)).sum ∧
        (walkL mul add zero sm ok (full.drop cur) np cur rs).2.1 = (rs.map fun r => r.2.natAbs).sum ∧
        ∀ r ∈ rs, r.1 < np ∧ ok r.2 = true
  | cur, [] => by simp [walkL, hφ.zero]
  | cur, r :: rs => by
      intro h
      simp only [walkL] at h ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
      have hd : (full.drop cur).drop (r.1 - cur) = full.drop r.1 := by
        rw [List.drop_drop]; congr 1; omega
      rw [hd] at h4 ⊢
      obtain ⟨e1, e2, e3⟩ := walkL_spec hφ ok full np r.1 rs h4
      refine ⟨?_, ?_, ?_⟩
      · rw [hφ.add, hφ.sm, e1, headD_drop]
        simp only [List.map_cons, List.sum_cons]
      · rw [e2]; simp only [List.map_cons, List.sum_cons]
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨h2, h3⟩
        · exact e3 x hx

mutual
theorem walkT_spec (hφ : WalkHom mul add zero sm φ) (ok : ℤ → Bool) :
    ∀ (tabs : List (List α)) (nps : List ℕ) (t : RTree),
      (walkT mul add zero sm ok tabs nps t).2.2 = true →
      φ (walkT mul add zero sm ok tabs nps t).1 =
          ((rowsT t).map fun x => (x.1 : R) * tprodF zero φ tabs x.2).sum ∧
        (walkT mul add zero sm ok tabs nps t).2.1 = ((rowsT t).map fun x => x.1.natAbs).sum ∧
        ∀ x ∈ rowsT t, List.Forall₂ (fun np j => j < np) nps x.2 ∧ ok x.1 = true
  | [tab], [np], .leaf rs, h => by
      rw [walkT.eq_1] at h ⊢
      have h' := walkL_spec hφ ok tab np 0 rs (by simpa using h)
      simp only [List.drop_zero] at h'
      obtain ⟨e1, e2, e3⟩ := h'
      refine ⟨?_, ?_, ?_⟩
      · rw [e1, rowsT, List.map_map]
        refine congrArg List.sum (List.map_congr_left fun r _ => ?_)
        simp [tprodF]
      · rw [e2, rowsT, List.map_map]; rfl
      · intro x hx
        rw [rowsT, List.mem_map] at hx
        obtain ⟨r, hr, rfl⟩ := hx
        exact ⟨List.Forall₂.cons (e3 r hr).1 List.Forall₂.nil, (e3 r hr).2⟩
  | tab :: ts, np :: nps, .node ks, h => by
      rw [walkT.eq_2] at h ⊢
      have h' := walkK_spec hφ ok tab ts np nps 0 ks (by simpa using h)
      simp only [List.drop_zero] at h'
      rw [rowsT]
      exact h'
  | [], _, _, h => by simp [walkT] at h
  | _ :: _, [], _, h => by simp [walkT] at h
  | _ :: _ :: _, _ :: _, .leaf _, h => by simp [walkT] at h
  | [_], _ :: _ :: _, .leaf _, h => by simp [walkT] at h

theorem walkK_spec (hφ : WalkHom mul add zero sm φ) (ok : ℤ → Bool) :
    ∀ (full : List α) (ts : List (List α)) (np : ℕ) (nps : List ℕ) (cur : ℕ)
      (ks : List (ℕ × RTree)),
      (walkK mul add zero sm ok (full.drop cur) ts np nps cur ks).2.2 = true →
      φ (walkK mul add zero sm ok (full.drop cur) ts np nps cur ks).1 =
          ((rowsK ks).map fun x => (x.1 : R) * tprodF zero φ (full :: ts) x.2).sum ∧
        (walkK mul add zero sm ok (full.drop cur) ts np nps cur ks).2.1 =
          ((rowsK ks).map fun x => x.1.natAbs).sum ∧
        ∀ x ∈ rowsK ks, List.Forall₂ (fun np j => j < np) (np :: nps) x.2 ∧ ok x.1 = true
  | full, ts, np, nps, cur, [], _ => by simp [walkK, rowsK, hφ.zero]
  | full, ts, np, nps, cur, k :: ks, h => by
      simp only [walkK] at h ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
      have hd : (full.drop cur).drop (k.1 - cur) = full.drop k.1 := by
        rw [List.drop_drop]; congr 1; omega
      rw [hd] at h4 ⊢
      obtain ⟨s1, s2, s3⟩ := walkT_spec hφ ok ts nps k.2 h3
      obtain ⟨e1, e2, e3⟩ := walkK_spec hφ ok full ts np nps k.1 ks h4
      refine ⟨?_, ?_, ?_⟩
      · rw [hφ.add, hφ.mul, s1, e1, headD_drop, rowsK, List.map_append, List.sum_append,
          List.map_map, ← List.sum_map_mul_left]
        congr 1
        refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
        simp only [Function.comp_apply, tprodF]
        ring
      · rw [s2, e2, rowsK, List.map_append, List.sum_append, List.map_map]
        rfl
      · intro x hx
        rw [rowsK, List.mem_append, List.mem_map] at hx
        rcases hx with ⟨y, hy, rfl⟩ | hx
        · exact ⟨List.Forall₂.cons h2 (s3 y hy).1, (s3 y hy).2⟩
        · exact e3 x hx
end

end Walk

/-! ## The two instances -/

/-- `a + b √-3`. -/
def toZ (v : ℤ × ℤ) : ℤ√(-3) := ⟨v.1, v.2⟩

theorem walkHom_fst : WalkHom pmul padd (0, 0) psm (fun v : ℤ × ℤ => v.1) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, fun _ _ => rfl⟩

theorem walkHom_snd : WalkHom pmul padd (0, 0) psm (fun v : ℤ × ℤ => v.2) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, fun _ _ => rfl⟩

theorem walkHom_toZ : WalkHom cmul padd (0, 0) psm toZ := by
  refine ⟨fun a b => ?_, fun a b => ?_, rfl, fun z a => ?_⟩
  · apply Zsqrtd.ext <;> simp [toZ, cmul]; ring
  · apply Zsqrtd.ext <;> simp [toZ, padd]
  · apply Zsqrtd.ext <;> simp [toZ, psm]

end Bound27.Check
