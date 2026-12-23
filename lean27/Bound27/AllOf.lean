import Mathlib.Data.List.Basic

/-! Proofs of `∀ x ∈ l, p x` for explicit lists, one fact per element. -/

namespace Bound27

theorem allOf_nil {α : Type*} {p : α → Prop} : ∀ x ∈ ([] : List α), p x :=
  fun _ h => absurd h List.not_mem_nil

theorem allOf_cons {α : Type*} {p : α → Prop} {a : α} {l : List α} (h : p a)
    (t : ∀ x ∈ l, p x) : ∀ x ∈ a :: l, p x :=
  List.forall_mem_cons.2 ⟨h, t⟩

theorem allOf_append {α : Type*} {p : α → Prop} {l₁ l₂ : List α} (h₁ : ∀ x ∈ l₁, p x)
    (h₂ : ∀ x ∈ l₂, p x) : ∀ x ∈ l₁ ++ l₂, p x := by
  intro x hx
  rcases List.mem_append.1 hx with h | h
  exacts [h₁ x h, h₂ x h]

end Bound27
