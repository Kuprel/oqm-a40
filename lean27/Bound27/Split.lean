import Bound27.Assembly
import Bound27.AllOf

/-! Splitting `Plan.ok` into pieces the kernel can check one at a time. -/

namespace Bound27
open Check Design

theorem all_zipIdx_of {α : Type*} (f : α × ℕ → Bool) :
    ∀ (l : List α) (k : ℕ), (∀ q ∈ l.zipIdx k, f q = true) → (l.zipIdx k).all f = true := by
  intro l k h
  exact List.all_eq_true.2 h

theorem plan_ok_of {N : ℕ} {P : Plan}
    (hc : coverExcept N (P.direct.map Entry.info) P.skip = true)
    (ht : ∀ q ∈ P.nodes.zipIdx, q.1.ok N P.designs P.esD P.nodes q.2 = true)
    (hp : ∀ t ∈ P.tops, t.ok N P.designs P.es0 P.nodes = true) : P.ok N = true := by
  simp only [Plan.ok, treeOK, Bool.and_eq_true, List.all_eq_true]
  exact ⟨⟨hc, fun q hq => ht q hq⟩, hp⟩

end Bound27
