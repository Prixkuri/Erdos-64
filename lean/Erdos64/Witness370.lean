import Erdos64.Stage
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.List.Chain

namespace Erdos64.Witness370

private def edges : List (Nat × Nat) :=
  ((include_str "../data/erdos64_370_edges.txt").splitOn "\n").filterMap fun row =>
    match row.trim.splitOn " " with
    | [u, v] => Prod.mk <$> u.toNat? <*> v.toNat?
    | _ => none

/-- The edge list in Section 4, with the vertex set bounded by 370. -/
def graph : SimpleGraph (Fin 370) :=
  SimpleGraph.fromRel fun u v => (u.val, v.val) ∈ edges

instance : DecidableRel graph.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ (_ ∨ _)))

/-- The supplied 370-vertex graph is cubic. -/
theorem isRegularOfDegree_three : graph.IsRegularOfDegree 3 := by
  change ∀ v : Fin 370, graph.degree v = 3
  native_decide

private def walkThrough {V : Type*} {G : SimpleGraph V} (u v : V) :
    (xs : List V) → List.IsChain G.Adj (u :: (xs ++ [v])) → G.Walk u v
  | [], h => .cons (List.isChain_cons_cons.mp h).1 .nil
  | x :: xs, h =>
    .cons (List.isChain_cons_cons.mp h).1
      (walkThrough x v xs (List.isChain_cons_cons.mp h).2)

private def interior : List (Fin 370) :=
  [105, 107, 106, 104, 24, 26, 28, 22, 7, 12, 8, 15, 17, 18, 16,
   20, 14, 1, 3, 4, 2, 6, 0, 214, 220, 216, 218, 217, 215, 208, 210,
   211, 209, 221, 192, 198, 194, 196, 195, 193, 200, 202, 203, 205, 199, 191, 179,
   181, 183, 177, 182, 180, 178, 185, 187, 188, 190, 184, 96, 101, 97, 99, 100]

private def witness : graph.Walk 98 98 :=
  walkThrough 98 98 interior (by native_decide)

/-- The explicit 64-cycle from the document, checked against the given edge list. -/
theorem hasCycleLength64 : HasCycleLength graph 64 := by
  have hn : witness.length = 64 := by native_decide
  refine ⟨98, witness, ?_, hn⟩
  rw [SimpleGraph.Walk.isCycle_def]
  refine ⟨⟨by native_decide⟩, ?_, by native_decide⟩
  intro h
  rw [h] at hn
  cases hn

end Erdos64.Witness370
