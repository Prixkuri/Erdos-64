import Erdos64.BipartiteCore

namespace Erdos64.ShortCycleReductions

open SimpleGraph

universe u

variable {V A B : Type u} [Fintype A] [Fintype B]

/-- The auxiliary bipartite graph in §6.10 has a power cycle under a strict
candidate budget. The midpoint bound permits adding a vertex to the original graph. -/
theorem powerCycle_of_crossing_budget
    {G : SimpleGraph V} (hG : IsOrderMinimalCounterexample G)
    (H : SimpleGraph (A ⊕ B)) [DecidableEq A] [DecidableEq B] [DecidableRel H.Adj]
    (special : A) (candidates : B → Finset (CrossingEdge H))
    (excluded : Finset (CrossingEdge H))
    (hside : ∀ b, ∀ e ∈ candidates b, e.val.2 = b)
    (hcover : ∀ e, e ∈ candidates e.val.2 ∨ e ∈ excluded)
    (hsize : ∀ b, (candidates b).card ≤ 3)
    (hbudget : 2 * (Fintype.card A - 1) + Fintype.card B + excluded.card <
      Fintype.card (CrossingEdge H))
    (hsmall : 2 * Nat.card A - 1 < Nat.card V ∨ 4 * Nat.card B + 1 < 3 * Nat.card V) :
    HasPowerCycle H := by
  by_contra hH
  obtain ⟨W, inst, J, hW, hJ, hm, hcarrier, hmidpoint⟩ :=
    bounded_graph_of_crossing_candidate_budget H special candidates excluded
      hside hcover hsize hbudget hH
  letI := inst
  exact hJ (hG.2.2.2 W J hW hm (by rcases hsmall with h | h <;> omega))

/-- A balanced auxiliary graph may have arbitrary degrees on its carrier side.
On the midpoint side one two-edge exception is permitted. -/
theorem powerCycle_of_balanced_midpoint_degrees
    {G : SimpleGraph V} (hG : IsOrderMinimalCounterexample G)
    (H : SimpleGraph (A ⊕ B)) [DecidableEq A] [DecidableEq B] [DecidableRel H.Adj]
    (special : A) (hright : ∀ b b' : B, ¬ H.Adj (.inr b) (.inr b'))
    (hmin : ∀ b : B, 2 ≤ H.degree (.inr b))
    (hdeficit : (Finset.univ.filter (fun b : B => H.degree (.inr b) = 2)).card ≤ 1)
    (hbalance : Fintype.card A = Fintype.card B)
    (hsmall : Nat.card A + Nat.card B ≤ Nat.card V) :
    HasPowerCycle H := by
  by_contra hH
  obtain ⟨W, inst, J, hW, hJ, hm, hs⟩ :=
    smaller_graph_of_bipartite_min_degree_two H special hright hmin hbalance.le
      (hdeficit.trans (by decide)) (fun _ => hdeficit) hH
  letI := inst
  exact hJ (hG.2.2.2 W J hW hm (hs.trans_le hsmall))

/-- The closing-edge argument from §6.10. The two supplied paths need not
be disjoint, and their dyadic exponents are separate. -/
theorem odd_cycles_of_near_dyadic_paths {G : SimpleGraph V} {u v : V}
    (h : G.Adj u v) (p q : G.Walk v u)
    (hp : p.IsPath) (hq : q.IsPath) (hep : s(u, v) ∉ p.edges)
    (heq : s(u, v) ∉ q.edges) {j k : ℕ} (hk : 2 ≤ k)
    (hpl : p.length = 2 ^ j) (hql : q.length = 2 ^ k - 2) :
    ∃ c d : G.Walk u u, c.IsCycle ∧ d.IsCycle ∧
      c.length = 2 ^ j + 1 ∧ d.length = 2 ^ k - 1 := by
  have hpow : 2 ^ 2 ≤ (2 : ℕ) ^ k := Nat.pow_le_pow_right (by decide) hk
  exact ⟨.cons h p, .cons h q, (Walk.cons_isCycle_iff p h).mpr ⟨hp, hep⟩,
    (Walk.cons_isCycle_iff q h).mpr ⟨hq, heq⟩,
    by simp [hpl], by simp only [Walk.length_cons, hql]; omega⟩

end Erdos64.ShortCycleReductions
