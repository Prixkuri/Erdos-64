import Erdos64.ThetaSplitObstructions

namespace Erdos64
open SimpleGraph

/-- A forbidden two-step path between distinct marks leaves an edge available
for deletion on every cycle, with both endpoints unmarked. -/
theorem exists_unmarked_cycle_edge {V : Type*} {G : SimpleGraph V} (marks : Set V)
    (avoid : ∀ {a b}, a ∈ marks → b ∈ marks → a ≠ b → ∀ p : G.Walk a b,
      p.IsPath → p.length ≠ 2) {v : V} (C : G.Walk v v) (hc : C.IsCycle) :
    ∃ a b, C.toSubgraph.Adj a b ∧ a ∉ marks ∧ b ∉ marks := by
  classical
  have neighbor {x : V} (p : G.Walk x x) (hp : p.IsCycle) :
      ∃ y, p.toSubgraph.Adj x y ∧ y ∉ marks := by
    have es := p.toSubgraph_adj_snd hp.not_nil
    have ep := p.toSubgraph_adj_penultimate hp.not_nil
    by_cases hs : p.snd ∈ marks
    · refine ⟨_, p.toSubgraph.symm ep, fun he => ?_⟩
      let q := Walk.cons (G.symm (p.toSubgraph.adj_sub es))
        (Walk.cons (G.symm (p.toSubgraph.adj_sub ep)) Walk.nil)
      apply avoid hs he hp.snd_ne_penultimate q _ rfl
      simp [q, Walk.cons_isPath_iff, hp.snd_ne_penultimate, (p.toSubgraph.adj_sub es).ne.symm,
        (p.toSubgraph.adj_sub ep).ne.symm]
    · exact ⟨_, es, hs⟩
  obtain ⟨a, ha, free⟩ := neighbor C hc
  have mem : a ∈ C.support := (Walk.mem_verts_toSubgraph _).mp (C.toSubgraph.edge_vert (C.toSubgraph.symm ha))
  obtain ⟨b, hb, free'⟩ := neighbor (C.rotate mem) (hc.rotate mem)
  exact ⟨a,b,by simpa only [Walk.toSubgraph_rotate] using hb,free,free'⟩

end Erdos64
