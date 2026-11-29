import Erdos64.ThetaMarkedCycles

namespace Erdos64
open SimpleGraph

/-- Pair each deleted incidence at a vertex with the other incidence of its
witness cycle. Distinct deleted edges use disjoint cycles at that incidence. -/
theorem cactus_degree_after_deletion {V : Type*} {G : SimpleGraph V}
    (free : IsEmpty (Theta G)) (D : Set (Sym2 V))
    (witness : ∀ {a b}, s(a,b) ∈ D → ∃ v, ∃ C : G.Walk v v, C.IsCycle ∧
      s(a,b) ∈ C.edges ∧ ∀ e ∈ C.edges, e ∈ D → e = s(a,b))
    (a : V) (finite : (G.neighborSet a).Finite) :
    (G.neighborSet a).ncard ≤ 2 * ((G.deleteEdges D).neighborSet a).ncard := by
  classical
  let kept := (G.deleteEdges D).neighborSet a
  let lost := G.neighborSet a \ kept
  have sub : kept ⊆ G.neighborSet a := fun _ h => (deleteEdges_adj.mp h).1
  have removed (x : lost) : s(a,x.val) ∈ D := by
    by_contra h
    exact x.property.2 (deleteEdges_adj.mpr ⟨x.property.1,h⟩)
  choose v C cyc hasEdge only using fun x : lost => witness (removed x)
  have partner (x : lost) : ∃ y : kept, s(a,y.val) ∈ (C x).edges := by
    have count := (cyc x).ncard_neighborSet_toSubgraph_eq_two
      ((C x).fst_mem_support_of_mem_edges (hasEdge x))
    obtain ⟨y,hy,ne⟩ := Set.exists_ne_of_one_lt_ncard ((by decide : 1 < 2).trans_le count.ge) x.val
    have mem : s(a,y) ∈ (C x).toSubgraph.edgeSet := hy
    rw [(C x).edgeSet_toSubgraph] at mem
    have good : s(a,y) ∉ D := by
      intro bad
      rcases Sym2.eq_iff.mp (only x _ mem bad) with h | h <;> exact ne (by grind)
    exact ⟨⟨y,deleteEdges_adj.mpr ⟨(C x).adj_of_mem_edges mem,good⟩⟩,mem⟩
  choose pair onCycle using partner
  have inj : Function.Injective pair := by
    intro x y eq
    have same : (C x).edges.toFinset = (C y).edges.toFinset := by
      by_contra different
      obtain ⟨T,_⟩ := theta_in_cycle_union _ _ (cyc x) (cyc y) different
        (onCycle x) (eq ▸ onCycle y)
      exact free.false T
    have shared := List.mem_toFinset.mp (same ▸ List.mem_toFinset.mpr (hasEdge x))
    have edgeEq := only y _ shared (removed x)
    apply Subtype.ext
    rcases Sym2.eq_iff.mp edgeEq with h | h
    · exact h.2
    · exact h.2.trans h.1
  haveI : Finite kept := (finite.subset sub).to_subtype
  have bound : lost.ncard ≤ kept.ncard := Nat.card_le_card_of_injective pair inj
  have sum := Set.ncard_diff_add_ncard_of_subset sub finite
  change lost.ncard + kept.ncard = _ at sum
  change _ ≤ 2 * kept.ncard
  omega

end Erdos64
