import Erdos64.ThetaCycleIntersection
import Erdos64.ThetaPortGroups

namespace Erdos64
open SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- The initial partition of the incident edges at a vertex consists of pairs
used by short cycles and singletons for every remaining neighbor. -/
theorem exists_short_cycle_port_partition [DecidableRel G.Adj] (v : V) (L : ℕ)
    (free : ∀ T : Theta G, 2*L-1 < T.size) :
    ∃ blocks : Finset (Finset V),
      (∀ A ∈ blocks, 1 ≤ A.card ∧ A.card ≤ 2) ∧
      (blocks : Set (Finset V)).PairwiseDisjoint id ∧
      blocks.biUnion id = G.neighborFinset v ∧
      ∀ {a} (C : G.Walk a a), C.IsCycle → C.length ≤ L → v ∈ C.support →
        (C.toSubgraph.neighborSet v).toFinset ∈ blocks := by
  classical
  let paired (A : Finset V) := ∃ a, ∃ C : G.Walk a a, C.IsCycle ∧ C.length ≤ L ∧
    v ∈ C.support ∧ (C.toSubgraph.neighborSet v).toFinset = A
  let pairs := Finset.univ.filter paired
  let used := pairs.biUnion id
  let rest := G.neighborFinset v \ used
  let singles := rest.image (fun w => ({w} : Finset V))
  have pair_card (A) (h : A ∈ pairs) : A.card = 2 := by
    obtain ⟨a,C,hC,_,hv,rfl⟩ := (Finset.mem_filter.mp h).2
    exact (Set.ncard_eq_toFinset_card' _).symm.trans (hC.ncard_neighborSet_toSubgraph_eq_two hv)
  have sub (A) (h : A ∈ pairs) : A ⊆ G.neighborFinset v := by
    obtain ⟨a,C,_,_,_,rfl⟩ := (Finset.mem_filter.mp h).2
    intro w hw
    simp only [Set.mem_toFinset] at hw
    exact (G.mem_neighborFinset ..).mpr (C.toSubgraph.adj_sub hw)
  have usedPair (A) (h : A ∈ pairs) : A ⊆ used := fun _ hw => Finset.mem_biUnion.mpr ⟨A,h,hw⟩
  have apart {A B : Finset V} (ha : A ∈ pairs) (hb : B ∈ pairs) (ne : A ≠ B) : Disjoint A B := by
    obtain ⟨a,C,hC,cl,cv,rfl⟩ := (Finset.mem_filter.mp ha).2
    obtain ⟨b,D,hD,dl,dv,rfl⟩ := (Finset.mem_filter.mp hb).2
    have different : C.edges.toFinset ≠ D.edges.toFinset := by
      intro eq
      apply ne
      ext w
      simp only [Set.mem_toFinset]
      change C.toSubgraph.Adj v w ↔ D.toSubgraph.Adj v w
      rw [← Subgraph.mem_edgeSet, ← Subgraph.mem_edgeSet,C.edgeSet_toSubgraph,D.edgeSet_toSubgraph]
      exact (List.mem_toFinset (a := s(v,w))).symm.trans (eq ▸ List.mem_toFinset)
    have dis := (short_cycle_port_pairs free C D hC hD cl dl different cv dv).2.2
    exact Finset.disjoint_left.mpr fun _ h₁ h₂ => Set.disjoint_left.mp dis (Set.mem_toFinset.mp h₁) (Set.mem_toFinset.mp h₂)
  have cross {A B : Finset V} (ha : A ∈ pairs) (hb : B ∈ singles) : Disjoint A B := by
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hb
    exact Finset.disjoint_left.mpr fun z hz he =>
      (Finset.mem_sdiff.mp hw).2 ((Finset.mem_singleton.mp he) ▸ usedPair A ha hz)
  refine ⟨pairs ∪ singles,?_,?_,?_,?_⟩
  · intro A h
    rcases Finset.mem_union.mp h with h | h
    · rw [pair_card A h]; decide
    · obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp h
      simp
  · intro A ha B hb ne
    rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
    · exact apart ha hb ne
    · exact cross ha hb
    · exact (cross hb ha).symm
    · obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hb
      exact Finset.disjoint_singleton_left.mpr fun h => ne (congrArg singleton (Finset.mem_singleton.mp h))
  · ext w
    constructor
    · intro h
      obtain ⟨A,hA,hw⟩ := Finset.mem_biUnion.mp h
      rcases Finset.mem_union.mp hA with hA | hA
      · exact sub A hA hw
      · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hA
        exact (Finset.mem_singleton.mp hw) ▸ (Finset.mem_sdiff.mp hz).1
    · intro h
      by_cases hu : w ∈ used
      · obtain ⟨A,hA,hw⟩ := Finset.mem_biUnion.mp hu
        exact Finset.mem_biUnion.mpr ⟨A,Finset.mem_union_left _ hA,hw⟩
      · exact Finset.mem_biUnion.mpr ⟨{w},Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨w,Finset.mem_sdiff.mpr ⟨h,hu⟩,rfl⟩),by simp⟩
  · intro a C hc cl hv
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,C,hc,cl,hv,rfl⟩)

end Erdos64
