import Erdos64.ThetaCactusDegree

namespace Erdos64
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}

/-- Every removed edge can be bypassed if its cycle loses exactly that edge. -/
private theorem bypass_cycle_edge (D : Set (Sym2 V)) {a b v : V}
    (C : G.Walk v v) (hc : C.IsCycle) (he : s(a,b) ∈ C.edges)
    (unique : ∀ e ∈ C.edges, e ∈ D → e = s(a,b)) :
    (G.deleteEdges D).Reachable a b := by
  let S := D \ {s(a,b)}
  have safe (e) (h : e ∈ C.edges) : e ∉ S := fun bad => bad.2 (unique e h bad.1)
  have bypass : ((G.deleteEdges S).deleteEdges {s(a,b)}).Reachable a b :=
    (adj_and_reachable_delete_edges_iff_exists_cycle.mpr
      ⟨v,C.toDeleteEdges S safe,hc.toDeleteEdges G S safe,by simpa [Walk.toDeleteEdges] using he⟩).2
  apply bypass.mono
  rw [deleteEdges_deleteEdges]
  apply deleteEdges_anti
  exact fun e h => by by_cases eq : e = s(a,b) <;> simp [S, h, eq]

/-- Simple cycles identified by their undirected edges, independently of a root. -/
abbrev CactusCycleSet (G : SimpleGraph V) [DecidableEq V] :=
  {s : Finset (Sym2 V) // ∃ v, ∃ C : G.Walk v v, C.IsCycle ∧ C.edges.toFinset = s}

def UnmarkedEdge (marks : Set V) (e : Sym2 V) := ∀ a ∈ marks, ∀ b, e ≠ s(a,b)

theorem cycleSet_has_unmarked [DecidableEq V] (marks : Set V)
    (avoid : ∀ {a b}, a ∈ marks → b ∈ marks → a ≠ b → ∀ p : G.Walk a b,
      p.IsPath → p.length ≠ 2) (s : CactusCycleSet G) :
    ∃ e ∈ s.val, UnmarkedEdge marks e := by
  obtain ⟨v,C,hc,hs⟩ := s.property
  obtain ⟨x,y,edge,hx,hy⟩ := exists_unmarked_cycle_edge marks avoid C hc
  have mem : s(x,y) ∈ C.toSubgraph.edgeSet := edge
  rw [C.edgeSet_toSubgraph] at mem
  refine ⟨s(x,y),hs ▸ List.mem_toFinset.mpr mem,?_⟩
  intro a ha b eq
  rcases Sym2.eq_iff.mp eq with ⟨rfl,_⟩ | ⟨_,rfl⟩
  · exact hx ha
  · exact hy ha

/-- Any rule choosing one eligible edge per cycle yields the forest estimates. -/
theorem cactus_forest_of_selector [DecidableEq V] (free : IsEmpty (Theta G)) (marks : Set V)
    (cut : CactusCycleSet G → Sym2 V) (member : ∀ s, cut s ∈ s.val)
    (unmarked : ∀ s, UnmarkedEdge marks (cut s)) :
    (G.deleteEdges (Set.range cut)).IsAcyclic ∧
      (∀ a b, (G.deleteEdges (Set.range cut)).Reachable a b ↔ G.Reachable a b) ∧
      (∀ a ∈ marks, (G.deleteEdges (Set.range cut)).neighborSet a = G.neighborSet a) ∧
      ∀ a, (G.neighborSet a).Finite →
        (G.neighborSet a).ncard ≤ 2 * ((G.deleteEdges (Set.range cut)).neighborSet a).ncard := by
  classical
  let D := Set.range cut
  have unique {v} (C : G.Walk v v) (hc : C.IsCycle) (e) (he : e ∈ C.edges) (hd : e ∈ D) :
      e = cut ⟨C.edges.toFinset,v,C,hc,rfl⟩ := by
    obtain ⟨s,rfl⟩ := hd
    congr 1
    apply Subtype.ext
    obtain ⟨w,P,hp,hs⟩ := s.property
    by_contra ne
    obtain ⟨T,_⟩ := theta_in_cycle_union P C hp hc (hs ▸ ne)
      (List.mem_toFinset.mp (hs ▸ member s)) he
    exact free.false T
  refine ⟨?_,?_,?_,?_⟩
  · intro v C hc
    let P := C.mapLe (G.deleteEdges_le D)
    let s : CactusCycleSet G := ⟨P.edges.toFinset,v,P,hc.mapLe _,rfl⟩
    have hm : cut s ∈ P.edges := List.mem_toFinset.mp (member s)
    have orig : cut s ∈ C.edges := by simpa [P, Walk.mapLe, Walk.edges_map] using hm
    exact (edgeSet_deleteEdges (G := G) D ▸ C.edges_subset_edgeSet orig).2 ⟨s,rfl⟩
  · intro a b
    refine ⟨Reachable.mono (G.deleteEdges_le D),?_⟩
    rintro ⟨p⟩
    induction p with
    | nil => exact .rfl
    | @cons x y z adj p ih =>
      apply Reachable.trans _ ih
      by_cases mem : s(x,y) ∈ D
      · obtain ⟨s,hs⟩ := mem
        obtain ⟨v,C,hc,hC⟩ := s.property
        have he : s(x,y) ∈ C.edges := List.mem_toFinset.mp (hC ▸ hs ▸ member s)
        exact bypass_cycle_edge D C hc he fun e h d =>
          (unique C hc e h d).trans (unique C hc _ he ⟨s,hs⟩).symm
      · exact (deleteEdges_adj.mpr ⟨adj,mem⟩).reachable
  · intro a ha
    ext b
    change (G.deleteEdges D).Adj a b ↔ G.Adj a b
    exact deleteEdges_adj.trans (and_iff_left fun ⟨s,hs⟩ => unmarked s a ha b hs)

  · apply cactus_degree_after_deletion free D
    rintro a b ⟨s,hs⟩
    obtain ⟨v,C,hc,hC⟩ := s.property
    have he : s(a,b) ∈ C.edges := List.mem_toFinset.mp (hC ▸ hs ▸ member s)
    exact ⟨v,C,hc,he,fun e h d => (unique C hc e h d).trans (unique C hc _ he ⟨s,hs⟩).symm⟩

/-- In a theta-free graph, deleting one unmarked edge per cycle gives a
spanning forest with exactly the original components and all marked incidences. -/
theorem exists_marked_cactus_forest_with_degrees (free : IsEmpty (Theta G)) (marks : Set V)
    (avoid : ∀ {a b}, a ∈ marks → b ∈ marks → a ≠ b → ∀ p : G.Walk a b,
      p.IsPath → p.length ≠ 2) :
    ∃ D : Set (Sym2 V), (G.deleteEdges D).IsAcyclic ∧
      (∀ a b, (G.deleteEdges D).Reachable a b ↔ G.Reachable a b) ∧
      (∀ a ∈ marks, (G.deleteEdges D).neighborSet a = G.neighborSet a) ∧
      ∀ a, (G.neighborSet a).Finite →
        (G.neighborSet a).ncard ≤ 2 * ((G.deleteEdges D).neighborSet a).ncard := by
  classical
  choose cut member unmarked using cycleSet_has_unmarked (G := G) marks avoid
  exact ⟨_,cactus_forest_of_selector free marks cut member unmarked⟩

theorem exists_marked_cactus_forest (free : IsEmpty (Theta G)) (marks : Set V)
    (avoid : ∀ {a b}, a ∈ marks → b ∈ marks → a ≠ b → ∀ p : G.Walk a b,
      p.IsPath → p.length ≠ 2) :
    ∃ D : Set (Sym2 V), (G.deleteEdges D).IsAcyclic ∧
      (∀ a b, (G.deleteEdges D).Reachable a b ↔ G.Reachable a b) ∧
      ∀ a ∈ marks, (G.deleteEdges D).neighborSet a = G.neighborSet a := by
  obtain ⟨D,forest,reach,marked,_⟩ := exists_marked_cactus_forest_with_degrees free marks avoid
  exact ⟨D,forest,reach,marked⟩

/-- If every degree-two vertex is marked, the forest still has minimum degree two. -/
theorem exists_min_two_cactus_forest (free : IsEmpty (Theta G)) (marks : Set V)
    (finite : ∀ a, (G.neighborSet a).Finite) (degree : ∀ a, 2 ≤ (G.neighborSet a).ncard)
    (marked : ∀ a, (G.neighborSet a).ncard = 2 → a ∈ marks)
    (avoid : ∀ {a b}, a ∈ marks → b ∈ marks → a ≠ b → ∀ p : G.Walk a b,
      p.IsPath → p.length ≠ 2) :
    ∃ D : Set (Sym2 V), (G.deleteEdges D).IsAcyclic ∧
      (∀ a b, (G.deleteEdges D).Reachable a b ↔ G.Reachable a b) ∧
      (∀ a ∈ marks, (G.deleteEdges D).neighborSet a = G.neighborSet a) ∧
      ∀ a, 2 ≤ ((G.deleteEdges D).neighborSet a).ncard := by
  obtain ⟨D,forest,reach,keep,half⟩ := exists_marked_cactus_forest_with_degrees free marks avoid
  refine ⟨D,forest,reach,keep,fun a => ?_⟩
  by_cases two : (G.neighborSet a).ncard = 2
  · rw [keep a (marked a two),two]
  · have := half a (finite a)
    have := degree a
    omega

end Erdos64
