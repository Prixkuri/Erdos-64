import Erdos64.TwoFactorMatching
import Mathlib.Combinatorics.SimpleGraph.Connectivity.WalkCounting

namespace Erdos64.ShortCycleReductions
open SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V]

private theorem exists_path_visiting_all {G : SimpleGraph V} (conn : G.Connected)
    (two : ∀ v, (G.neighborSet v).ncard ≤ 2) :
    ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ ∀ w, w ∈ p.support := by
  classical
  let HasLength (n : ℕ) := ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.length = n
  obtain ⟨r⟩ := conn.nonempty
  obtain ⟨u, v, p, hp, longest⟩ := Nat.findGreatest_spec (P := HasLength)
    (n := Fintype.card V) (Nat.zero_le _) (show HasLength 0 from ⟨r, r, .nil, .nil, rfl⟩)
  have maximal {a b : V} (q : G.Walk a b) (hq : q.IsPath) : q.length ≤ p.length := by
    rw [longest]
    exact Nat.le_findGreatest hq.length_lt.le ⟨a, b, q, hq, rfl⟩
  have closed {x y : V} (exy : G.Adj x y) (hx : x ∈ p.support) : y ∈ p.support := by
    by_contra hy
    obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hx
    by_cases first : i = 0
    · subst i
      rw [p.getVert_zero] at exy
      have bound := maximal (.cons exy.symm p) (hp.cons hy)
      simp only [Walk.length_cons] at bound
      omega
    by_cases last : i = p.length
    · subst i
      rw [p.getVert_length] at exy
      have hy' : y ∉ p.reverse.support := by simpa [Walk.support_reverse] using hy
      have bound := maximal (.cons exy.symm p.reverse) (hp.reverse.cons hy')
      simp only [Walk.length_cons, Walk.length_reverse] at bound
      omega
    have full := Set.eq_of_subset_of_ncard_le (p.toSubgraph.neighborSet_subset (p.getVert i))
      ((two _).trans_eq (hp.ncard_neighborSet_toSubgraph_internal_eq_two first (by omega)).symm)
    have edge : y ∈ p.toSubgraph.neighborSet (p.getVert i) := by
      rw [full]
      exact exy
    exact hy (p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert (p.toSubgraph.symm edge)))
  have along {a b : V} (q : G.Walk a b) (ha : a ∈ p.support) : b ∈ p.support := by
    induction q with
    | nil => exact ha
    | cons e _ ih => exact ih (closed e ha)
  exact ⟨u, v, p, hp, fun w ↦
    let ⟨q⟩ := conn.preconnected u w
    along q p.start_mem_support⟩

omit [Fintype V] in
private theorem path_subgraph_card {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) :
    p.toSubgraph.edgeSet.ncard = p.length ∧ p.toSubgraph.verts.ncard = p.length + 1 := by
  classical
  have edges : p.toSubgraph.edgeSet = ↑p.edges.toFinset := by
    ext e
    exact p.mem_edges_toSubgraph.trans List.mem_toFinset.symm
  have verts : p.toSubgraph.verts = ↑p.support.toFinset := by
    ext w
    exact p.mem_verts_toSubgraph.trans List.mem_toFinset.symm
  rw [edges, verts, Set.ncard_coe_finset, Set.ncard_coe_finset,
    List.toFinset_card_of_nodup hp.isTrail.edges_nodup, List.toFinset_card_of_nodup hp.support_nodup,
    p.length_edges, p.length_support]
  exact ⟨rfl, rfl⟩

/-- In a connected graph of maximum degree at most two, being acyclic means the
entire graph is a single path. The walk may be `nil` at the sole vertex. -/
theorem acyclic_iff_is_spanning_path_of_degree_le_two {G : SimpleGraph V} (conn : G.Connected)
    (two : ∀ v, (G.neighborSet v).ncard ≤ 2) :
    G.IsAcyclic ↔ ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.toSubgraph = ⊤ := by
  constructor
  · intro acyclic
    have treeCard := (isTree_iff_connected_and_card.mp ⟨conn, acyclic⟩).2
    obtain ⟨u, v, p, hp, all⟩ := exists_path_visiting_all conn two
    have verts : p.toSubgraph.verts = Set.univ := Set.eq_univ_of_forall
      fun w ↦ p.mem_verts_toSubgraph.mpr (all w)
    obtain ⟨ec, vc⟩ := path_subgraph_card hp
    rw [verts, Set.ncard_univ] at vc
    have edgeEq : p.toSubgraph.edgeSet = G.edgeSet := Set.eq_of_subset_of_ncard_le
      (fun e he ↦ p.toSubgraph.edgeSet_subset he) (by
        change Nat.card G.edgeSet ≤ p.toSubgraph.edgeSet.ncard
        omega)
    refine ⟨u, v, p, hp, ?_⟩
    ext a b
    · rw [verts, Subgraph.verts_top]
    · rw [Subgraph.top_adj, ← Subgraph.mem_edgeSet, edgeEq, mem_edgeSet]
  · rintro ⟨u, v, p, hp, whole⟩
    obtain ⟨ec, vc⟩ := path_subgraph_card hp
    rw [whole, Subgraph.edgeSet_top] at ec
    rw [whole, Subgraph.verts_top, Set.ncard_univ] at vc
    have card : G.edgeSet.ncard + 1 = Nat.card V := by rw [ec, vc]
    exact (isTree_iff_connected_and_card.mpr ⟨conn, card⟩).IsAcyclic

/-- Number of acyclic connected components. Under the degree-two bound these
are exactly the path components, including isolated vertices. -/
noncomputable def pathComponentCount (G : SimpleGraph V) : ℕ :=
  Nat.card {C : G.ConnectedComponent // C.toSimpleGraph.IsAcyclic}

omit [Fintype V] in
private theorem component_neighbor_ncard (G : SimpleGraph V) (C : G.ConnectedComponent)
    (v : C) : (C.toSimpleGraph.neighborSet v).ncard = (G.neighborSet v.val).ncard := by
  apply Nat.card_congr
  exact
    { toFun := fun w ↦ ⟨w.val.val, w.property⟩
      invFun := fun w ↦ ⟨⟨w.val, C.mem_supp_of_adj_mem_supp v.property w.property⟩, w.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- The count is of actual path components: a single simple walk has exactly
the vertices and edges of the component. -/
theorem pathComponentCount_eq_card_spanning_paths (G : SimpleGraph V)
    (two : ∀ v, (G.neighborSet v).ncard ≤ 2) :
    pathComponentCount G = Nat.card {C : G.ConnectedComponent //
      ∃ (u v : C) (p : C.toSimpleGraph.Walk u v), p.IsPath ∧ p.toSubgraph = ⊤} := by
  unfold pathComponentCount
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight fun C ↦
    acyclic_iff_is_spanning_path_of_degree_le_two C.connected_toSimpleGraph
      (fun v ↦ (component_neighbor_ncard G C v).trans_le (two v.val))

private theorem connected_total_deficit {G : SimpleGraph V} (conn : G.Connected)
    (two : ∀ v, (G.neighborSet v).ncard ≤ 2) :
    (∑ v, (2 - (G.neighborSet v).ncard)) = if G.IsAcyclic then 2 else 0 := by
  classical
  have degreeSum := G.sum_degrees_eq_twice_card_edges
  simp only [← G.card_neighborSet_eq_degree, edgeFinset_card, ← Nat.card_eq_fintype_card] at degreeSum
  have total :
      (∑ v, (2 - (G.neighborSet v).ncard)) + 2 * Nat.card G.edgeSet = 2 * Nat.card V := by
    rw [← degreeSum, ← Finset.sum_add_distrib]
    calc
      _ = ∑ _ : V, (2 : ℕ) := Finset.sum_congr rfl fun v _ ↦ Nat.sub_add_cancel (two v)
      _ = _ := by simp [Nat.card_eq_fintype_card, mul_comm]
  have lower := conn.card_vert_le_card_edgeSet_add_one
  by_cases acyclic : G.IsAcyclic
  · rw [if_pos acyclic]
    have card := (isTree_iff_connected_and_card.mp ⟨conn, acyclic⟩).2
    omega
  · rw [if_neg acyclic]
    have notTreeCard : Nat.card G.edgeSet + 1 ≠ Nat.card V :=
      fun eq ↦ acyclic (isTree_iff_connected_and_card.mpr ⟨conn, eq⟩).IsAcyclic
    omega

/-- For maximum degree at most two, each path component contributes exactly
two to the total degree deficit, and every other component contributes zero. -/
theorem total_degree_deficit_eq_twice_pathComponentCount (G : SimpleGraph V)
    (two : ∀ v, (G.neighborSet v).ncard ≤ 2) :
    (∑ v, (2 - (G.neighborSet v).ncard)) = 2 * pathComponentCount G := by
  classical
  letI : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let e : (Σ C : G.ConnectedComponent, C) ≃ V := Equiv.sigmaFiberEquiv G.connectedComponentMk
  let deficit (v : V) := 2 - (G.neighborSet v).ncard
  change (∑ v, deficit v) = _
  rw [← e.sum_comp deficit, Fintype.sum_sigma]
  have part (C : G.ConnectedComponent) :
      (∑ v : C, deficit v.val) = if C.toSimpleGraph.IsAcyclic then 2 else 0 := by
    simpa only [deficit, component_neighbor_ncard] using
      connected_total_deficit C.connected_toSimpleGraph
        (fun v ↦ (component_neighbor_ncard G C v).trans_le (two v.val))
  change (∑ C : G.ConnectedComponent, ∑ v : C, deficit v.val) = _
  simp_rw [part]
  simp only [show ∀ C : G.ConnectedComponent, (if C.toSimpleGraph.IsAcyclic then 2 else 0) =
    2 * (if C.toSimpleGraph.IsAcyclic then 1 else 0) by intro C; split <;> simp,
    ← Finset.mul_sum, Finset.sum_boole]
  congr 1
  let S : Set G.ConnectedComponent := {C | C.toSimpleGraph.IsAcyclic}
  change _ = S.ncard
  rw [Set.ncard_eq_toFinset_card']
  exact congrArg Finset.card (by ext C; simp [S])

/-- The port–filler graph's maximum matching deficit is twice the smallest
path component count among the original graph's spanning subgraphs of degree at most two. -/
theorem factorMatching_maximum_unmatched_eq_twice_min_pathComponentCount
    {G : SimpleGraph V} (min : ∀ v, 2 ≤ (G.neighborSet v).ncard)
    (M : (factorMatchingGraph G).Subgraph) (hm : M.IsMatching)
    (maximum : ∀ N : (factorMatchingGraph G).Subgraph, N.IsMatching →
      Nat.card N.coe.edgeSet ≤ Nat.card M.coe.edgeSet) :
    ∃ p : ℕ, IsLeast {k : ℕ | ∃ J : SimpleGraph V, J ≤ G ∧
      (∀ v, (J.neighborSet v).ncard ≤ 2) ∧ k = pathComponentCount J} p ∧
      Nat.card {z : FactorMatchingVertex G // z ∉ M.verts} = 2 * p := by
  have least := factorMatching_maximum_unmatched_eq_min_total_deficit min M hm maximum
  obtain ⟨J, leJ, twoJ, eqJ⟩ := least.1
  rw [total_degree_deficit_eq_twice_pathComponentCount J twoJ] at eqJ
  refine ⟨pathComponentCount J, ⟨⟨J, leJ, twoJ, rfl⟩, ?_⟩, eqJ⟩
  rintro k ⟨H, leH, twoH, rfl⟩
  have bound := least.2 ⟨H, leH, twoH, rfl⟩
  change Nat.card {z : FactorMatchingVertex G // z ∉ M.verts} ≤
    ∑ v, (2 - (H.neighborSet v).ncard) at bound
  rw [eqJ, total_degree_deficit_eq_twice_pathComponentCount H twoH] at bound
  change pathComponentCount J ≤ pathComponentCount H
  omega

end Erdos64.ShortCycleReductions
