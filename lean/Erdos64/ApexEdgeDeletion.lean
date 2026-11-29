import Erdos64.ApexShoreDegrees

namespace Erdos64.EightNeighborApex

open SimpleGraph ShortCycleReductions
open scoped Classical

universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V)

/-- Deleting an existing edge subtracts one from the degree of its first end. -/
private theorem erase_endpoint {x y : V} (edge : G.Adj x y) :
    Nat.card ((G.deleteEdges {s(x,y)}).neighborSet x) + 1 = Nat.card (G.neighborSet x) := by
  classical
  have he : (G.deleteEdges {s(x,y)}).neighborSet x = G.neighborSet x \ {y} := by
    ext z
    simp only [mem_neighborSet, deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff,
      Set.mem_diff, true_and]
    have hx := edge.ne
    tauto
  rw [he]
  exact Set.ncard_diff_singleton_add_one (show y ∈ G.neighborSet x from edge)

/-- Same-order edge deletion for two adjacent high vertices. -/
theorem erase_high_edge {x y : V} (m : IsOrderMinimalCounterexample G)
    (edge : G.Adj x y) (hx : 4 ≤ Nat.card (G.neighborSet x))
    (hy : 4 ≤ Nat.card (G.neighborSet y)) :
    let H := G.deleteEdges {s(x,y)}
    IsOrderMinimalCounterexample H ∧
      H.induce ({x} : Set V)ᶜ = G.induce ({x} : Set V)ᶜ ∧ ¬ H.Adj y x ∧
      Nat.card (H.neighborSet x) + 1 = Nat.card (G.neighborSet x) ∧
      Nat.card (H.neighborSet y) + 1 = Nat.card (G.neighborSet y) ∧
      ∀ z, z ≠ x → z ≠ y → H.neighborSet z = G.neighborSet z := by
  classical
  let H := G.deleteEdges {s(x,y)}
  have dx := erase_endpoint G edge
  have dy := erase_endpoint G edge.symm
  rw [Sym2.eq_swap] at dy
  have same (z : V) (hz : z ≠ x) (hz' : z ≠ y) : H.neighborSet z = G.neighborSet z := by
    ext w
    simp [H,hz,hz']
  have minH : IsOrderMinimalCounterexample H := by
    refine ⟨m.1, ?_, ?_, m.2.2.2⟩
    · rintro ⟨k,hk,v,p,hp,hl⟩
      let f : H →g G := .ofLE (G.deleteEdges_le _)
      exact m.2.1 ⟨k,hk,v,p.map f,hp.map Function.injective_id,by simpa using hl⟩
    · intro z
      by_cases hzx : z = x
      · subst z
        change 3 ≤ Nat.card ((G.deleteEdges _).neighborSet _)
        omega
      by_cases hzy : z = y
      · subst z
        change 3 ≤ Nat.card ((G.deleteEdges _).neighborSet _)
        omega
      rw [same _ hzx hzy]
      exact m.2.2.1 _
  refine ⟨minH, ?_, ?_, dx, dy, same⟩
  · ext a b
    have ha : a.val ≠ x := a.property
    have hb : b.val ≠ x := b.property
    change (G.deleteEdges {s(x,y)}).Adj a.val b.val ↔ G.Adj a.val b.val
    simp [ha,hb,Sym2.eq_iff]
  · simp [deleteEdges_adj, Sym2.eq_iff]

/-- If the second endpoint stays high, the original apex has degree at least
twelve. Otherwise deletion gives exactly the single-high-vertex case. -/
theorem adjacent_apex_reduction {x y : V} (m : IsOrderMinimalCounterexample G)
    (edge : G.Adj x y) (hx : 4 ≤ Nat.card (G.neighborSet x))
    (hy : 4 ≤ Nat.card (G.neighborSet y))
    (bip : (G.induce ({x} : Set V)ᶜ).IsBipartite)
    (ordinary : ∀ v, v ≠ x → v ≠ y → Nat.card (G.neighborSet v) = 3) :
    12 ≤ Nat.card (G.neighborSet x) ∨
      ∃ H : SimpleGraph V, IsOrderMinimalCounterexample H ∧
        (H.induce ({x} : Set V)ᶜ).IsBipartite ∧
        (∀ v, v ≠ x → Nat.card (H.neighborSet v) = 3) ∧
        Nat.card (H.neighborSet x) + 1 = Nat.card (G.neighborSet x) := by
  obtain ⟨hm,he,ha,dx,dy,same⟩ := erase_high_edge G m edge hx hy
  let H := G.deleteEdges {s(x,y)}
  have hb : (H.induce ({x} : Set V)ᶜ).IsBipartite := he ▸ bip
  have ho (v : V) (vx : v ≠ x) (vy : v ≠ y) : Nat.card (H.neighborSet v) = 3 := by
    rw [same v vx vy,ordinary v vx vy]
  by_cases h : 4 ≤ Nat.card (H.neighborSet y)
  · have h11 := degree_eleven_of_bipartite_deletion H hm edge.ne.symm hb ha h ho
    change Nat.card (H.neighborSet x) + 1 = _ at dx
    exact Or.inl (by omega)
  · refine Or.inr ⟨H,hm,hb,?_,dx⟩
    intro v vx
    by_cases vy : v = y
    · subst v
      have h3 := hm.2.2.1 y
      change 3 ≤ Nat.card (H.neighborSet y) at h3
      omega
    exact ho v vx vy

theorem apex_degree_at_least_eight (m : IsOrderMinimalCounterexample G) (x : V)
    (bip : (G.induce ({x} : Set V)ᶜ).IsBipartite) :
    8 ≤ Nat.card (G.neighborSet x) ∧ Odd (Nat.card V) := by
  classical
  obtain ⟨S,T,hS,hT,dis,cover⟩ := independent_shores_of_deletion G x bip
  obtain ⟨a,b⟩ := four_cubic_neighbors_of_vertex_deletion G m x hS hT dis cover
  let N := G.neighborSet x
  have ls : 4 ≤ (N ∩ S).ncard := a.trans (Set.ncard_le_ncard fun _ h => h.1)
  have lt : 4 ≤ (N ∩ T).ncard := b.trans (Set.ncard_le_ncard fun _ h => h.1)
  have union := Set.ncard_union_eq (dis.mono (Set.inter_subset_right (s := N))
    (Set.inter_subset_right (s := N)))
  have cap := Set.ncard_le_ncard (show (N ∩ S) ∪ (N ∩ T) ⊆ N from
    Set.union_subset Set.inter_subset_left Set.inter_subset_left)
  have ns := Set.nonempty_of_ncard_ne_zero (show (N ∩ S).ncard ≠ 0 by omega)
  have nt := Set.nonempty_of_ncard_ne_zero (show (N ∩ T).ncard ≠ 0 by omega)
  exact ⟨show 8 ≤ N.ncard by omega,
    (equal_shores_of_vertex_deletion G m hS hT (ns.mono Set.inter_subset_right)
      (nt.mono Set.inter_subset_right) dis cover).2⟩

/-- For a single exceptional vertex, the only remaining degree below ten
is eight. This uses the handshaking lemma and the odd order of G. -/
theorem unique_apex_eight_or_ten (m : IsOrderMinimalCounterexample G) (x : V)
    (bip : (G.induce ({x} : Set V)ᶜ).IsBipartite)
    (ordinary : ∀ v, v ≠ x → Nat.card (G.neighborSet v) = 3) :
    Nat.card (G.neighborSet x) = 8 ∨ 10 ≤ Nat.card (G.neighborSet x) := by
  classical
  obtain ⟨low,ord⟩ := apex_degree_at_least_eight G m x bip
  by_contra! h
  have nine : Nat.card (G.neighborSet x) = 9 := by omega
  have allOdd (v : V) : Odd (G.degree v) := by
    rw [← G.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
    by_cases eq : v = x
    · subst v; rw [nine]; decide
    · rw [ordinary _ eq]; decide
  have ev := G.even_card_odd_degree_vertices
  simp [allOdd] at ev
  rw [Nat.card_eq_fintype_card] at ord
  exact (Nat.not_even_iff_odd.mpr ord) ev

/-- The only obstruction to eleven in the two-high-vertex theorem would
produce an actual same-order single-high graph of apex degree eight. -/
theorem degree_eleven_or_eight_witness {x y : V} (m : IsOrderMinimalCounterexample G)
    (hne : y ≠ x) (bip : (G.induce ({x} : Set V)ᶜ).IsBipartite)
    (high : 4 ≤ Nat.card (G.neighborSet y))
    (ordinary : ∀ v, v ≠ x → v ≠ y → Nat.card (G.neighborSet v) = 3) :
    11 ≤ Nat.card (G.neighborSet x) ∨
      (Nat.card (G.neighborSet x) = 9 ∧ G.Adj x y ∧
        let H := G.deleteEdges {s(x,y)}
        IsOrderMinimalCounterexample H ∧ (H.induce ({x} : Set V)ᶜ).IsBipartite ∧
        Nat.card (H.neighborSet x) = 8 ∧ ∀ v, v ≠ x → Nat.card (H.neighborSet v) = 3) := by
  classical
  by_cases edge : G.Adj x y
  · have low := (apex_degree_at_least_eight G m x bip).1
    obtain ⟨hm,he,apart,dx,dy,same⟩ := erase_high_edge G m edge (by omega) high
    let H := G.deleteEdges {s(x,y)}
    have hb : (H.induce ({x} : Set V)ᶜ).IsBipartite := he ▸ bip
    have ho (v : V) (vx : v ≠ x) (vy : v ≠ y) : Nat.card (H.neighborSet v) = 3 := by
      rw [same v vx vy,ordinary v vx vy]
    change Nat.card (H.neighborSet x) + 1 = _ at dx
    by_cases hy : 4 ≤ Nat.card (H.neighborSet y)
    · have h := degree_eleven_of_bipartite_deletion H hm hne hb apart hy ho
      exact Or.inl (by omega)
    · have allThree (v : V) (vx : v ≠ x) : Nat.card (H.neighborSet v) = 3 := by
        by_cases vy : v = y
        · subst v
          have := hm.2.2.1 y
          change 3 ≤ Nat.card (H.neighborSet y) at this
          omega
        exact ho v vx vy
      rcases unique_apex_eight_or_ten H hm x hb allThree with eight|ten
      · exact Or.inr ⟨by omega,edge,hm,hb,eight,allThree⟩
      · exact Or.inl (by omega)
  · exact Or.inl (degree_eleven_of_bipartite_deletion G m hne bip
      (fun h => edge h.symm) high ordinary)

end Erdos64.EightNeighborApex


