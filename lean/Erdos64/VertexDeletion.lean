import Erdos64.BipartiteCore

namespace Erdos64.ShortCycleReductions

open SimpleGraph

universe u

variable {V : Type u} [Fintype V] (G : SimpleGraph V)

private def keepRootNeighbors (x : V) (S : Set V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ (a = x → b ∈ S) ∧ (b = x → a ∈ S)
  symm := fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩
  loopless := fun _ h => h.1.ne rfl

private theorem low_degree_bound_of_shores (hG : IsOrderMinimalCounterexample G) (x : V)
    {S T : Set V} (hS : G.IsIndepSet S) (hT : G.IsIndepSet T) (hdisj : Disjoint S T)
    (hcover : S ∪ T = ({x} : Set V)ᶜ) (hretained : 2 ≤ (G.neighborSet x ∩ S).ncard) :
    let d := {w ∈ G.neighborSet x ∩ T | Nat.card (G.neighborSet w) = 3}.ncard
    4 ≤ d + 1 ∧ (3 ≤ (G.neighborSet x ∩ S).ncard → 4 ≤ d) := by
  classical
  let H := keepRootNeighbors G x S
  let D : Set V := {w ∈ G.neighborSet x ∩ T | Nat.card (G.neighborSet w) = 3}
  let L : Set V := {w | Nat.card (H.neighborSet w) < 3}
  have hSx : x ∉ S := by
    intro hx
    have he : x ∈ S ∪ T := Or.inl hx
    rw [hcover] at he
    exact he rfl
  have hpart (w : V) (hw : w ≠ x) : w ∈ S ∨ w ∈ T := by
    have he : w ∈ ({x} : Set V)ᶜ := hw
    rw [← hcover] at he
    exact he
  have hc : H.IsBipartiteWith S (insert x T) := by
    refine ⟨Set.disjoint_insert_right.mpr ⟨hSx, hdisj⟩, ?_⟩
    intro a b hab
    change G.Adj a b ∧ (a = x → b ∈ S) ∧ (b = x → a ∈ S) at hab
    by_cases ha : a = x
    · exact Or.inr ⟨Set.mem_insert_iff.mpr (Or.inl ha), hab.2.1 ha⟩
    by_cases hb : b = x
    · exact Or.inl ⟨hab.2.2 hb, Set.mem_insert_iff.mpr (Or.inl hb)⟩
    rcases hpart a ha with haS | haT <;> rcases hpart b hb with hbS | hbT
    · exact (hS haS hbS hab.1.ne hab.1).elim
    · exact Or.inl ⟨haS, Set.mem_insert_of_mem _ hbT⟩
    · exact Or.inr ⟨Set.mem_insert_of_mem _ haT, hbS⟩
    · exact (hT haT hbT hab.1.ne hab.1).elim
  have hx : H.neighborSet x = G.neighborSet x ∩ S := by
    ext w
    change (G.Adj x w ∧ (x = x → w ∈ S) ∧ (w = x → x ∈ S)) ↔ G.Adj x w ∧ w ∈ S
    exact ⟨fun h => ⟨h.1, h.2.1 rfl⟩,
      fun h => ⟨h.1, fun _ => h.2, fun he => (h.1.ne he.symm).elim⟩⟩
  have hsame (w : V) (hw : w ≠ x) (hwS : w ∈ S) : H.neighborSet w = G.neighborSet w := by
    ext z
    change (G.Adj w z ∧ (w = x → z ∈ S) ∧ (z = x → w ∈ S)) ↔ G.Adj w z
    simp [hw, hwS]
  have hdeleted (w : V) (hw : w ≠ x) (hwT : w ∈ T) :
      H.neighborSet w = G.neighborSet w \ {x} := by
    have hn := Set.disjoint_right.mp hdisj hwT
    ext z
    change (G.Adj w z ∧ (w = x → z ∈ S) ∧ (z = x → w ∈ S)) ↔ G.Adj w z ∧ z ≠ x
    simp [hw, hn]
  have hmin (w : V) : 2 ≤ Nat.card (H.neighborSet w) := by
    by_cases hw : w = x
    · subst w
      rw [hx]
      exact hretained
    rcases hpart w hw with hs | ht
    · rw [hsame w hw hs]
      exact (by decide : 2 ≤ 3).trans (hG.2.2.1 w)
    rw [hdeleted w hw ht]
    have h := Set.pred_ncard_le_ncard_diff_singleton (G.neighborSet w) x
    have hv := hG.2.2.1 w
    change 2 ≤ (G.neighborSet w \ {x}).ncard
    change 3 ≤ (G.neighborSet w).ncard at hv
    omega
  have hlow {w : V} (hw : w ≠ x) (hwL : w ∈ L) : w ∈ D := by
    change Nat.card (H.neighborSet w) < 3 at hwL
    rcases hpart w hw with hs | ht
    · rw [hsame w hw hs] at hwL
      exact ((not_lt_of_ge (hG.2.2.1 w)) hwL).elim
    rw [hdeleted w hw ht] at hwL
    have hadj : x ∈ G.neighborSet w := by
      by_contra hn
      have he : G.neighborSet w \ {x} = G.neighborSet w := by
        ext z
        simp only [Set.mem_diff, Set.mem_singleton_iff, and_iff_left_iff_imp]
        exact fun hz he => hn (he ▸ hz)
      rw [he] at hwL
      exact (not_lt_of_ge (hG.2.2.1 w)) hwL
    have he := Set.ncard_diff_singleton_add_one hadj
    change (G.neighborSet w \ {x}).ncard < 3 at hwL
    have hw' := hG.2.2.1 w
    change 3 ≤ (G.neighborSet w).ncard at hw'
    exact ⟨⟨(show G.Adj w x from hadj).symm, ht⟩,
      show (G.neighborSet w).ncard = 3 from by omega⟩
  letI := hG.1
  have hcycle : ¬ H.IsAcyclic := Erdos64.HighEvenGirth.not_acyclic_of_min_two (G := H) (fun w => by
    rw [← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
    exact hmin w)
  have h₄ := four_low_degree_of_bipartite_subgraph G H (⟨id, fun h => h.1⟩)
    Function.injective_id hG hc.isBipartite hcycle
  change 4 ≤ L.ncard at h₄
  change 4 ≤ D.ncard + 1 ∧ _
  constructor
  · apply h₄.trans
    refine (Set.ncard_le_ncard ?_).trans (Set.ncard_insert_le x D)
    intro w hw
    by_cases he : w = x
    · exact Set.mem_insert_iff.mpr (Or.inl he)
    · exact Set.mem_insert_of_mem _ (hlow he hw)
  · intro hret
    apply h₄.trans
    refine Set.ncard_le_ncard ?_ (Set.toFinite D)
    intro w hw
    by_cases he : w = x
    · subst w
      have hr : 3 ≤ Nat.card (H.neighborSet x) := by rw [hx]; exact hret
      exact ((not_lt_of_ge hr) (show Nat.card (H.neighborSet x) < 3 from hw)).elim
    · exact hlow he hw

/-- In a bipartition after deleting one vertex from an order-minimal counterexample,
each class contains at least four of its degree-three neighbours. -/
theorem four_cubic_neighbors_of_vertex_deletion (hG : IsOrderMinimalCounterexample G) (x : V)
    {S T : Set V} (hS : G.IsIndepSet S) (hT : G.IsIndepSet T) (hdisj : Disjoint S T)
    (hcover : S ∪ T = ({x} : Set V)ᶜ) :
    4 ≤ {w ∈ G.neighborSet x ∩ S | Nat.card (G.neighborSet w) = 3}.ncard ∧
      4 ≤ {w ∈ G.neighborSet x ∩ T | Nat.card (G.neighborSet w) = 3}.ncard := by
  classical
  let N := G.neighborSet x
  let d (U : Set V) := {w ∈ N ∩ U | Nat.card (G.neighborSet w) = 3}.ncard
  have hd (U : Set V) : d U ≤ (N ∩ U).ncard := Set.ncard_le_ncard (fun _ h => h.1)
  have hsum : (N ∩ S).ncard + (N ∩ T).ncard = N.ncard := by
    rw [← Set.ncard_union_eq (hdisj.mono Set.inter_subset_right Set.inter_subset_right),
      ← Set.inter_union_distrib_left, hcover]
    congr 1
    exact Set.inter_eq_left.mpr (fun _ h => (show G.Adj x _ from h).ne.symm)
  have hN : 3 ≤ N.ncard := hG.2.2.1 x
  have hsmaller {A B : Set V} (ha : G.IsIndepSet A) (hb : G.IsIndepSet B)
      (hab : Disjoint A B) (hAB : A ∪ B = ({x} : Set V)ᶜ)
      (hsum : 3 ≤ (N ∩ A).ncard + (N ∩ B).ncard)
      (h : (N ∩ A).ncard ≤ (N ∩ B).ncard) : 4 ≤ (N ∩ A).ncard := by
    have hB : 2 ≤ (N ∩ B).ncard := by omega
    obtain ⟨hlo, hhi⟩ := low_degree_bound_of_shores G hG x hb ha hab.symm
      ((Set.union_comm B A).trans hAB) hB
    change 4 ≤ d A + 1 at hlo
    change 3 ≤ (N ∩ B).ncard → 4 ≤ d A at hhi
    have hs := hd A
    exact (hhi (by omega)).trans hs
  have hboth : 4 ≤ (N ∩ S).ncard ∧ 4 ≤ (N ∩ T).ncard := by
    rcases le_total (N ∩ S).ncard (N ∩ T).ncard with h | h
    · have hc := hsmaller hS hT hdisj hcover (by omega) h
      exact ⟨hc, hc.trans h⟩
    · have hc := hsmaller hT hS hdisj.symm ((Set.union_comm T S).trans hcover) (by omega) h
      exact ⟨hc.trans h, hc⟩
  exact ⟨(low_degree_bound_of_shores G hG x hT hS hdisj.symm
    ((Set.union_comm T S).trans hcover) ((by decide : 2 ≤ 4).trans hboth.2)).2
    ((by decide : 3 ≤ 4).trans hboth.2),
    (low_degree_bound_of_shores G hG x hS hT hdisj hcover ((by decide : 2 ≤ 4).trans hboth.1)).2
      ((by decide : 3 ≤ 4).trans hboth.1)⟩

end Erdos64.ShortCycleReductions
