import Erdos64.ApexKernelRoutes

namespace Erdos64.EightNeighborApex
open SimpleGraph ShortCycleReductions
open scoped Classical
universe u
variable {U I V : Type u} [Fintype U] [Fintype I] [Fintype V]

/-- Count ordinary incidences by rows and by columns, adding the spokes and
the exceptional column to the cubic degree totals. -/
theorem shore_degree_balance (adj : U → I → Prop) (N T : Finset U) (S : Finset I)
    (equalSides : Fintype.card I + 1 = Fintype.card U)
    (row : ∀ u, (Finset.univ.filter (adj u)).card +
      (if u ∈ N then 1 else 0) + (if u ∈ T then 1 else 0) = 3)
    (col : ∀ i, (Finset.univ.filter fun u => adj u i).card + (if i ∈ S then 1 else 0) = 3) :
    N.card + T.card = S.card + 3 := by
  classical
  have hr := Finset.sum_congr (show Finset.univ = Finset.univ from rfl) (fun u _ => row u)
  have hc := Finset.sum_congr (show Finset.univ = Finset.univ from rfl) (fun i _ => col i)
  simp [Finset.sum_add_distrib] at hr hc
  have flip : (∑ u, (Finset.univ.filter (adj u)).card) =
      ∑ i, (Finset.univ.filter fun u => adj u i).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  omega

theorem degree_in_coordinates (G : SimpleGraph V)
    (e : Option I ⊕ Option U ≃ V) (v : V) :
    Nat.card (G.neighborSet v) =
      ((if G.Adj v (e (.inl none)) then 1 else 0) +
        ∑ i : I, if G.Adj v (e (.inl (some i))) then 1 else 0) +
      ((if G.Adj v (e (.inr none)) then 1 else 0) +
        ∑ u : U, if G.Adj v (e (.inr (some u))) then 1 else 0) := by
  classical
  change Nat.card {w // G.Adj v w} = _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_option]

/-- All numerical side conditions follow by counting in the original graph
once the two shores and their distinguished vertices have been identified. -/
theorem degree_eleven_in_coordinates (G : SimpleGraph V) (m : IsOrderMinimalCounterexample G)
    (e : Option I ⊕ Option U ≃ V)
    (left : ∀ a b : Option I, ¬ G.Adj (e (.inl a)) (e (.inl b)))
    (right : ∀ a b : U, ¬ G.Adj (e (.inr (some a))) (e (.inr (some b))))
    (apart : ¬ G.Adj (e (.inl none)) (e (.inr none)))
    (cubicI : ∀ i : I, Nat.card (G.neighborSet (e (.inl (some i)))) = 3)
    (cubicU : ∀ u : U, Nat.card (G.neighborSet (e (.inr (some u)))) = 3)
    (high : 4 ≤ Nat.card (G.neighborSet (e (.inl none))))
    (equalSides : Fintype.card I + 1 = Fintype.card U)
    (four : 4 ≤ (Finset.univ.filter fun u : U => G.Adj (e (.inr (some u))) (e (.inr none))).card) :
    11 ≤ Nat.card (G.neighborSet (e (.inr none))) := by
  classical
  let adj (u : U) (i : I) := G.Adj (e (.inr (some u))) (e (.inl (some i)))
  let N := Finset.univ.filter fun u : U => G.Adj (e (.inr (some u))) (e (.inl none))
  let T := Finset.univ.filter fun u : U => G.Adj (e (.inr (some u))) (e (.inr none))
  let S := Finset.univ.filter fun i : I => G.Adj (e (.inl (some i))) (e (.inr none))
  have r (u : U) := degree_in_coordinates G e (e (.inr (some u)))
  have row (u : U) : (Finset.univ.filter (adj u)).card + (if u ∈ N then 1 else 0) +
      (if u ∈ T then 1 else 0) = 3 := by
    have h := r u
    rw [cubicU] at h
    simpa [adj,N,T,right,add_comm,add_left_comm,add_assoc] using h.symm
  have col (i : I) : (Finset.univ.filter fun u => adj u i).card + (if i ∈ S then 1 else 0) = 3 := by
    have h := degree_in_coordinates G e (e (.inl (some i)))
    rw [cubicI] at h
    simpa [adj,S,left,add_comm,G.adj_comm] using h.symm
  have hd : 4 ≤ N.card := by
    rw [degree_in_coordinates G e] at high
    simpa [N,left,apart,G.adj_comm] using high
  have hsize := Fintype.card_congr e
  simp only [Fintype.card_sum, Fintype.card_option] at hsize
  have h := degree_eleven_of_shores adj N S m e e.injective
    (fun _ _ h => h.symm) (fun u h => (show G.Adj (e (.inr (some u))) (e (.inl none)) from (Finset.mem_filter.mp h).2).symm)
    (fun _ h => (Finset.mem_filter.mp h).2)
    (fun u => by have := row u; omega)
    (fun i => by have := col i; split <;> rename_i hi <;> simp [hi] at * <;> omega)
    (by rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_option]; omega)
    equalSides four hd (shore_degree_balance adj N T S equalSides row col)
  rw [degree_in_coordinates G e]
  simpa [S,T,G.adj_comm,apart] using h

/-- Coordinates of a partition with a distinguished column. -/
noncomputable def shoreEquiv (x : V) (W U : Set V) (Y : W) (dis : Disjoint W U)
    (cover : W ∪ U = ({x} : Set V)ᶜ) :
    Option {w : W // w ≠ Y} ⊕ Option ↥U ≃ V := by
  classical
  have outside {z : V} (hz : z ∈ W ∪ U) : z ≠ x := by
    rwa [cover] at hz
  let I := {w : W // w ≠ Y}
  let l := Equiv.optionSubtypeNe Y
  let f : Option I ⊕ Option ↥U → V
    | .inl a => (l a).val
    | .inr none => x
    | .inr (some u) => u.val
  have hf : Function.Bijective f := by
    constructor
    · rintro (a|(_|a)) (b|(_|b)) h
      · exact congrArg Sum.inl (l.injective (Subtype.ext h))
      · exact (outside (Or.inl (l a).property) h).elim
      · exact (Set.disjoint_left.mp dis (l a).property ((show (l a).val = b.val from h).symm ▸ b.property)).elim
      · exact (outside (Or.inl (l b).property) h.symm).elim
      · rfl
      · exact (outside (Or.inr b.property) h.symm).elim
      · exact (Set.disjoint_left.mp dis (l b).property ((show a.val = (l b).val from h) ▸ a.property)).elim
      · exact (outside (Or.inr a.property) h).elim
      · exact congrArg (fun z : ↥U => Sum.inr (some z)) (Subtype.ext h)
    · intro z
      by_cases hz : z = x
      · exact ⟨.inr none,hz.symm⟩
      have hc : z ∈ W ∪ U := by rwa [cover]
      rcases hc with hw|hu
      · exact ⟨.inl (l.symm ⟨z,hw⟩),congrArg Subtype.val (l.apply_symm_apply _)⟩
      · exact ⟨.inr (some ⟨z,hu⟩),rfl⟩
  exact Equiv.ofBijective f hf

/-- Nonadjacent high vertices in the original graph. W,U partition the
complement of x into independent sets, with the other high vertex in W. -/
theorem degree_eleven_of_independent_shores (G : SimpleGraph V)
    (m : IsOrderMinimalCounterexample G) (x y : V) (W U : Set V)
    (hW : G.IsIndepSet W) (hU : G.IsIndepSet U) (dis : Disjoint W U)
    (cover : W ∪ U = ({x} : Set V)ᶜ) (hy : y ∈ W) (apart : ¬ G.Adj y x)
    (high : 4 ≤ Nat.card (G.neighborSet y))
    (ordinary : ∀ v, v ≠ x → v ≠ y → Nat.card (G.neighborSet v) = 3) :
    11 ≤ Nat.card (G.neighborSet x) := by
  classical
  have outside {z : V} (hz : z ∈ W ∪ U) : z ≠ x := by
    rwa [cover] at hz
  let Y : W := ⟨y,hy⟩
  let I := {w : W // w ≠ Y}
  let l := Equiv.optionSubtypeNe Y
  let e := shoreEquiv x W U Y dis cover
  have four := (four_cubic_neighbors_of_vertex_deletion G m x hW hU dis cover).2
  let T := Finset.univ.filter fun u : ↥U => G.Adj u.val x
  have ht : 4 ≤ T.card := by
    have sub : {w ∈ G.neighborSet x ∩ U | Nat.card (G.neighborSet w) = 3} ⊆
        Subtype.val '' (↑T : Set ↥U) := by
      intro z hz
      exact ⟨⟨z,hz.1.2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz.1.1.symm⟩,rfl⟩
    have hh := four.trans (Set.ncard_le_ncard sub)
    simpa [Set.ncard_image_of_injective _ Subtype.val_injective] using hh
  obtain ⟨u,hu⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
  have sizes := (equal_shores_of_vertex_deletion G m hW hU ⟨y,hy⟩ ⟨u,u.property⟩ dis cover).1
  have hl := Fintype.card_congr l
  change Nat.card W = Nat.card U at sizes
  simp only [Nat.card_eq_fintype_card] at sizes
  rw [Fintype.card_option] at hl
  apply degree_eleven_in_coordinates (I := I) (U := ↥U) G m e
  · intro a b h
    exact hW (l a).property (l b).property h.ne h
  · intro a b h
    exact hU a.property b.property h.ne h
  · simpa [e,shoreEquiv,l,Y,Equiv.optionSubtypeNe] using apart
  · intro i
    change Nat.card (G.neighborSet ((l (some i)).val)) = 3
    apply ordinary _ (outside (Or.inl (l (some i)).property))
    intro h
    exact i.property (Subtype.ext (by simpa [l,Equiv.optionSubtypeNe] using h))
  · intro a
    apply ordinary _ (outside (Or.inr a.property))
    intro h
    exact Set.disjoint_left.mp dis hy ((show a.val = y from h) ▸ a.property)
  · simpa [e,shoreEquiv,l,Y,Equiv.optionSubtypeNe] using high
  · exact hl.trans sizes
  · exact ht

/-- A two-coloring after deleting x supplies independent shores in the
original vertex type whose union is exactly the complement of x. -/
theorem independent_shores_of_deletion (G : SimpleGraph V) (x : V)
    (bip : (G.induce ({x} : Set V)ᶜ).IsBipartite) :
    ∃ W U : Set V, G.IsIndepSet W ∧ G.IsIndepSet U ∧ Disjoint W U ∧
      W ∪ U = ({x} : Set V)ᶜ := by
  classical
  obtain ⟨c⟩ := bip

  let W : Set V := {v | ∃ h : v ≠ x, c ⟨v,h⟩ = (0 : Fin 2)}
  let U : Set V := {v | ∃ h : v ≠ x, c ⟨v,h⟩ ≠ (0 : Fin 2)}
  refine ⟨W,U,?_,?_,?_,?_⟩
  · rintro a ⟨ha,ea⟩ b ⟨hb,eb⟩ _ hab
    exact (c.valid (show (G.induce ({x} : Set V)ᶜ).Adj ⟨a,ha⟩ ⟨b,hb⟩ from hab))
      (ea.trans eb.symm)
  · rintro a ⟨ha,ea⟩ b ⟨hb,eb⟩ _ hab
    have h := c.valid (show (G.induce ({x} : Set V)ᶜ).Adj ⟨a,ha⟩ ⟨b,hb⟩ from hab)
    omega
  · exact Set.disjoint_left.mpr fun _ ⟨_,ea⟩ ⟨_,eb⟩ => eb ea
  · ext v
    change ((∃ h : v ≠ x, _) ∨ (∃ h : v ≠ x, _)) ↔ v ≠ x
    constructor
    · rintro (⟨h,_⟩|⟨h,_⟩) <;> exact h
    · intro h
      by_cases eq : c ⟨v,h⟩ = (0 : Fin 2)
      · exact Or.inl ⟨h,eq⟩
      · exact Or.inr ⟨h,eq⟩

/-- The nonadjacent case of the second assertion of Theorem 6.14, stated
without any choice of coordinates, cardinality identities, or designated shores. -/
theorem degree_eleven_of_bipartite_deletion (G : SimpleGraph V)
    (m : IsOrderMinimalCounterexample G) {x y : V} (hne : y ≠ x)
    (bip : (G.induce ({x} : Set V)ᶜ).IsBipartite) (apart : ¬ G.Adj y x)
    (high : 4 ≤ Nat.card (G.neighborSet y))
    (ordinary : ∀ v, v ≠ x → v ≠ y → Nat.card (G.neighborSet v) = 3) :
    11 ≤ Nat.card (G.neighborSet x) := by
  obtain ⟨W,U,hW,hU,dis,cover⟩ := independent_shores_of_deletion G x bip
  have hy : y ∈ W ∪ U := by rwa [cover]
  rcases hy with hy|hy
  · exact degree_eleven_of_independent_shores G m x y W U hW hU dis cover hy apart high ordinary
  · rw [Set.union_comm] at cover
    exact degree_eleven_of_independent_shores G m x y U W hU hW dis.symm cover hy apart high ordinary
end Erdos64.EightNeighborApex





