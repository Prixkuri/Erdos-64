import Erdos64.ApexSplitRank
import Erdos64.ApexShoreDegrees

namespace Erdos64.EightNeighborApex
open SimpleGraph ShortCycleReductions
open scoped Classical
universe u
variable {V : Type u} [Fintype V]

set_option maxHeartbeats 800000 in
/-- The split matrix of the actual bipartite deletion, for any column of
either shore (interchange W and U to choose the other side). -/

theorem split_rank_at_vertex (G : SimpleGraph V) (m : IsOrderMinimalCounterexample G)
    (x : V) (eight : Nat.card (G.neighborSet x) = 8)
    (ordinary : ∀ v, v ≠ x → Nat.card (G.neighborSet v) = 3)
    (W U : Set V) (hW : G.IsIndepSet W) (hU : G.IsIndepSet U) (dis : Disjoint W U)
    (cover : W ∪ U = ({x} : Set V)ᶜ) (z : W) :
    let I := {w : W // w ≠ z}
    let adj := fun (u : U) (i : I) => G.Adj u.val i.val.val
    let N := Finset.univ.filter fun u : U => G.Adj u.val z.val
    let S := Finset.univ.filter fun i : I => G.Adj i.val.val x
    ((G.Adj z.val x ∧ S.card = 3 ∧ N.card = 2) ∨
      (¬ G.Adj z.val x ∧ S.card = 4 ∧ N.card = 3)) ∧
    Function.Surjective (evenSelection adj N S) ∧ Function.Surjective (splitSelection adj N) ∧
      Module.finrank (ZMod 2) (LinearMap.ker (splitSelection adj N)) + 1 = N.card := by
  classical
  dsimp only

  let adj (u : U) (i : {w : W // w ≠ z}) := G.Adj u.val i.val.val
  let N := Finset.univ.filter fun u : U => G.Adj u.val z.val
  let S := Finset.univ.filter fun i : {w : W // w ≠ z} => G.Adj i.val.val x
  let T := Finset.univ.filter fun u : U => G.Adj u.val x
  let e := shoreEquiv x W U z dis cover
  have outside {v : V} (hv : v ∈ W ∪ U) : v ≠ x := by rwa [cover] at hv
  have indepW (a b : W) : ¬ G.Adj a.val b.val := fun h => hW a.property b.property h.ne h
  have indepU (a b : U) : ¬ G.Adj a.val b.val := fun h => hU a.property b.property h.ne h
  have r (u : U) := (degree_in_coordinates G e u.val).symm.trans
    (ordinary _ (outside (Or.inr u.property)))
  have row (u : U) : (Finset.univ.filter (adj u)).card + (if u ∈ N then 1 else 0) +
      (if u ∈ T then 1 else 0) = 3 := by
    simpa [adj,N,T,e,shoreEquiv,Equiv.optionSubtypeNe,indepU,add_comm,add_left_comm,add_assoc]
      using r u
  have col (i : {w : W // w ≠ z}) : (Finset.univ.filter fun u => adj u i).card + (if i ∈ S then 1 else 0) = 3 := by
    have h := (degree_in_coordinates G e i.val.val).symm.trans
      (ordinary _ (outside (Or.inl i.val.property)))
    simpa [adj,S,e,shoreEquiv,Equiv.optionSubtypeNe,indepW,G.adj_comm,add_comm] using h
  have hz : N.card + (if G.Adj z.val x then 1 else 0) = 3 := by
    have h := (degree_in_coordinates G e z.val).symm.trans (ordinary _ (outside (Or.inl z.property)))
    simpa [N,e,shoreEquiv,Equiv.optionSubtypeNe,indepW,G.adj_comm,add_comm] using h
  have total : S.card + T.card + (if G.Adj z.val x then 1 else 0) = 8 := by
    have h := (degree_in_coordinates G e x).symm.trans eight
    simpa [S,T,e,shoreEquiv,Equiv.optionSubtypeNe,G.adj_comm,add_comm,add_left_comm,add_assoc] using h
  have four := (four_cubic_neighbors_of_vertex_deletion G m x hW hU dis cover).2
  have fourT : 4 ≤ T.card := by
    have sub : {w ∈ G.neighborSet x ∩ U | Nat.card (G.neighborSet w) = 3} ⊆
        Subtype.val '' (↑T : Set ↥U) := fun v h =>
      ⟨⟨v,h.1.2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.1.1.symm⟩,rfl⟩
    simpa [Set.ncard_image_of_injective _ Subtype.val_injective] using four.trans (Set.ncard_le_ncard sub)
  obtain ⟨u,hu⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
  have sizes := (equal_shores_of_vertex_deletion G m hW hU ⟨_,z.property⟩ ⟨_,u.property⟩ dis cover).1
  change Nat.card W = Nat.card U at sizes
  simp only [Nat.card_eq_fintype_card] at sizes
  have bal := Fintype.card_congr (Equiv.optionSubtypeNe z)
  rw [Fintype.card_option] at bal
  have eqn := shore_degree_balance adj N T S (bal.trans sizes)
    (fun u => by
      have h := row u
      by_cases hn : u ∈ N <;> by_cases ht : u ∈ T <;> simpa only [hn, ht, if_true, if_false] using h)
    (fun i => by
      have h := col i
      by_cases hi : i ∈ S <;> simpa only [hi, if_true, if_false] using h)
  have cases' : (G.Adj z.val x ∧ S.card = 3 ∧ N.card = 2) ∨
      (¬ G.Adj z.val x ∧ S.card = 4 ∧ N.card = 3) := by
    by_cases h : G.Adj z.val x
    · simp only [if_pos h] at hz total
      exact Or.inl ⟨h,by omega,by omega⟩
    · simp only [if_neg h] at hz total
      exact Or.inr ⟨h,by omega,by omega⟩
  refine ⟨cases',?_⟩
  have hs := Fintype.card_congr e
  simp only [Fintype.card_sum,Fintype.card_option] at hs
  apply split_rank_of_routes adj N S m e e.injective
  · exact fun _ _ h => h.symm
  · exact fun u h => (show G.Adj u.val z.val from (Finset.mem_filter.mp h).2).symm
  · exact fun i h => (Finset.mem_filter.mp h).2
  · intro u
    have h := row u
    by_cases hn : u ∈ N <;> simp only [hn, if_true, if_false] at h ⊢ <;> omega
  · intro i
    have h := col i
    by_cases hi : i ∈ S <;> simp only [hi, if_true, if_false] at h ⊢ <;> omega
  · rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_option]; omega
  · exact bal.trans sizes
  · exact cases'.imp And.right And.right

/-- A nonempty left-kernel support of the actual deletion meets every
column in two incidences. It selects a pair at every midpoint at once. -/
theorem left_kernel_neighbors (G : SimpleGraph V) (m : IsOrderMinimalCounterexample G)
    (x : V) (eight : Nat.card (G.neighborSet x) = 8)
    (ordinary : ∀ v, v ≠ x → Nat.card (G.neighborSet v) = 3)
    (W U : Set V) (hW : G.IsIndepSet W) (hU : G.IsIndepSet U) (dis : Disjoint W U)
    (cover : W ∪ U = ({x} : Set V)ᶜ) (L : Finset ↥U) (ne : L.Nonempty)
    (kernel : ∀ w : W, Even ((L.filter fun u => G.Adj u.val w.val).card)) :
    ∀ w : W, (L.filter fun u => G.Adj u.val w.val).card = 2 := by
  classical
  intro w
  obtain ⟨sizes,_,full,_⟩ := split_rank_at_vertex G m x eight ordinary W U hW hU dis cover w
  let N := Finset.univ.filter fun u : U => G.Adj u.val w.val
  let adj := fun (u : U) (i : {a : W // a ≠ w}) => G.Adj u.val i.val.val
  have hd : N.card ≤ 3 := by
    rcases sizes with ⟨_,_,hz⟩|⟨_,_,hz⟩ <;> exact hz.le.trans (by decide)

  have h := two_neighbors_in_left_kernel adj N L ne hd (fun i => kernel i.val) (by simpa [N] using kernel w) full
  simpa [N] using h

/-- All four marks of the carrier shore lie in every nonempty left-kernel
support. Their two-step route incidences have no prescribed free carrier. -/
theorem left_kernel_contains_marks (G : SimpleGraph V) (m : IsOrderMinimalCounterexample G)
    (x : V) (eight : Nat.card (G.neighborSet x) = 8)
    (ordinary : ∀ v, v ≠ x → Nat.card (G.neighborSet v) = 3)
    (W U : Set V) (hW : G.IsIndepSet W) (hU : G.IsIndepSet U) (dis : Disjoint W U)
    (cover : W ∪ U = ({x} : Set V)ᶜ) (L : Finset ↥U) (ne : L.Nonempty)
    (kernel : ∀ w : W, Even ((L.filter fun u => G.Adj u.val w.val).card)) :
    ∀ u : U, G.Adj u.val x → u ∈ L := by
  classical
  let ends (w : W) := L.filter fun u => G.Adj u.val w.val
  let T := Finset.univ.filter fun u : U => G.Adj u.val x
  let D := T.filter fun u => u ∈ L
  obtain ⟨u0,hu0⟩ := ne
  letI : Nonempty ↥U := ⟨u0⟩
  obtain ⟨fw,fu⟩ := four_cubic_neighbors_of_vertex_deletion G m x hW hU dis cover
  have lw : 4 ≤ (G.neighborSet x ∩ W).ncard := fw.trans (Set.ncard_le_ncard fun _ h => h.1)
  obtain ⟨w0, hw0⟩ := Set.nonempty_of_ncard_ne_zero (show (G.neighborSet x ∩ W).ncard ≠ 0 by omega)
  let z : W := ⟨w0,hw0.2⟩
  let l := Equiv.optionSubtypeNe z
  let e := shoreEquiv x W U z dis cover
  let f : ↥U ⊕ Option ↥W → V := Sum.elim Subtype.val (fun o => o.elim x Subtype.val)
  have outside {v : V} (hv : v ∈ W ∪ U) : v ≠ x := by rwa [cover] at hv
  have inj : Function.Injective f := by
    rintro (a|(_|a)) (b|(_|b)) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact (outside (Or.inr a.property) h).elim
    · exact (Set.disjoint_right.mp dis a.property ((show a.val = b.val from h).symm ▸ b.property)).elim
    · exact (outside (Or.inr b.property) h.symm).elim
    · rfl
    · exact (outside (Or.inl b.property) h.symm).elim
    · exact (Set.disjoint_left.mp dis a.property ((show a.val = b.val from h).symm ▸ b.property)).elim
    · exact (outside (Or.inl a.property) h).elim
    · exact congrArg (fun t : W => Sum.inr (some t)) (Subtype.ext h)
  have sizeW := Fintype.card_congr l
  have sizeV := Fintype.card_congr e
  have eq := (equal_shores_of_vertex_deletion G m hW hU ⟨_,z.property⟩ ⟨_,u0.property⟩ dis cover).1
  change Nat.card W = Nat.card U at eq
  simp only [Nat.card_eq_fintype_card,Fintype.card_sum,Fintype.card_option] at sizeW sizeV eq
  have total (u : U) : (Finset.univ.filter fun w : W => G.Adj u.val w.val).card +
      (if u ∈ T then 1 else 0) = 3 := by
    have deg := (degree_in_coordinates G e u.val).symm.trans (ordinary _ (outside (Or.inr u.property)))
    have ind (b : U) : ¬ G.Adj u.val b.val := fun h => hU u.property b.property h.ne h
    have sum := Equiv.sum_comp l (fun w : W => if G.Adj u.val w.val then (1 : ℕ) else 0)
    rw [Fintype.sum_option] at sum
    simp [l,Equiv.optionSubtypeNe] at sum
    simpa [e,shoreEquiv,Equiv.optionSubtypeNe,ind,T,← sum,add_assoc,add_comm,add_left_comm] using deg
  have us (u : U) : uses ends u = (if u ∈ L then
      (Finset.univ.filter fun w : W => G.Adj u.val w.val).card else 0) := by
    by_cases h : u ∈ L <;> simp [uses,ends,h]
  have pair := left_kernel_neighbors G m x eight ordinary W U hW hU dis cover L ⟨u0,hu0⟩ kernel
  have hd := four_marked_carriers m f inj ends D
    (fun w u h => (Finset.mem_filter.mp h).2)
    (fun u h => (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2)
    (fun w => Or.inr (pair w)) ⟨z,Finset.card_pos.mp (by rw [show (ends z).card = 2 from pair z]; decide)⟩
    (fun u => by
      rw [us]; have h := total u
      by_cases ht : u ∈ T <;> by_cases hl : u ∈ L <;> simp [D,ht,hl] at h ⊢ <;> omega)
    (by simp only [Nat.card_eq_fintype_card]; omega)
  have hT : (G.neighborSet x ∩ U).ncard = T.card := by
    have him : Subtype.val '' (↑T : Set ↥U) = G.neighborSet x ∩ U := by
      ext v
      exact ⟨fun ⟨u,hu,he⟩ => he ▸ ⟨(Finset.mem_filter.mp hu).2.symm,u.property⟩,
        fun h => ⟨⟨v,h.2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.1.symm⟩,rfl⟩⟩
    rw [← him,Set.ncard_image_of_injective _ Subtype.val_injective,Set.ncard_coe_finset]
  have union := Set.ncard_union_eq (dis.mono (Set.inter_subset_right (s := G.neighborSet x))
    (Set.inter_subset_right (s := G.neighborSet x)))
  have cap := Set.ncard_le_ncard (show (G.neighborSet x ∩ W) ∪ (G.neighborSet x ∩ U) ⊆ G.neighborSet x
    from Set.union_subset Set.inter_subset_left Set.inter_subset_left)
  change (G.neighborSet x).ncard = 8 at eight
  have heq : D = T := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
  intro u hu
  have hit : u ∈ D := heq.symm ▸ (show u ∈ T from Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩)
  exact (Finset.mem_filter.mp hit).2

end Erdos64.EightNeighborApex







