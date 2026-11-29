import Erdos64.ApexParityColor

namespace Erdos64.EightNeighborApex
open SimpleGraph ShortCycleReductions
open scoped Classical
universe u
variable {V : Type u} [Fintype V]

/-- Every incident column of a carrier in the kernel support contributes a
distinct edge of the projection. Its degree is two exactly at the neighbors
of the apex and three elsewhere. Every projected cycle lifts by subdivision. -/
theorem kernel_projection_degrees (G : SimpleGraph V) (m : IsOrderMinimalCounterexample G)
    (x : V) (eight : Nat.card (G.neighborSet x) = 8)
    (ordinary : ∀ v, v ≠ x → Nat.card (G.neighborSet v) = 3)
    (W U : Set V) (hW : G.IsIndepSet W) (hU : G.IsIndepSet U) (dis : Disjoint W U)
    (cover : W ∪ U = ({x} : Set V)ᶜ) (L : Finset ↥U) (ends : ↥W → ↥L × ↥L)
    (pairs : ∀ w, (ends w).1 ≠ (ends w).2 ∧
      L.filter (fun u => G.Adj u.val w.val) = {(ends w).1.val,(ends w).2.val}) :
    (∀ a : ↥L, Nat.card ((midpointProjection ends).neighborSet a) =
      if G.Adj a.val.val x then 2 else 3) ∧
    ¬ HasPowerCycle (midpointProjection ends) := by
  classical
  let old (a : ↥L) := a.val.val
  have inc (a : ↥L) (w : W) : a ∈ Sym2.mk (ends w) ↔ G.Adj (old a) w.val := by
    have h := Finset.ext_iff.mp (pairs w).2 a.val
    simp only [Finset.mem_filter,a.property,true_and,Finset.mem_insert,Finset.mem_singleton] at h
    rw [Sym2.mem_iff]
    exact (or_congr Subtype.ext_iff Subtype.ext_iff).trans h.symm
  have edges (w : W) : G.Adj (old (ends w).1) w.val ∧ G.Adj (old (ends w).2) w.val := by
    exact ⟨(inc _ w).1 (Sym2.mem_iff.mpr (Or.inl rfl)),
      (inc _ w).1 (Sym2.mem_iff.mpr (Or.inr rfl))⟩
  obtain ⟨_,deg,f,hf⟩ := midpointProjection_realizes ends old Subtype.val
    (Subtype.val_injective.comp Subtype.val_injective) Subtype.val_injective
    (fun a w h => Set.disjoint_right.mp dis a.val.property (show old a ∈ W by rw [h]; exact w.property))
    (fun w => (pairs w).1) edges (fun hc => m.2.1 ⟨2,by decide,hc⟩)
  refine ⟨?_,noPowerCycle_of_subdivision_embedding f hf m.2.1⟩
  intro a
  rw [deg,Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp_rw [inc]
  have sizes := (split_rank_at_vertex G m x eight ordinary U W hU hW dis.symm
    (by rwa [Set.union_comm]) a.val).1
  rcases sizes with ⟨marked,_,sz⟩|⟨unmarked,_,sz⟩
  · rw [if_pos marked]
    simpa [old,G.adj_comm] using sz
  · rw [if_neg unmarked]
    simpa [old,G.adj_comm] using sz

/-- All four neighbors of the apex on the carrier shore survive on the
kernel support. Thus the projected graph really has four degree deficits. -/
theorem four_marks_on_kernel (G : SimpleGraph V) (m : IsOrderMinimalCounterexample G)
    (x : V) (eight : Nat.card (G.neighborSet x) = 8)
    (ordinary : ∀ v, v ≠ x → Nat.card (G.neighborSet v) = 3)
    (W U : Set V) (hW : G.IsIndepSet W) (hU : G.IsIndepSet U) (dis : Disjoint W U)
    (cover : W ∪ U = ({x} : Set V)ᶜ) (L : Finset ↥U) (ne : L.Nonempty)
    (kernel : ∀ w : W, Even ((L.filter fun u => G.Adj u.val w.val).card)) :
    (Finset.univ.filter fun a : ↥L => G.Adj a.val.val x).card = 4 := by
  classical
  have contains := left_kernel_contains_marks G m x eight ordinary W U hW hU dis cover L ne kernel
  let D := Finset.univ.filter fun a : ↥L => G.Adj a.val.val x
  let old (a : ↥L) := a.val.val
  have inj : Function.Injective old := Subtype.val_injective.comp Subtype.val_injective
  have image : old '' (↑D : Set ↥L) = G.neighborSet x ∩ U := by
    ext v
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ⟨(Finset.mem_filter.mp ha).2.symm,a.val.property⟩
    · intro h
      let u : U := ⟨v,h.2⟩
      exact ⟨⟨u,contains u h.1.symm⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.1.symm⟩,rfl⟩
  change D.card = 4
  rw [← Set.ncard_coe_finset,← Set.ncard_image_of_injective _ inj,image]
  obtain ⟨fw,fu⟩ := four_cubic_neighbors_of_vertex_deletion G m x hW hU dis cover
  have lw : 4 ≤ (G.neighborSet x ∩ W).ncard := fw.trans (Set.ncard_le_ncard fun _ h => h.1)
  have lu : 4 ≤ (G.neighborSet x ∩ U).ncard := fu.trans (Set.ncard_le_ncard fun _ h => h.1)
  have union := Set.ncard_union_eq (dis.mono (Set.inter_subset_right (s := G.neighborSet x))
    (Set.inter_subset_right (s := G.neighborSet x)))
  have cap := Set.ncard_le_ncard (show (G.neighborSet x ∩ W) ∪ (G.neighborSet x ∩ U) ⊆ G.neighborSet x
    from Set.union_subset Set.inter_subset_left Set.inter_subset_left)
  change (G.neighborSet x).ncard = 8 at eight
  omega

/-- Count degree deficits in the two color classes of a bipartite graph. -/
theorem two_marks_per_color [DecidableEq V] (J : SimpleGraph V) (bip : J.IsBipartite)
    (D : Finset V) (four : D.card = 4)
    (deg : ∀ v, Nat.card (J.neighborSet v) = if v ∈ D then 2 else 3) :
    ∃ s t : Finset V, J.IsBipartiteWith s t ∧ s ∪ t = Finset.univ ∧
      (s ∩ D).card = 2 ∧ (t ∩ D).card = 2 := by
  classical
  obtain ⟨c⟩ := bip
  let s := Finset.univ.filter fun v => c v = 0
  let t := Finset.univ.filter fun v => c v ≠ 0
  have dis : Disjoint s t := Finset.disjoint_filter_filter_neg _ _ _
  have cov : s ∪ t = Finset.univ := Finset.filter_union_filter_neg_eq _ _
  have coloring : J.IsBipartiteWith s t := by
    refine ⟨Finset.disjoint_coe.mpr dis,?_⟩
    intro v w e
    have diff := c.valid e
    simp [s,t]
    by_cases hv : c v = 0
    · exact Or.inl ⟨hv,fun hw => diff (hv.trans hw.symm)⟩
    · exact Or.inr ⟨hv,by omega⟩
  have sumdeg (A : Finset V) :
      (∑ v ∈ A, J.degree v) + (A ∩ D).card = 3 * A.card := by
    have h (v : V) : J.degree v + (if v ∈ D then 1 else 0) = 3 := by
      have hd := deg v
      rw [Nat.card_eq_fintype_card,J.card_neighborSet_eq_degree] at hd
      rw [hd]
      split <;> decide
    have count : ∑ v ∈ A, (if v ∈ D then 1 else 0 : ℕ) = (A ∩ D).card := by
      rw [← Finset.sum_filter]
      simp [Finset.filter_mem_eq_inter]
    rw [← count,← Finset.sum_add_distrib]
    simp [h,Nat.mul_comm]
  have balance := J.isBipartiteWith_sum_degrees_eq coloring
  have union : (s ∩ D) ∪ (t ∩ D) = D := by rw [← Finset.union_inter_distrib_right,cov,Finset.univ_inter]
  have size := Finset.card_union_of_disjoint
    (dis.mono (Finset.inter_subset_left (s₂ := D)) (Finset.inter_subset_left (s₂ := D)))
  rw [union,four] at size
  have ls := sumdeg s
  have rs := sumdeg t
  exact ⟨s,t,coloring,cov,four_marks_split_evenly s.card t.card _ _ size.symm (by omega)⟩

/-- The actual kernel projection has two marked carriers of each color. -/
theorem balanced_kernel_projection (G : SimpleGraph V) (m : IsOrderMinimalCounterexample G)
    (x : V) (eight : Nat.card (G.neighborSet x) = 8)
    (ordinary : ∀ v, v ≠ x → Nat.card (G.neighborSet v) = 3)
    (W U : Set V) (hW : G.IsIndepSet W) (hU : G.IsIndepSet U) (dis : Disjoint W U)
    (cover : W ∪ U = ({x} : Set V)ᶜ) (L : Finset ↥U) (ne : L.Nonempty)
    (kernel : ∀ w : W, Even ((L.filter fun u => G.Adj u.val w.val).card)) :
    let D := Finset.univ.filter fun a : ↥L => G.Adj a.val.val x
    ∃ (ends : ↥W → ↥L × ↥L) (s t : Finset ↥L),
      (∀ w, (ends w).1 ≠ (ends w).2 ∧
        L.filter (fun u => G.Adj u.val w.val) = {(ends w).1.val,(ends w).2.val}) ∧
      (midpointProjection ends).IsBipartiteWith s t ∧ s ∪ t = Finset.univ ∧
      (s ∩ D).card = 2 ∧ (t ∩ D).card = 2 ∧
      (∀ a, Nat.card ((midpointProjection ends).neighborSet a) = if a ∈ D then 2 else 3) := by
  classical
  let D := Finset.univ.filter fun a : ↥L => G.Adj a.val.val x
  obtain ⟨ends,pairs,bip⟩ := exists_bipartite_kernel_projection G m x eight ordinary
    W U hW hU dis cover L ne kernel
  have four := four_marks_on_kernel G m x eight ordinary W U hW hU dis cover L ne kernel
  obtain ⟨hd,_⟩ := kernel_projection_degrees G m x eight ordinary W U hW hU dis cover L ends pairs
  have deg (a : ↥L) : Nat.card ((midpointProjection ends).neighborSet a) =
      if a ∈ D then 2 else 3 := by simpa [D] using hd a
  obtain ⟨s,t,col,cov,left,right⟩ := two_marks_per_color _ bip D four deg
  exact ⟨ends,s,t,pairs,col,cov,left,right,deg⟩

end Erdos64.EightNeighborApex
