import Erdos64.ApexInverseLabels

namespace Erdos64.EightNeighborApex
open ShortCycleReductions
open scoped Classical
universe u
variable {U W V : Type u} [Fintype U] [Fintype W]

/-- Classify the images of the two- and three-element neighborhoods.
The enumeration names the same four marked columns for every row. -/
theorem classify_inverse_labels [DecidableEq W] (adj : U → W → Prop) (mark : W → Prop)
    (name : Fin 4 ≃ {w // mark w}) (b : U → W → ZMod 2)
    (sum : ∀ z i, (∑ u ∈ Finset.univ.filter (fun u => adj u z), b u i) =
      if i = z then 1 else 0)
    (sizes : ∀ z, (Finset.univ.filter fun u => adj u z).card = if mark z then 2 else 3)
    (weight : ∀ z u, adj u z →
      let F := Finset.univ.filter fun i : {w // w ≠ z} => mark i.val
      let k := (F.filter fun i => b u i.val ≠ 0).card
      k ≠ 0 ∧ k ≠ 2 ∧ (mark z → k = 3)) :
    ∃ label : U → Label, ∀ z,
      let N := Finset.univ.filter fun u => adj u z
      (∀ i, (name i).val = z →
        N.image label = {Finset.univ,Finset.univ.erase i}) ∧
      (¬ mark z → ∃ i : Fin 4, N.image label = {Finset.univ,{i},Finset.univ.erase i}) := by
  classical
  let label (u : U) := Finset.univ.filter fun i => b u (name i).val ≠ 0
  refine ⟨label,fun z => ?_⟩
  let N := Finset.univ.filter fun u => adj u z
  let F := Finset.univ.filter fun i : {w // w ≠ z} => mark i.val
  have wt {u : U} (hu : u ∈ N) := weight z u (Finset.mem_filter.mp hu).2
  have coords (u : U) :
      ((label u).filter fun i => (name i).val ≠ z).card =
      (F.filter fun w => b u w.val ≠ 0).card := by
    apply Finset.card_bij (fun i hi => ⟨(name i).val,(Finset.mem_filter.mp hi).2⟩)
    · intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,(name i).property⟩,
        (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2⟩
    · intro i hi j hj eq
      exact name.injective (Subtype.ext (congrArg (fun w : {w : W // w ≠ z} => w.val) eq))
    · intro w hw
      let m : {w // mark w} := ⟨w.val,(Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2⟩
      refine ⟨name.symm m,?_,?_⟩
      · simpa [label,m] using And.intro (Finset.mem_filter.mp hw).2 w.property
      · exact Subtype.ext (congrArg (fun w : {w // mark w} => w.val) (name.apply_symm_apply m))
  constructor
  · intro i hi
    have marked : mark z := hi ▸ (name i).property
    obtain ⟨a,c,ac,pair⟩ := Finset.card_eq_two.mp (show N.card = 2 by simpa [N,marked] using sizes z)
    have mem (u : U) (hu : u ∈ N) : ∀ j ≠ i, j ∈ label u := by
      have sub : (label u).filter (fun j => (name j).val ≠ z) ⊆ Finset.univ.erase i := by
        intro j hj
        exact Finset.mem_erase.mpr ⟨fun eq => (Finset.mem_filter.mp hj).2 (eq ▸ hi),Finset.mem_univ _⟩
      have same := Finset.eq_of_subset_of_card_le sub (by rw [coords,(wt hu).2.2 marked]; simp)
      intro j diff
      exact Finset.mem_of_mem_filter _ (same.symm ▸ Finset.mem_erase.mpr ⟨diff,Finset.mem_univ _⟩)
    have xor : symmDiff (label a) (label c) = {i} := by
      ext j
      have h := sum z (name j).val
      change (∑ r ∈ N, b r (name j).val) = _ at h
      rw [pair,Finset.sum_pair ac] at h
      have eq : (name j).val = z ↔ j = i := ⟨fun e => name.injective (Subtype.ext (e.trans hi.symm)),fun e => e ▸ hi⟩
      rw [if_congr eq rfl rfl] at h
      simp only [Finset.mem_symmDiff,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton,label]
      generalize b a (name j).val = p at h ⊢
      generalize b c (name j).val = q at h ⊢
      by_cases d : j = i <;> simp only [d,if_true,if_false,iff_true,iff_false] at h ⊢ <;>
        revert h <;> revert p q <;> decide
    have cls := marked_labels i _ _ (fun j h => ⟨mem a (by simp [pair]) j h,mem c (by simp [pair]) j h⟩) xor
    change N.image label = _
    rcases cls with h|h <;> simp [pair,h.1,h.2,Finset.pair_comm]
  · intro unmarked
    obtain ⟨a,c,d,ac,ad,cd,triple⟩ := Finset.card_eq_three.mp
      (show N.card = 3 by simpa [N,unmarked] using sizes z)
    have weights (u : U) (hu : u ∈ N) : (label u).card ≠ 0 ∧ (label u).card ≠ 2 := by
      have all (j : Fin 4) : (name j).val ≠ z := fun eq => unmarked (eq ▸ (name j).property)
      have card := coords u
      simp [all] at card
      rw [card]
      exact ⟨(wt hu).1,(wt hu).2.1⟩
    have xor : symmDiff (label a) (label c) = label d := by
      ext j
      have h := sum z (name j).val
      change (∑ r ∈ N, b r (name j).val) = _ at h
      have nz : (name j).val ≠ z := fun eq => unmarked (eq ▸ (name j).property)
      simp [triple,ac,ad,cd,nz] at h
      simp only [Finset.mem_symmDiff,label,Finset.mem_filter,Finset.mem_univ,true_and]
      revert h
      generalize b a (name j).val = p
      generalize b c (name j).val = q
      generalize b d (name j).val = r
      revert p q r
      decide
    have cls := unmarked_labels (label a) (label c) (label d) (by
      intro v hv
      simp only [Finset.mem_insert,Finset.mem_singleton] at hv
      rcases hv with rfl|rfl|rfl <;> apply weights <;> simp [triple]) xor
    change ∃ i : Fin 4, N.image label = _
    simpa [triple] using cls

/-- The four marks and classified labels exist simultaneously on the
actual shores of the eight-degree deletion. -/
theorem apex_classified_neighborhoods [Fintype V] (G : SimpleGraph V)
    (m : IsOrderMinimalCounterexample G) (x : V) (eight : Nat.card (G.neighborSet x) = 8)
    (ordinary : ∀ v, v ≠ x → Nat.card (G.neighborSet v) = 3)
    (W U : Set V) (hW : G.IsIndepSet W) (hU : G.IsIndepSet U) (dis : Disjoint W U)
    (cover : W ∪ U = ({x} : Set V)ᶜ) :
    ∃ (name : Fin 4 ≃ {w : W // G.Adj w.val x}) (label : ↥U → Label), ∀ z : W,
      let N := Finset.univ.filter fun u : U => G.Adj u.val z.val
      (∀ i, (name i).val = z → N.image label = {Finset.univ,Finset.univ.erase i}) ∧
      (¬ G.Adj z.val x → ∃ i : Fin 4, N.image label = {Finset.univ,{i},Finset.univ.erase i}) := by
  classical
  let M := {w : W // G.Adj w.val x}
  let e : M ≃ ↥(G.neighborSet x ∩ W) :=
    { toFun := fun w => ⟨w.val.val,w.property.symm,w.val.property⟩
      invFun := fun w => ⟨⟨w.val,w.property.2⟩,w.property.1.symm⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  obtain ⟨fw,fu⟩ := four_cubic_neighbors_of_vertex_deletion G m x hW hU dis cover
  have lw : 4 ≤ (G.neighborSet x ∩ W).ncard := fw.trans (Set.ncard_le_ncard fun _ h => h.1)
  have lu : 4 ≤ (G.neighborSet x ∩ U).ncard := fu.trans (Set.ncard_le_ncard fun _ h => h.1)
  have union := Set.ncard_union_eq (dis.mono (Set.inter_subset_right (s := G.neighborSet x))
    (Set.inter_subset_right (s := G.neighborSet x)))
  have cap := Set.ncard_le_ncard (show (G.neighborSet x ∩ W) ∪ (G.neighborSet x ∩ U) ⊆ G.neighborSet x
    from Set.union_subset Set.inter_subset_left Set.inter_subset_left)
  have n : (G.neighborSet x).ncard = 8 := eight
  have four : Fintype.card M = 4 := by
    rw [← Nat.card_eq_fintype_card,Nat.card_congr e]
    change (G.neighborSet x ∩ W).ncard = 4
    omega
  let name := (Fintype.equivFinOfCardEq four).symm
  obtain ⟨b,sum,weight⟩ := apex_inverse_label_weights G m x eight ordinary W U hW hU dis cover
  refine ⟨name,?_⟩
  apply classify_inverse_labels (fun (u : U) (w : W) => G.Adj u.val w.val)
    (fun w : W => G.Adj w.val x) name b
  · intro z i
    by_cases h : i = z <;> simpa [h] using sum z i
  · intro z
    have sizes := (split_rank_at_vertex G m x eight ordinary W U hW hU dis cover z).1
    rcases sizes with ⟨h,_,sz⟩|⟨h,_,sz⟩ <;> simpa [h] using sz
  · exact weight

end Erdos64.EightNeighborApex
