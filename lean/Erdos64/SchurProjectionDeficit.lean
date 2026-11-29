import Erdos64.SchurSmallCircle
import Erdos64.ApexBlockReduction

namespace Erdos64.EightNeighborApex
open SimpleGraph ShortCycleReductions
open scoped Classical
universe u
variable {A V : Type u}

/-- A component containing an edge in a forest uses at least four units
of cubic degree deficit, already when the component is a single edge. -/
theorem cyclic_of_cubic_deficit [Fintype A] (J : SimpleGraph A) {a b : A} (edge : J.Adj a b)
    (budget : (∑ v : A, (3 - Nat.card (J.neighborSet v))) ≤ 3) : ¬ J.IsAcyclic := by
  classical
  intro forest
  let C := J.connectedComponentMk a
  letI : Fintype C := Fintype.ofFinite _
  let i : C := ⟨a,rfl⟩
  let j : C := ⟨b,C.mem_supp_of_adj_mem_supp i.property edge⟩
  have ne : i ≠ j := fun eq => edge.ne (congrArg Subtype.val eq)
  have size : 2 ≤ Fintype.card C := by
    have h := Finset.card_le_univ ({i,j} : Finset C)
    simpa [ne] using h
  let d (v : A) := 3 - Nat.card (J.neighborSet v)
  have bound : ∑ v : C, d v.val ≤ ∑ v : A, d v := by
    let e : C ↪ A := ⟨Subtype.val,Subtype.val_injective⟩
    have h := Finset.sum_le_sum_of_subset (f := d)
      (Finset.subset_univ (Finset.univ.map e))
    simpa [e] using h
  have row (v : C) : 3 ≤ C.toSimpleGraph.degree v + d v.val := by
    let e : C.toSimpleGraph.neighborSet v ≃ J.neighborSet v.val :=
      { toFun := fun w => ⟨w.val.val,w.property⟩
        invFun := fun w => ⟨⟨w.val,C.mem_supp_of_adj_mem_supp v.property w.property⟩,w.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have degree := Nat.card_congr e
    rw [Nat.card_eq_fintype_card,C.toSimpleGraph.card_neighborSet_eq_degree] at degree
    change 3 ≤ C.toSimpleGraph.degree v + (3 - Nat.card (J.neighborSet v.val))
    rw [degree]
    omega
  have count := Finset.sum_le_sum (s := Finset.univ) (fun v _ => row v)
  rw [Finset.sum_add_distrib] at count
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul] at count
  have tree := (forest.isTree_connectedComponent C).card_edgeFinset
  have handshake := C.toSimpleGraph.sum_degrees_eq_twice_card_edges
  change (∑ v : A, d v) ≤ 3 at budget
  omega

/-- A bipartite projection of this size and deficit cannot lift all its
power cycles into an order-minimal counterexample. -/
theorem small_projection_contradiction [Fintype A] [Fintype V]
    (G : SimpleGraph V) (m : IsOrderMinimalCounterexample G) (J : SimpleGraph A)
    (color : J.IsBipartite) {a b : A} (edge : J.Adj a b)
    (budget : (∑ v : A, (3 - Nat.card (J.neighborSet v))) ≤ 3)
    (size : Nat.card A ≤ Nat.card V) (lift : HasPowerCycle J → HasPowerCycle G) : False := by
  classical
  let low := Finset.univ.filter fun v : A => Nat.card (J.neighborSet v) < 3
  have cnt : low.card ≤ ∑ v : A, (3 - Nat.card (J.neighborSet v)) := by
    have h := Finset.sum_le_sum (s := low) (f := fun _ => 1)
      (g := fun v => 3 - Nat.card (J.neighborSet v)) (fun v hv => by
        change 1 ≤ 3 - Nat.card (J.neighborSet v)
        have : Nat.card (J.neighborSet v) < 3 := (Finset.mem_filter.mp hv).2
        omega)
    calc
      _ ≤ ∑ v ∈ low, (3 - Nat.card (J.neighborSet v)) := by simpa using h
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ low)
  have hl : Nat.card {v : A // Nat.card (J.neighborSet v) < 3} ≤ 3 := by
    simpa [Nat.card_eq_fintype_card,Fintype.card_subtype,low] using cnt.trans budget
  rcases bipartite_powerCycle_or_smaller_graph J color (cyclic_of_cubic_deficit J edge budget) hl with p|h
  · exact m.2.1 (lift p)
  · obtain ⟨X,inst,H,inh,no,deg,smaller⟩ := h
    letI := inst
    exact no (m.2.2.2 X H inh deg (smaller.trans_le size))

/-- Ordinary columns pair the selected rows. A marked column has one unpaired row precisely when its boundary entry is nonzero. -/
theorem apex_coordinate_column_counts [Fintype V] (G : SimpleGraph V)
    (m : IsOrderMinimalCounterexample G) (x : V)
    (cubic : ∀ v, v ≠ x → Nat.card (G.neighborSet v) = 3)
    (W U : Set V) (hW : G.IsIndepSet W) (hU : G.IsIndepSet U)
    (dis : Disjoint W U) (cover : W ∪ U = ({x} : Set V)ᶜ) :
    let T := fun u : U => G.Adj u.val x
    let S := fun w : W => G.Adj w.val x
    let adj := fun (u : U) (w : W) => G.Adj u.val w.val
    let inv := ordinary_adjacency_bijective G m x cubic W U hW hU dis cover
    let K := boundarySchur adj T S inv
    let L := rowCode adj T S inv
    let N := fun w : W => Finset.univ.filter fun u : U => adj u w
    ∀ i : {u // T u},
      (∀ w : {w // ¬ S w}, let k := ((N w.val).filter fun u => L u i ≠ 0).card
        k = 0 ∨ k = 2) ∧
      (∀ w : {w // S w}, let k := ((N w.val).filter fun u => L u i ≠ 0).card
        (K (Pi.single w 1) i ≠ 0 → k = 1) ∧
        (K (Pi.single w 1) i = 0 → k = 0 ∨ k = 2)) := by
  classical
  intro T S adj inv K L N i
  have parity (w : W) : (∑ u ∈ N w, L u i) =
      (((N w).filter fun u => L u i ≠ 0).card : ZMod 2) := by
    have bit : ∀ z : ZMod 2, z = if z ≠ 0 then 1 else 0 := by decide
    calc
      _ = ∑ u ∈ N w, (if L u i ≠ 0 then (1 : ZMod 2) else 0) :=
        Finset.sum_congr rfl fun u _ => bit _
      _ = _ := Finset.sum_boole _ _
  have cap (w : W) : ((N w).filter fun u => L u i ≠ 0).card ≤ if S w then 2 else 3 :=
    (Finset.card_filter_le ..).trans_eq (opposite_shore_count G x W U hW cover cubic w)
  obtain ⟨ordinary,marked⟩ := rowCode_column_sums adj T S inv
  constructor
  · intro w
    have sum := congrFun (ordinary w) i
    change (∑ u ∈ N w.val, L u) i = 0 at sum
    rw [Finset.sum_apply,parity] at sum
    have bound := cap w.val
    rw [if_neg w.property] at bound
    generalize ((N w.val).filter fun u => L u i ≠ 0).card = k at *
    interval_cases k <;> first | decide | exact False.elim ((by decide : (1 : ZMod 2) ≠ 0) sum) | exact False.elim ((by decide : (3 : ZMod 2) ≠ 0) sum)
  · intro w
    have sum := congrFun (marked w) i
    change (∑ u ∈ N w.val, L u) i = K (Pi.single w 1) i at sum
    rw [Finset.sum_apply,parity] at sum
    have bound := cap w.val
    rw [if_pos w.property] at bound
    generalize ((N w.val).filter fun u => L u i ≠ 0).card = k at *
    rw [← sum]
    interval_cases k <;> decide

/-- Count lost incidences at the rows, then interchange the sums to count
each singleton column once. The selected marked row starts with degree two. -/
theorem projected_total_deficit {A W : Type*} [Fintype A] [Fintype W] [DecidableEq A]
    (adj : A → W → Prop) (p : A)
    (row : ∀ a, (Finset.univ.filter (adj a)).card = if a = p then 2 else 3)
    (width : ∀ w, (Finset.univ.filter fun a => adj a w).card ≤ 2) :
    let count := fun w => (Finset.univ.filter fun a => adj a w).card
    let degree := fun a => (Finset.univ.filter fun w => adj a w ∧ count w = 2).card
    (∑ a, (3 - degree a)) = 1 + (Finset.univ.filter fun w => count w = 1).card := by
  classical
  intro count degree
  let loss a := (Finset.univ.filter fun w => adj a w ∧ count w = 1).card
  have part a : degree a + loss a = (Finset.univ.filter (adj a)).card := by
    let N := Finset.univ.filter (adj a)
    have total := Finset.filter_card_add_filter_neg_card_eq_card (s := N) (fun w => count w = 2)
    have pos (w) (h : adj a w) : 0 < count w :=
      Finset.card_pos.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
    have neg : N.filter (fun w => ¬ count w = 2) =
        Finset.univ.filter (fun w => adj a w ∧ count w = 1) := by
      ext w
      simp only [N,Finset.mem_filter,Finset.mem_univ,true_and]
      have cap : count w ≤ 2 := width w
      specialize pos w
      grind
    rw [neg] at total
    simpa [degree,loss,N,Finset.filter_filter] using total
  have deficit a : 3 - degree a = (if a = p then 1 else 0) + loss a := by
    have h := (part a).trans (row a)
    split_ifs at h ⊢ <;> omega
  have sumLoss : ∑ a, loss a = (Finset.univ.filter fun w => count w = 1).card := by
    calc
      _ = ∑ a : A, ∑ w : W, (if adj a w ∧ count w = 1 then 1 else 0) := by simp [loss]
      _ = ∑ w : W, ∑ a : A, (if adj a w ∧ count w = 1 then 1 else 0) := Finset.sum_comm
      _ = ∑ w : W, (if count w = 1 then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro w _
        by_cases h : count w = 1
        · simp [h]
          exact h
        · simp [h]
      _ = _ := Finset.sum_boole _ _
  simp_rw [deficit]
  rw [Finset.sum_add_distrib,sumLoss]
  simp

noncomputable def pairedDeficit {P Q : Type*} [Fintype P] [Fintype Q]
    (adj : P → Q → Prop) (selected : P → Prop) [DecidablePred selected] : Nat :=
  let count (w : Q) := (Finset.univ.filter fun a : {u // selected u} => adj a.val w).card
  ∑ a : {u // selected u}, (3 - (Finset.univ.filter fun w : Q => adj a.val w ∧ count w = 2).card)

set_option maxHeartbeats 1200000 in
/-- The total projected incidence deficit is one plus the actual row weight of K. -/
theorem apex_coordinate_total_deficit [Fintype V] (G : SimpleGraph V)
    (m : IsOrderMinimalCounterexample G) (x : V)
    (cubic : ∀ v, v ≠ x → Nat.card (G.neighborSet v) = 3)
    (W U : Set V) (hW : G.IsIndepSet W) (hU : G.IsIndepSet U)
    (dis : Disjoint W U) (cover : W ∪ U = ({x} : Set V)ᶜ) :
    let T := fun u : U => G.Adj u.val x
    let S := fun w : W => G.Adj w.val x
    let adj := fun (u : U) (w : W) => G.Adj u.val w.val
    let inv := ordinary_adjacency_bijective G m x cubic W U hW hU dis cover
    let K := boundarySchur adj T S inv
    let L := rowCode adj T S inv
    ∀ i : {u // T u},
      pairedDeficit adj (fun u : U => L u i ≠ 0) =
        1 + (Finset.univ.filter fun w : {w // S w} => K (Pi.single w 1) i ≠ 0).card := by
  classical
  intro T S adj inv K L i
  let A := {u : U // L u i ≠ 0}
  let count (w : W) := (Finset.univ.filter fun a : A => adj a.val w).card
  let degree (a : A) := (Finset.univ.filter fun w : W => adj a.val w ∧ count w = 2).card
  have unit (t : {u // T u}) : L t.val = Pi.single t 1 := marked_rowCode adj T S inv t
  let p : A := ⟨i.val, by rw [unit i]; simp⟩
  have row (a : A) : (Finset.univ.filter (adj a.val)).card = if a = p then 2 else 3 := by
    have iff : T a.val ↔ a = p := by
      constructor
      · intro mark
        let t : {u // T u} := ⟨a.val,mark⟩
        have nz := a.property
        change L t.val i ≠ 0 at nz
        rw [unit t] at nz
        have same : i = t := by by_contra ne; simp [Pi.single_apply,ne] at nz
        apply Subtype.ext
        exact congrArg (fun t : {u // T u} => t.val) same.symm
      · rintro rfl; exact i.property
    have raw := opposite_shore_count G x U W hU (by rwa [Set.union_comm]) cubic a.val
    simpa only [adj,T,G.adj_comm a.val.val _,← iff] using raw
  have equal (w : W) : count w =
      ((Finset.univ.filter fun u : U => adj u w).filter fun u => L u i ≠ 0).card := by
    apply Finset.card_bij (fun a _ => a.val)
    · intro a ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp ha).2⟩,a.property⟩
    · exact fun _ _ _ _ eq => Subtype.ext eq
    · intro u hu
      obtain ⟨h,hz⟩ := Finset.mem_filter.mp hu
      exact ⟨⟨u,hz⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp h).2⟩,rfl⟩
  obtain ⟨ord,mk⟩ := apex_coordinate_column_counts G m x cubic W U hW hU dis cover i
  have o (w : W) (hw : ¬ S w) : count w = 0 ∨ count w = 2 := by rw [equal]; exact ord ⟨w,hw⟩
  have z (w : {w // S w}) : (K (Pi.single w 1) i ≠ 0 → count w.val = 1) ∧
      (K (Pi.single w 1) i = 0 → count w.val = 0 ∨ count w.val = 2) := by rw [equal]; exact mk w
  have bounded (w : W) : count w ≤ 2 := by
    by_cases mark : S w
    · let t : {w // S w} := ⟨w,mark⟩
      by_cases nz : K (Pi.single t 1) i = 0
      · have := (z t).2 nz; change count w = 0 ∨ count w = 2 at this; omega
      · exact ((z t).1 nz).le.trans (by decide)
    · have := o w mark; omega
  have total := projected_total_deficit (fun (a : A) (w : W) => adj a.val w) p row bounded
  change (∑ a : A, (3 - degree a)) = 1 + (Finset.univ.filter fun w => count w = 1).card at total
  change (∑ a : A, (3 - degree a)) = _
  apply total.trans
  apply congrArg (1 + ·)
  symm
  apply Finset.card_bij (fun w _ => w.val)
  · intro w hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(z w).1 (Finset.mem_filter.mp hw).2⟩
  · exact fun _ _ _ _ eq => Subtype.ext eq
  · intro w hw
    have one := (Finset.mem_filter.mp hw).2
    have sw : S w := by by_contra ns; rcases o w ns with h|h <;> omega
    let t : {w // S w} := ⟨w,sw⟩
    refine ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩
    intro zero
    have bad := (z t).2 zero
    change count w = 0 ∨ count w = 2 at bad
    omega

private def two_circle_incidences (n : Nat) [NeZero n] : Prop :=
  ∀ k : Fin n, (Finset.univ.filter fun j : Fin n =>
    ((Pi.single j 1 + Pi.single (j+1) 1 : Fin n → ZMod 2) k) ≠ 0).card = 2

private theorem checked_circle_incidences :
    two_circle_incidences 4 ∧ two_circle_incidences 5 ∧ two_circle_incidences 6 := by
  unfold two_circle_incidences
  decide +kernel

/-- For a single numbered circle, the selected coordinate has exactly two
singleton columns. Including its marked row yields total deficit three. -/
theorem apex_small_circle_deficit_three [Fintype V] (G : SimpleGraph V)
    (m : IsOrderMinimalCounterexample G) (x : V)
    (cubic : ∀ v, v ≠ x → Nat.card (G.neighborSet v) = 3)
    (W U : Set V) (hW : G.IsIndepSet W) (hU : G.IsIndepSet U)
    (dis : Disjoint W U) (cover : W ∪ U = ({x} : Set V)ᶜ) :
    let T := fun u : U => G.Adj u.val x
    let S := fun w : W => G.Adj w.val x
    let adj := fun (u : U) (w : W) => G.Adj u.val w.val
    let inv := ordinary_adjacency_bijective G m x cubic W U hW hU dis cover
    let K := boundarySchur adj T S inv
    ∀ (n : Nat) [NeZero n], n = 4 ∨ n = 5 ∨ n = 6 →
      ∀ (idx : Fin n ≃ {u // T u}) (col : Fin n ≃ {w // S w}),
      (∀ a, K (Pi.single (col a) 1) = edgeCode (some (idx a)) (some (idx (a+1)))) →
      ∀ i : {u // T u}, pairedDeficit adj (fun u : U => rowCode adj T S inv u i ≠ 0) = 3 := by
  classical
  intro T S adj inv K n _ size idx col cycle i
  rw [apex_coordinate_total_deficit G m x cubic W U hW hU dis cover i]
  suffices h : (Finset.univ.filter fun w : {w // S w} => K (Pi.single w 1) i ≠ 0).card = 2 by rw [h]
  have checked : two_circle_incidences n := by
    rcases size with rfl|rfl|rfl
    · exact checked_circle_incidences.1
    · exact checked_circle_incidences.2.1
    · exact checked_circle_incidences.2.2
  apply Eq.trans _ (checked (idx.symm i))
  have eval (j : Fin n) : K (Pi.single (col j) 1) i =
      ((Pi.single j 1 + Pi.single (j+1) 1 : Fin n → ZMod 2) (idx.symm i)) := by
    rw [cycle]
    obtain ⟨k,rfl⟩ := idx.surjective i
    simp [edgeCode,vertexCode,Pi.single_apply,idx.injective.eq_iff]
  apply Finset.card_bij (fun w _ => col.symm w)
  · intro w hw
    obtain ⟨j,rfl⟩ := col.surjective w
    simpa [eval] using hw
  · exact fun _ _ _ _ eq => col.symm.injective eq
  · intro j hj
    exact ⟨col j,by simpa [eval] using hj,col.symm_apply_apply j⟩

end Erdos64.EightNeighborApex
