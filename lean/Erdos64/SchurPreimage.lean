import Erdos64.SchurBoundaryWeight

namespace Erdos64.EightNeighborApex
open ShortCycleReductions
open scoped Classical
universe u
variable {V : Type u} [Fintype V]

/-- Even for a marked target row, a full word realizing its unit vector
cannot select exactly two marked columns. Split at an ordinary neighbor,
which exists because two marked neighbors would give a four-cycle. -/
theorem unit_word_not_two_marks (G : SimpleGraph V) (m : IsOrderMinimalCounterexample G)
    (x : V) (cubic : ∀ v, v ≠ x → Nat.card (G.neighborSet v) = 3)
    (W U : Set V) (hW : G.IsIndepSet W) (hU : G.IsIndepSet U)
    (dis : Disjoint W U) (cover : W ∪ U = ({x} : Set V)ᶜ) (r : U) (b : ↥W → ZMod 2)
    (unit : adjacencyMap (fun (u : U) (w : W) => G.Adj u.val w.val) b = Pi.single r 1) :
    (Finset.univ.filter fun w : W => G.Adj w.val x ∧ b w ≠ 0).card ≠ 2 := by
  classical
  let adj (u : U) (w : W) := G.Adj u.val w.val
  have rs (u : U) : (Finset.univ.filter (adj u)).card = if G.Adj u.val x then 2 else 3 := by
    simpa only [adj,G.adj_comm u.val _] using opposite_shore_count G x U W hU (by rwa [Set.union_comm]) cubic u
  have no4 : ¬ HasCycleLength G 4 := fun hc => m.2.1 ⟨2,by decide,hc⟩
  have rx : r.val ≠ x := by have hr : r.val ∈ W ∪ U := Or.inr r.property; rwa [cover] at hr
  obtain ⟨z,rz,zx⟩ : ∃ z : W, adj r z ∧ ¬ G.Adj z.val x := by
    by_contra! all
    have cap : (Finset.univ.filter (adj r)).card ≤ 1 := Finset.card_le_one.mpr (by
      intro a ha b hb
      have ea := (Finset.mem_filter.mp ha).2
      have eb := (Finset.mem_filter.mp hb).2
      exact Subtype.ext (HighEvenGirth.common_neighbor_unique_of_no_four no4 rx ea (all a ea).symm eb (all b eb).symm))
    rw [rs] at cap
    split_ifs at cap <;> omega
  let I := {i : W // i ≠ z}
  let N := Finset.univ.filter fun u : U => adj u z
  let S := Finset.univ.filter fun i : I => G.Adj i.val.val x
  have cz := opposite_shore_count G x W U hW cover cubic z
  rw [if_neg zx] at cz
  obtain ⟨v,ne,zero,bits⟩ := flip_inverse_incidence adj z r rz b (by
    rw [show adjacencyMap adj b = _ from unit]
    funext j
    by_cases eq : r = j <;> simp [Pi.single_apply,eq]) (cz.ge.trans' (by decide))
  let e := shoreEquiv x W U z dis cover
  have row (u : U) : (Finset.univ.filter (fun i : I => adj u i.val)).card +
      (if u ∈ N then 1 else 0) ≤ 3 := by
    have outside : u.val ≠ x := by have h : u.val ∈ W ∪ U := Or.inr u.property; rwa [cover] at h
    have ind (a b : U) : ¬ G.Adj a.val b.val := fun h => hU a.property b.property h.ne h
    have eq : (Finset.univ.filter (fun i : I => adj u i.val)).card + (if u ∈ N then 1 else 0) +
        (if G.Adj u.val x then 1 else 0) = 3 := by
      simpa [adj,N,I,e,shoreEquiv,Equiv.optionSubtypeNe,ind,add_comm,add_left_comm,add_assoc]
        using (degree_in_coordinates G e u.val).symm.trans (cubic _ outside)
    omega
  have bal := (equal_shores_of_vertex_deletion G m hW hU ⟨_,z.property⟩ ⟨_,r.property⟩ dis cover).1
  change Nat.card W = Nat.card U at bal
  have total := Fintype.card_congr e
  have omitZ := Fintype.card_congr (Equiv.optionSubtypeNe z)
  simp only [Nat.card_eq_fintype_card,Fintype.card_sum,Fintype.card_option] at bal total omitZ
  have low := split_route_weights (fun u (i : I) => adj u i.val) N S m e e.injective
    (fun _ _ h => h.symm) (fun u h => (show adj u z from (Finset.mem_filter.mp h).2).symm)
    (fun i h => (Finset.mem_filter.mp h).2)
    (fun u => by by_cases h : u ∈ N <;> simpa [h] using row u)
    (fun i => by simpa [S,adj] using (opposite_shore_count G x W U hW cover cubic i.val).ge)
    (by simp only [Nat.card_eq_fintype_card,Fintype.card_option,I]; omega) v ne zero
  have card : (S.filter fun i => v (.inl i) ≠ 0).card =
      (Finset.univ.filter fun w : W => G.Adj w.val x ∧ b w ≠ 0).card := by
    apply Finset.card_bij (fun i _ => i.val)
    · intro i hi
      simpa [S,bits] using hi
    · exact fun _ _ _ _ h => Subtype.ext h
    · intro w hw
      have h := (Finset.mem_filter.mp hw).2
      have diff : w ≠ z := fun eq => zx (eq ▸ h.1)
      exact ⟨⟨w,diff⟩,by simp [S,bits,h.1,h.2],rfl⟩
  exact card ▸ low.2.1

/-- No boundary word of weight two maps to the row label P eᵣ. -/
theorem apex_schur_no_two_preimage (G : SimpleGraph V) (m : IsOrderMinimalCounterexample G)
    (x : V) (cubic : ∀ v, v ≠ x → Nat.card (G.neighborSet v) = 3)
    (W U : Set V) (hW : G.IsIndepSet W) (hU : G.IsIndepSet U)
    (dis : Disjoint W U) (cover : W ∪ U = ({x} : Set V)ᶜ) :
    let T := fun u : U => G.Adj u.val x
    let S := fun w : W => G.Adj w.val x
    let adj := fun (u : U) (w : W) => G.Adj u.val w.val
    let inv := ordinary_adjacency_bijective G m x cubic W U hW hU dis cover
    let F := LinearEquiv.ofBijective _ inv
    let B := adjacencyMap fun (u : {u // T u}) (w : {w // ¬ S w}) => adj u.val w.val
    ∀ (r : U) (d : {w // S w} → ZMod 2), (Finset.univ.filter fun s => d s ≠ 0).card = 2 →
      let h : ↥U → ZMod 2 := Pi.single r 1
      boundarySchur adj T S inv d ≠ (fun t : {u // T u} => h t.val) + B (F.symm (fun u : {u // ¬ T u} => h u.val)) := by
  classical
  intro T S adj inv F B r d two h eq
  obtain ⟨b,⟨vals,_,test⟩,_⟩ := schur_extension adj T S inv d h
  have full := test.mpr eq
  apply unit_word_not_two_marks G m x cubic W U hW hU dis cover r b full
  apply Eq.trans _ two
  symm
  apply Finset.card_bij (fun s _ => s.val)
  · intro s hs
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,s.property,(vals s).symm ▸ (Finset.mem_filter.mp hs).2⟩
  · exact fun _ _ _ _ e => Subtype.ext e
  · intro w hw
    obtain ⟨sw,bw⟩ := (Finset.mem_filter.mp hw).2
    exact ⟨⟨w,sw⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(vals ⟨w,sw⟩) ▸ bw⟩,rfl⟩

end Erdos64.EightNeighborApex
