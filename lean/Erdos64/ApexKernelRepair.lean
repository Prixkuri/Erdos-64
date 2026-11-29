import Erdos64.ApexKernelProjection

namespace Erdos64.EightNeighborApex
open SimpleGraph ShortCycleReductions
open scoped Classical
universe u
variable {A B V : Type u} [Fintype A] [Fintype B] [Fintype V]

/-- Add a single route through a fresh midpoint. If its two ends repair
marked vertices of opposite colors, bipartite reduction rules out the
original configuration in an order-minimal counterexample. -/
theorem impossible_repaired_projection [DecidableEq A] (G : SimpleGraph V)
    (m : IsOrderMinimalCounterexample G) (old : A → V) (mid : Option B → V)
    (ho : Function.Injective old) (hm : Function.Injective mid)
    (dis : ∀ a i, old a ≠ mid i) (ends : B → A × A)
    (hne : ∀ i, (ends i).1 ≠ (ends i).2)
    (inc : ∀ i, G.Adj (old (ends i).1) (mid (some i)) ∧ G.Adj (old (ends i).2) (mid (some i)))
    (s t D : Finset A) (col : (midpointProjection ends).IsBipartiteWith s t)
    (four : D.card = 4) (deg : ∀ a, Nat.card ((midpointProjection ends).neighborSet a) =
      if a ∈ D then 2 else 3) (a b : A) (ha : a ∈ s ∩ D) (hb : b ∈ t ∩ D)
    (ax : G.Adj (old a) (mid none)) (bx : G.Adj (old b) (mid none)) : False := by
  classical
  have ab : a ≠ b := fun h => Set.disjoint_left.mp col.1 (Finset.mem_inter.mp ha).1
    (h ▸ (Finset.mem_inter.mp hb).1)
  let E : Option B → A × A := fun i => i.elim (a,b) ends
  let J := midpointProjection E
  have noFour : ¬ HasCycleLength G 4 := fun hc => m.2.1 ⟨2,by decide,hc⟩
  obtain ⟨_,degreeOld,_⟩ := midpointProjection_realizes ends old (mid ∘ some) ho
    (hm.comp (Option.some_injective B)) (fun v i => dis v (some i)) hne inc noFour
  obtain ⟨_,degreeNew,f,hf⟩ := midpointProjection_realizes E old mid ho hm dis
    (by rintro (_|i); exact ab; exact hne i)
    (by rintro (_|i); exact ⟨ax,bx⟩; exact inc i) noFour
  have bip : J.IsBipartiteWith s t := by
    refine ⟨col.1,?_⟩
    intro v w edge
    obtain ⟨i,hi⟩ := edge.1
    cases i with
    | some i => exact col.2 (show (midpointProjection ends).Adj v w from ⟨⟨i,hi⟩,edge.2⟩)
    | none =>
      change Sym2.mk (a,b) = Sym2.mk (v,w) at hi
      rcases Sym2.mk_eq_mk_iff.mp hi with h|h
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
        exact Or.inl ⟨(Finset.mem_inter.mp ha).1,(Finset.mem_inter.mp hb).1⟩
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
        exact Or.inr ⟨(Finset.mem_inter.mp hb).1,(Finset.mem_inter.mp ha).1⟩
  have value (v : A) : Nat.card (J.neighborSet v) =
      (if v = a ∨ v = b then 1 else 0) + (if v ∈ D then 2 else 3) := by
    rw [← deg,degreeOld,degreeNew]
    simp only [Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_filter]
    rw [Fintype.sum_option]
    simp [E,Sym2.mem_iff]
  letI : Nonempty A := ⟨a⟩
  have cyclic := HighEvenGirth.not_acyclic_of_min_two (G := J) (fun v => by
    have h := value v
    rw [Nat.card_eq_fintype_card,J.card_neighborSet_eq_degree] at h
    split_ifs at h <;> omega)
  have low : Nat.card {v : A // Nat.card (J.neighborSet v) < 3} ≤ 3 := by
    have subset : Finset.univ.filter (fun v => Nat.card (J.neighborSet v) < 3) ⊆ D \ {a,b} := by
      intro v hv
      have h := (Finset.mem_filter.mp hv).2
      rw [value] at h
      simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton]
      split_ifs at h <;> simp_all
    have contain : ({a,b} : Finset A) ⊆ D := by
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl|hv
      · exact (Finset.mem_inter.mp ha).2
      · exact Finset.mem_singleton.mp hv ▸ (Finset.mem_inter.mp hb).2
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    exact (Finset.card_le_card subset).trans (by rw [Finset.card_sdiff_of_subset contain,four]; simp [ab])
  rcases bipartite_powerCycle_or_smaller_graph J bip.isBipartite cyclic low with pow|smaller
  · exact noPowerCycle_of_subdivision_embedding f hf m.2.1 pow
  · obtain ⟨X,inst,K,hX,hK,minK,size⟩ := smaller
    letI := inst
    exact hK (m.2.2.2 X K hX minK (size.trans_le (Nat.card_le_card_of_injective old ho)))

/-- The eight-degree deletion cannot have a nonempty left-kernel support.
Choose opposite marked carriers in the balanced projection and use the
apex as the extra midpoint. -/
theorem no_nonempty_left_kernel (G : SimpleGraph V) (m : IsOrderMinimalCounterexample G)
    (x : V) (eight : Nat.card (G.neighborSet x) = 8)
    (ordinary : ∀ v, v ≠ x → Nat.card (G.neighborSet v) = 3)
    (W U : Set V) (hW : G.IsIndepSet W) (hU : G.IsIndepSet U) (dis : Disjoint W U)
    (cover : W ∪ U = ({x} : Set V)ᶜ) (L : Finset ↥U) (ne : L.Nonempty)
    (kernel : ∀ w : W, Even ((L.filter fun u => G.Adj u.val w.val).card)) : False := by
  classical
  let D := Finset.univ.filter fun a : ↥L => G.Adj a.val.val x
  obtain ⟨ends,s,t,pairs,col,_,left,right,deg⟩ :=
    balanced_kernel_projection G m x eight ordinary W U hW hU dis cover L ne kernel
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < (s ∩ D).card by rw [show (s ∩ D).card = 2 from left]; decide)
  obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0 < (t ∩ D).card by rw [show (t ∩ D).card = 2 from right]; decide)
  let old (v : ↥L) := v.val.val
  let mid (i : Option ↥W) := i.elim x Subtype.val
  have outside {v : V} (h : v ∈ W ∪ U) : v ≠ x := by rwa [cover] at h
  apply impossible_repaired_projection G m old mid (Subtype.val_injective.comp Subtype.val_injective)
    _ _ ends (fun w => (pairs w).1) _ s t D col
    (four_marks_on_kernel G m x eight ordinary W U hW hU dis cover L ne kernel) deg a b ha hb
    (Finset.mem_filter.mp (Finset.mem_inter.mp ha).2).2
    (Finset.mem_filter.mp (Finset.mem_inter.mp hb).2).2
  · rintro (_|v) (_|w) h
    · rfl
    · exact (outside (Or.inl w.property) h.symm).elim
    · exact (outside (Or.inl v.property) h).elim
    · exact congrArg some (Subtype.ext h)
  · rintro v (_|w)
    · exact outside (Or.inr v.val.property)
    · exact fun h => Set.disjoint_right.mp dis v.val.property (show old v ∈ W by rw [h]; exact w.property)
  · intro w
    have hits (v : ↥L) (h : v.val ∈ ({(ends w).1.val,(ends w).2.val} : Finset ↥U)) :
        G.Adj (old v) (mid (some w)) := by
      rw [← (pairs w).2] at h
      exact (Finset.mem_filter.mp h).2
    exact ⟨hits _ (by simp),hits _ (by simp)⟩

/-- After the repair obstruction the actual adjacency map is invertible.
Swapping the shores gives the reverse cardinal inequality. -/
theorem bijective_apex_adjacency (G : SimpleGraph V) (m : IsOrderMinimalCounterexample G)
    (x : V) (eight : Nat.card (G.neighborSet x) = 8)
    (ordinary : ∀ v, v ≠ x → Nat.card (G.neighborSet v) = 3)
    (W U : Set V) (hW : G.IsIndepSet W) (hU : G.IsIndepSet U) (dis : Disjoint W U)
    (cover : W ∪ U = ({x} : Set V)ᶜ) :
    Function.Bijective (adjacencyMap fun (u : U) (w : W) => G.Adj u.val w.val) := by
  classical
  have inj (P Q : Set V) (hP : G.IsIndepSet P) (hQ : G.IsIndepSet Q) (dp : Disjoint P Q)
      (cov : P ∪ Q = ({x} : Set V)ᶜ) :
      Function.Injective (adjacencyMap fun (p : P) (q : Q) => G.Adj p.val q.val) := by
    apply (injective_iff_map_eq_zero _).2
    intro b hb
    let L := Finset.univ.filter fun q : Q => b q ≠ 0
    have ker (p : P) : Even ((L.filter fun q => G.Adj q.val p.val).card) := by
      have r := congrFun hb p
      change (adjacencyMap _ b) p = 0 at r
      have h : ∑ q ∈ Finset.univ.filter (fun q : Q => G.Adj p.val q.val), b q = 0 := by
        simpa [adjacencyMap,LinearMap.sum_apply] using r
      rw [binary_sum] at h
      apply ZMod.natCast_eq_zero_iff_even.mp
      simpa [L,Finset.filter_filter,and_comm,G.adj_comm] using h
    funext q
    by_contra h
    exact no_nonempty_left_kernel G m x eight ordinary P Q hP hQ dp cov L
      ⟨q,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩ ker
  have forward := inj U W hU hW dis.symm (by rwa [Set.union_comm])
  have reverse := inj W U hW hU dis cover
  exact (Fintype.bijective_iff_injective_and_card _).2
    ⟨forward,le_antisymm (Fintype.card_le_of_injective _ forward) (Fintype.card_le_of_injective _ reverse)⟩

end Erdos64.EightNeighborApex
