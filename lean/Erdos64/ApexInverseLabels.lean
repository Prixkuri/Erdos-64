import Erdos64.ApexKernelRepair

namespace Erdos64.EightNeighborApex
open ShortCycleReductions
open scoped Classical
universe u
variable {U W V : Type u} [Fintype U] [Fintype W]

/-- Each unit row has a unique preimage. Summing the preimages over the
neighbors of a column recovers that column's unit vector, also after
restricting the coordinates to the marked columns. -/
theorem inverse_label_equations (adj : U → W → Prop)
    (bij : Function.Bijective (adjacencyMap adj)) :
    ∃ b : U → W → ZMod 2,
      (∀ u, adjacencyMap adj (b u) = Pi.single u 1) ∧
      (∀ z i : W, (∑ u ∈ Finset.univ.filter (fun u => adj u z), b u i) =
        if i = z then 1 else 0) := by
  classical
  let e := LinearEquiv.ofBijective (adjacencyMap adj) bij
  let b (u : U) := e.symm (Pi.single u 1)
  refine ⟨b,fun u => e.apply_symm_apply _,?_⟩
  intro z i
  let F := Finset.univ.filter fun u => adj u z
  have col : e (Pi.single z 1) = ∑ u ∈ F, Pi.single u 1 := by
    funext j
    change (adjacencyMap adj (Pi.single z 1)) j = _
    simp [adjacencyMap,F,LinearMap.sum_apply,Finset.sum_apply,Finset.sum_pi_single']
  have eq := congrArg e.symm col
  rw [e.symm_apply_apply,map_sum] at eq
  have coord := congrFun eq.symm i
  simpa [b,F,Finset.sum_apply,Pi.single_apply,eq_comm] using coord

/-- Flip the incidence at row u of a split column z. Ordinary coordinates
retain the inverse word, and every row of the split matrix now sums to zero. -/
theorem flip_inverse_incidence [DecidableEq W] (adj : U → W → Prop) (z : W) (u : U) (edge : adj u z)
    (b : W → ZMod 2) (unit : adjacencyMap adj b = Pi.single u 1)
    (two : 2 ≤ (Finset.univ.filter fun r => adj r z).card) :
    let I := {i : W // i ≠ z}
    let N := Finset.univ.filter fun r => adj r z
    ∃ v : (I ⊕ ↥N) → ZMod 2, v ≠ 0 ∧
      splitSelection (fun r (i : I) => adj r i.val) N v = 0 ∧
      ∀ i : I, v (.inl i) = b i.val := by
  classical
  let I := {i : W // i ≠ z}
  let N := Finset.univ.filter fun r => adj r z
  let v : (I ⊕ ↥N) → ZMod 2 := Sum.elim (fun i => b i.val)
    (fun r => b z - (if r.val = u then 1 else 0))
  refine ⟨v,?_,?_,fun _ => rfl⟩
  · intro zero
    have mem : u ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _,edge⟩
    have others : (N.erase u).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem mem]; change 2 ≤ N.card at two; omega)
    obtain ⟨r,hr⟩ := others
    have h := congrFun zero (.inr ⟨u,mem⟩)
    have k := congrFun zero (.inr ⟨r,Finset.mem_of_mem_erase hr⟩)
    simp [v,(Finset.mem_erase.mp hr).1] at k
    simp [v,k] at h
  · funext r
    let A := ∑ i ∈ Finset.univ.filter (fun i : I => adj r i.val), b i.val
    have sum := Equiv.sum_comp (Equiv.optionSubtypeNe z) (fun w => if adj r w then b w else 0)
    rw [Fintype.sum_option] at sum
    have total := congrFun unit r
    change (adjacencyMap adj b) r = _ at total
    have total' : (∑ w ∈ Finset.univ.filter (adj r), b w) = (Pi.single u (1 : ZMod 2) : U → ZMod 2) r := by
      simpa [adjacencyMap,LinearMap.sum_apply] using total
    rw [Finset.sum_filter] at total'
    have row : (if adj r z then b z else 0) + A = if r = u then 1 else 0 := by
      simpa [A,Finset.sum_filter,Equiv.optionSubtypeNe,Pi.single_apply,eq_comm] using sum.trans total'
    by_cases mem : adj r z
    · simp only [if_pos mem] at row
      have hr : r ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _,mem⟩
      change (splitSelection _ N v) r = 0
      simpa [splitSelection,evenSelection,LinearMap.sum_apply,hr,v,A,
        sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using
        (sub_eq_zero.mpr row : (b z + A) - (if r = u then 1 else 0) = 0)
    · have hr : r ∉ N := fun h => mem (Finset.mem_filter.mp h).2
      have diff : r ≠ u := fun h => mem (h ▸ edge)
      simp only [if_neg mem,zero_add,if_neg diff] at row
      change (splitSelection _ N v) r = 0
      simpa [splitSelection,evenSelection,LinearMap.sum_apply,hr,v,A] using row

/-- A nonzero split solution cannot select zero or two ordinary marks.
When the split column is marked, selecting one ordinary mark is equally
impossible: pair it with the free column through the apex. -/
theorem split_route_weights {I : Type u} [Fintype I] (adj : U → I → Prop)
    (N : Finset U) (S : Finset I) {G : SimpleGraph V} (m : IsOrderMinimalCounterexample G)
    (f : Option I ⊕ Option U → V) (inj : Function.Injective f)
    (edges : ∀ u i, adj u i → G.Adj (f (.inl (some i))) (f (.inr (some u))))
    (exc : ∀ u ∈ N, G.Adj (f (.inl none)) (f (.inr (some u))))
    (spokes : ∀ i ∈ S, G.Adj (f (.inl (some i))) (f (.inr none)))
    (row : ∀ u, (Finset.univ.filter (adj u)).card + (if u ∈ N then 1 else 0) ≤ 3)
    (col : ∀ i, (if i ∈ S then 2 else 3) ≤ (Finset.univ.filter fun u => adj u i).card)
    (small : 2 * Nat.card (Option I) - 1 < Nat.card V)
    (v : (I ⊕ ↥N) → ZMod 2) (ne : v ≠ 0) (zero : splitSelection adj N v = 0) :
    let k := (S.filter fun i => v (.inl i) ≠ 0).card
    k ≠ 0 ∧ k ≠ 2 ∧ (G.Adj (f (.inl none)) (f (.inr none)) → k ≠ 1) := by
  classical
  let D := S.filter fun i => v (.inl i) ≠ 0
  let T := D.image some
  have card : T.card = D.card := Finset.card_image_of_injective _ (Option.some_injective I)
  have ev : evenSelection adj N ∅ v = 0 := by
    funext r
    cases r with
    | none => simp [evenSelection]
    | some u => exact congrFun zero u
  have nbr (i : I) : ∃ u, adj u i := by
    have h := col i
    obtain ⟨u,hu⟩ := Finset.card_pos.mp (show 0 < (Finset.univ.filter fun u => adj u i).card by
      split at h <;> omega)
    exact ⟨u,(Finset.mem_filter.mp hu).2⟩
  have block (F : Finset (Option I)) (reg : ∀ i, some i ∈ F ↔ i ∈ D)
      (extra : none ∈ F → G.Adj (f (.inl none)) (f (.inr none))) :
      F.card ≠ 0 ∧ F.card ≠ 2 := by
    apply exclude_zero_two_marks m f inj (selectedEnds adj N v) F none
    · rintro u (_|i) h
      · exact exc u ((none_mem adj N _ _).mp h).choose
      · exact edges u i ((some_mem adj N _ _ _).mp h).1
    · rintro (_|i) h
      · exact extra h
      · exact spokes i (Finset.mem_filter.mp ((reg i).1 h)).1
    · intro u
      rw [selectedEnds_card]
      exact row_zero_or_two adj N ∅ ⟨v,ev⟩ u (row u)
    · exact selectedEnds_active adj N v ne nbr
    · rintro (_|i) hi
      · exact (hi rfl).elim
      · rw [selectedEnds_uses]
        have h := col i
        simp only [reg]
        by_cases hm : i ∈ S <;> by_cases hv : v (.inl i) = 0 <;> simp_all [D]
    · exact small
  have base := block T (by simp [T]) (by simp [T])
  rw [card] at base
  refine ⟨base.1,base.2,fun spoke => ?_⟩
  have aug := (block (insert none T) (by simp [T]) (fun _ => spoke)).2
  rw [Finset.card_insert_of_notMem (by simp [T]),card] at aug
  change D.card ≠ 1
  omega

set_option maxHeartbeats 900000 in
/-- For every incidence of the actual deletion the inverse label has
weight three off a marked column. Off an unmarked column its weight
is neither zero nor two. -/
theorem apex_inverse_label_weights [Fintype V] (G : SimpleGraph V)
    (m : IsOrderMinimalCounterexample G) (x : V) (eight : Nat.card (G.neighborSet x) = 8)
    (ordinary : ∀ v, v ≠ x → Nat.card (G.neighborSet v) = 3)
    (W U : Set V) (hW : G.IsIndepSet W) (hU : G.IsIndepSet U) (dis : Disjoint W U)
    (cover : W ∪ U = ({x} : Set V)ᶜ) :
    ∃ b : ↥U → ↥W → ZMod 2,
      (∀ z i : W, (∑ u ∈ Finset.univ.filter (fun u : U => G.Adj u.val z.val), b u i) =
        if i = z then 1 else 0) ∧
      ∀ (z : W) (u : U), G.Adj u.val z.val →
        let I := {w : W // w ≠ z}
        let S := Finset.univ.filter fun i : I => G.Adj i.val.val x
        let k := (S.filter fun i => b u i.val ≠ 0).card
        k ≠ 0 ∧ k ≠ 2 ∧ (G.Adj z.val x → k = 3) := by
  classical
  let adj (u : U) (w : W) := G.Adj u.val w.val
  obtain ⟨b,unit,sum⟩ := inverse_label_equations adj
    (bijective_apex_adjacency G m x eight ordinary W U hW hU dis cover)
  refine ⟨b,fun z i => ?_,?_⟩
  · by_cases h : i = z <;> simpa [adj,h] using sum z i
  intro z u edge
  let I := {w : W // w ≠ z}
  let N := Finset.univ.filter fun r : U => adj r z
  let S := Finset.univ.filter fun i : I => G.Adj i.val.val x
  have sizes := (split_rank_at_vertex G m x eight ordinary W U hW hU dis cover z).1
  change (G.Adj z.val x ∧ S.card = 3 ∧ N.card = 2) ∨
    (¬ G.Adj z.val x ∧ S.card = 4 ∧ N.card = 3) at sizes
  have two : 2 ≤ N.card := by rcases sizes with h|h <;> omega
  obtain ⟨v,ne,zero,bits⟩ := flip_inverse_incidence adj z u edge _ (unit u) two
  let e := shoreEquiv x W U z dis cover
  have outside {a : V} (h : a ∈ W ∪ U) : a ≠ x := by rwa [cover] at h
  have row (r : U) := (degree_in_coordinates G e r.val).symm.trans
    (ordinary _ (outside (Or.inr r.property)))
  have ind (a b : U) : ¬ G.Adj a.val b.val := fun h => hU a.property b.property h.ne h
  have bound (r : U) : (Finset.univ.filter (fun i : I => adj r i.val)).card +
      (if r ∈ N then 1 else 0) ≤ 3 := by
    have h : (Finset.univ.filter (fun i : I => adj r i.val)).card +
        (if r ∈ N then 1 else 0) + (if G.Adj r.val x then 1 else 0) = 3 := by
      simpa [adj,N,I,e,shoreEquiv,Equiv.optionSubtypeNe,ind,add_comm,add_left_comm,add_assoc]
        using row r
    omega
  have col (i : I) : (if i ∈ S then 2 else 3) ≤ (Finset.univ.filter fun r : U => adj r i.val).card := by
    have modes := (split_rank_at_vertex G m x eight ordinary W U hW hU dis cover i.val).1
    rcases modes with ⟨mark,_,n⟩|⟨mark,_,n⟩ <;> simp [S,adj,mark,n]
  have bal := (equal_shores_of_vertex_deletion G m hW hU ⟨_,z.property⟩ ⟨_,u.property⟩ dis cover).1
  change Nat.card W = Nat.card U at bal
  have size := Fintype.card_congr e
  have omitZ := Fintype.card_congr (Equiv.optionSubtypeNe z)
  simp only [Nat.card_eq_fintype_card,Fintype.card_sum,Fintype.card_option] at bal size omitZ
  have low := split_route_weights (fun r (i : I) => adj r i.val) N S m e e.injective
    (fun _ _ h => h.symm) (fun r h => (show adj r z from (Finset.mem_filter.mp h).2).symm)
    (fun i h => (Finset.mem_filter.mp h).2)
    (fun r => by by_cases h : r ∈ N <;> simpa [h] using bound r)
    (fun i => by by_cases h : i ∈ S <;> simpa [h] using col i)
    (by simp only [Nat.card_eq_fintype_card,Fintype.card_option,I]; omega) v ne zero
  change let k := (S.filter fun i => v (.inl i) ≠ 0).card
         k ≠ 0 ∧ k ≠ 2 ∧ (G.Adj z.val x → k ≠ 1) at low
  dsimp only at low ⊢
  have filters : (S.filter fun i => v (.inl i) ≠ 0) = (S.filter fun i => b u i.val ≠ 0) := by
    ext i
    simp [bits]
  rw [filters] at low
  refine ⟨low.1,low.2.1,fun mark => ?_⟩
  have notOne := low.2.2 mark
  have cap := Finset.card_filter_le S (fun i => b u i.val ≠ 0)
  change (S.filter fun i => b u i.val ≠ 0).card = 3
  rcases sizes with h|h
  · have three : S.card = 3 := h.2.1
    have lim : (S.filter fun i => b u i.val ≠ 0).card ≤ 3 := cap.trans three.le
    obtain ⟨nz,nt,_⟩ := low
    omega
  · exact (h.1 mark).elim

end Erdos64.EightNeighborApex
