import Erdos64.ApexEightCoordinates
import Mathlib.LinearAlgebra.Dual.Lemmas

namespace Erdos64.EightNeighborApex
open ShortCycleReductions
open scoped Classical
universe u
variable {U W V : Type u} [Fintype U] [Fintype W]

/-- The binary bipartite adjacency map, with no column split. -/
noncomputable def adjacencyMap (adj : U → W → Prop) :
    (W → ZMod 2) →ₗ[ZMod 2] (U → ZMod 2) :=
  LinearMap.pi fun u => ∑ w ∈ Finset.univ.filter (adj u), LinearMap.proj w

theorem binary_sum {ι : Type*} (F : Finset ι) (b : ι → ZMod 2) :
    ∑ i ∈ F, b i = ((F.filter fun i => b i ≠ 0).card : ZMod 2) := by
  classical
  calc
    _ = ∑ i ∈ F, (if b i ≠ 0 then (1 : ZMod 2) else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      exact (by decide : ∀ a : ZMod 2, a = if a ≠ 0 then 1 else 0) _
    _ = _ := by rw [← Finset.sum_filter]; simp

/-- Extend marked parity from the image of the adjacency map to all row
vectors, then evaluate the extension on singletons to obtain vertex labels. -/
theorem exists_column_parity_labels (adj : U → W → Prop) (S : Finset W)
    (ann : ∀ b : W → ZMod 2, adjacencyMap adj b = 0 → ∑ w ∈ S, b w = 0) :
    ∃ color : U → ZMod 2, ∀ w, (∑ u ∈ Finset.univ.filter (fun u => adj u w), color u) =
        if w ∈ S then 1 else 0 := by
  classical
  let A := adjacencyMap adj
  let P : (W → ZMod 2) →ₗ[ZMod 2] ZMod 2 := ∑ w ∈ S, LinearMap.proj w
  have hm : P ∈ LinearMap.range A.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    intro b hb
    simpa [P, LinearMap.sum_apply] using ann b (LinearMap.mem_ker.mp hb)
  obtain ⟨σ,hσ⟩ := hm
  refine ⟨fun u => σ (Pi.single u 1),?_⟩
  intro w
  let F := Finset.univ.filter fun u => adj u w
  have hcol : A (Pi.single w 1) = ∑ u ∈ F, Pi.single u 1 := by
    funext j
    simp [A,adjacencyMap,F,LinearMap.sum_apply,Finset.sum_apply,Finset.sum_pi_single']
  have h := DFunLike.congr_fun hσ (Pi.single w 1)
  change σ (A (Pi.single w 1)) = P (Pi.single w 1) at h
  rw [hcol,map_sum] at h
  simpa [F,P,LinearMap.sum_apply,Finset.sum_pi_single'] using h

variable [Fintype V]

/-- Marked parity annihilates the right kernel in the actual eight-degree
graph. Thus its marked columns have odd color sum and the others even. -/
theorem parity_labels_of_eight (G : SimpleGraph V) (m : IsOrderMinimalCounterexample G)
    (x : V) (eight : Nat.card (G.neighborSet x) = 8)
    (ordinary : ∀ v, v ≠ x → Nat.card (G.neighborSet v) = 3)
    (W U : Set V) (hW : G.IsIndepSet W) (hU : G.IsIndepSet U) (dis : Disjoint W U)
    (cover : W ∪ U = ({x} : Set V)ᶜ) :
    ∃ color : ↥U → ZMod 2, ∀ w : W,
      (∑ u ∈ Finset.univ.filter (fun u : U => G.Adj u.val w.val), color u) =
        if G.Adj w.val x then 1 else 0 := by
  classical
  let adj := fun (u : U) (w : W) => G.Adj u.val w.val
  let S := Finset.univ.filter fun w : W => G.Adj w.val x
  have cardSide (B : Set V) :
      (G.neighborSet x ∩ B).ncard =
        (Finset.univ.filter fun w : B => G.Adj w.val x).card := by
    let T := Finset.univ.filter fun w : B => G.Adj w.val x
    have him : Subtype.val '' (↑T : Set ↥B) = G.neighborSet x ∩ B := by
      ext v
      exact ⟨fun ⟨w,hw,he⟩ => he ▸ ⟨(Finset.mem_filter.mp hw).2.symm,w.property⟩,
        fun h => ⟨⟨v,h.2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.1.symm⟩,rfl⟩⟩
    rw [← him, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]
  obtain ⟨fw,fu⟩ := four_cubic_neighbors_of_vertex_deletion G m x hW hU dis cover
  have lw : 4 ≤ (G.neighborSet x ∩ W).ncard := fw.trans (Set.ncard_le_ncard fun _ h => h.1)
  have lu : 4 ≤ (G.neighborSet x ∩ U).ncard := fu.trans (Set.ncard_le_ncard fun _ h => h.1)
  have union := Set.ncard_union_eq (dis.mono (Set.inter_subset_right (s := G.neighborSet x))
    (Set.inter_subset_right (s := G.neighborSet x)))
  have cap := Set.ncard_le_ncard (show (G.neighborSet x ∩ W) ∪ (G.neighborSet x ∩ U) ⊆ G.neighborSet x
    from Set.union_subset Set.inter_subset_left Set.inter_subset_left)
  have sc : S.card = 4 := by
    change (G.neighborSet x).ncard = 8 at eight
    change (Finset.univ.filter _).card = 4
    rw [← cardSide W]
    omega
  have ann (b : ↥W → ZMod 2) (hb : adjacencyMap adj b = 0) : ∑ w ∈ S, b w = 0 := by
    by_cases zero : b = 0
    · simp [zero]
    let L := Finset.univ.filter fun w : W => b w ≠ 0
    have ne : L.Nonempty := by
      by_contra empty
      apply zero
      funext w
      by_contra h
      exact empty ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
    have ker (u : U) : Even ((L.filter fun w => G.Adj w.val u.val).card) := by
      have h := congrFun hb u
      change (adjacencyMap adj b) u = 0 at h
      have h' : ∑ w ∈ Finset.univ.filter (adj u), b w = 0 := by
        simpa [adjacencyMap,LinearMap.sum_apply] using h
      rw [binary_sum] at h'
      apply ZMod.natCast_eq_zero_iff_even.mp
      simpa [L,adj,Finset.filter_filter,and_comm,G.adj_comm] using h'
    have contains := left_kernel_contains_marks G m x eight ordinary U W hU hW dis.symm
      (by rwa [Set.union_comm]) L ne ker
    have allMarks : S.filter (fun w => b w ≠ 0) = S := by
      apply Finset.filter_true_of_mem
      intro w hw
      exact (Finset.mem_filter.mp (contains w (Finset.mem_filter.mp hw).2)).2
    rw [binary_sum,allMarks,sc]
    decide
  simpa [adj,S] using exists_column_parity_labels adj S ann

/-- A parity labeling cannot vanish on an entire split column: otherwise
the parity output would be a linear combination of the ordinary outputs. -/
theorem split_sees_color (adj : U → W → Prop) (N : Finset U) (S : Finset W)
    (full : Function.Surjective (evenSelection adj N S))
    (c : U → ZMod 2)
    (hcol : ∀ w, ∑ u ∈ Finset.univ.filter (fun u => adj u w), c u =
      if w ∈ S then 1 else 0) : ∃ u ∈ N, c u ≠ 0 := by
  classical
  by_contra! hz
  obtain ⟨v,hv⟩ := full (fun o => o.elim 1 (fun _ => 0))
  have rows (u : U) : c u * (∑ w, if adj u w then v (.inl w) else 0) = 0 := by
    by_cases hu : u ∈ N
    · simp [hz u hu]
    have h := congrFun hv (some u)
    have h' : ∑ w ∈ Finset.univ.filter (adj u), v (.inl w) = 0 := by
      simpa [evenSelection,LinearMap.sum_apply,hu] using h
    rw [← Finset.sum_filter,h',mul_zero]
  have eqn : (∑ u, ∑ w : W, if adj u w then c u * v (.inl w) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro u _
    simpa [Finset.mul_sum,mul_ite] using rows u
  rw [Finset.sum_comm] at eqn
  have cols (w : W) : (∑ u : U, if adj u w then c u * v (.inl w) else 0) =
      if w ∈ S then v (.inl w) else 0 := by
    rw [← Finset.sum_filter,← Finset.sum_mul,hcol]
    split <;> simp
  simp_rw [cols] at eqn
  have one := congrFun hv none
  have hp : ∑ w ∈ S, v (.inl w) = 1 := by simpa [evenSelection,LinearMap.sum_apply] using one
  rw [← Finset.sum_filter] at eqn
  simp at eqn
  exact one_ne_zero (hp.symm.trans eqn)

/-- In an eight-degree graph every parity labeling sees a nonzero neighbor
at every column, even if this column is unmarked. -/
theorem every_column_sees_color (G : SimpleGraph V) (m : IsOrderMinimalCounterexample G)
    (x : V) (eight : Nat.card (G.neighborSet x) = 8)
    (ordinary : ∀ v, v ≠ x → Nat.card (G.neighborSet v) = 3)
    (W U : Set V) (hW : G.IsIndepSet W) (hU : G.IsIndepSet U) (dis : Disjoint W U)
    (cover : W ∪ U = ({x} : Set V)ᶜ) (c : ↥U → ZMod 2)
    (parity : ∀ w : W, (∑ u ∈ Finset.univ.filter (fun u : U => G.Adj u.val w.val), c u) =
      if G.Adj w.val x then 1 else 0) (z : W) :
    ∃ u : U, G.Adj u.val z.val ∧ c u ≠ 0 := by
  classical
  obtain ⟨_,full,_,_⟩ := split_rank_at_vertex G m x eight ordinary W U hW hU dis cover z
  obtain ⟨u,hu,hc⟩ := split_sees_color _ _ _ full c (fun i => by simpa using parity i.val)
  exact ⟨u,(Finset.mem_filter.mp hu).2,hc⟩

/-- The two ends selected at every column by a nonempty left kernel
support have opposite colors. Translating the labeling on the support
preserves every column parity. If both ends had the same color, this
translation could make both zero. -/
theorem opposite_projected_ends (G : SimpleGraph V) (m : IsOrderMinimalCounterexample G)
    (x : V) (eight : Nat.card (G.neighborSet x) = 8)
    (ordinary : ∀ v, v ≠ x → Nat.card (G.neighborSet v) = 3)
    (W U : Set V) (hW : G.IsIndepSet W) (hU : G.IsIndepSet U) (dis : Disjoint W U)
    (cover : W ∪ U = ({x} : Set V)ᶜ) (L : Finset ↥U) (ne : L.Nonempty)
    (kernel : ∀ w : W, Even ((L.filter fun u => G.Adj u.val w.val).card))
    (c : ↥U → ZMod 2)
    (parity : ∀ w : W, (∑ u ∈ Finset.univ.filter (fun u : U => G.Adj u.val w.val), c u) =
      if G.Adj w.val x then 1 else 0) (w : W) (a b : U) (ab : a ≠ b)
    (ha : a ∈ L) (hb : b ∈ L) (ea : G.Adj a.val w.val) (eb : G.Adj b.val w.val) :
    c a ≠ c b := by
  classical
  intro same
  let N (i : W) := Finset.univ.filter fun u : U => G.Adj u.val i.val
  have pair (i : W) : ((N i).filter (· ∈ L)).card = 2 := by
    have eq : (N i).filter (· ∈ L) = L.filter (fun u => G.Adj u.val i.val) := by
      ext u
      simp [N,and_comm]
    rw [eq]
    exact left_kernel_neighbors G m x eight ordinary W U hW hU dis cover L ne kernel i
  let d (u : U) := c u - (if u ∈ L then c a else 0)
  have pd (i : W) : (∑ u ∈ N i, d u) = if G.Adj i.val x then 1 else 0 := by
    simp only [d,Finset.sum_sub_distrib,← Finset.sum_filter,Finset.sum_const,pair]
    rw [two_nsmul,show c a + c a = 0 from (by decide : ∀ t : ZMod 2, t+t=0) _,sub_zero]
    exact parity i
  let F := (N w).filter fun u => d u ≠ 0
  obtain ⟨u,eu,hit⟩ := every_column_sees_color G m x eight ordinary W U hW hU dis cover d pd w
  have pos : 0 < F.card := Finset.card_pos.mpr ⟨u,by simpa [F,N] using And.intro eu hit⟩
  have zeros : ({a,b} : Finset ↥U) ⊆ (N w).filter (fun u => ¬ d u ≠ 0) := by
    intro t ht
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl <;> simp [N,d,ha,hb,ea,eb,same]
  have bound := Finset.card_le_card zeros
  simp [ab] at bound
  have count := Finset.filter_card_add_filter_neg_card_eq_card (s := N w) (fun u => d u ≠ 0)
  simp only [not_not] at count
  change F.card + _ = _ at count
  obtain ⟨sizes,_,_,_⟩ := split_rank_at_vertex G m x eight ordinary W U hW hU dis cover w
  rcases sizes with ⟨_,_,n⟩|⟨unmarked,_,n⟩
  · change (N w).card = 2 at n
    omega
  · change (N w).card = 3 at n
    have one : F.card = 1 := by omega
    have h := pd w
    rw [binary_sum,if_neg unmarked] at h
    change (F.card : ZMod 2) = 0 at h
    simp [one] at h

/-- Simultaneously project all columns onto their two kernel neighbors.
The resulting simple graph on the support is bipartite. -/
theorem exists_bipartite_kernel_projection (G : SimpleGraph V)
    (m : IsOrderMinimalCounterexample G) (x : V) (eight : Nat.card (G.neighborSet x) = 8)
    (ordinary : ∀ v, v ≠ x → Nat.card (G.neighborSet v) = 3)
    (W U : Set V) (hW : G.IsIndepSet W) (hU : G.IsIndepSet U) (dis : Disjoint W U)
    (cover : W ∪ U = ({x} : Set V)ᶜ) (L : Finset ↥U) (ne : L.Nonempty)
    (kernel : ∀ w : W, Even ((L.filter fun u => G.Adj u.val w.val).card)) :
    ∃ ends : ↥W → ↥L × ↥L, (∀ w, (ends w).1 ≠ (ends w).2 ∧
      L.filter (fun u => G.Adj u.val w.val) = {(ends w).1.val,(ends w).2.val}) ∧
      (midpointProjection ends).IsBipartite := by
  classical
  have pair := left_kernel_neighbors G m x eight ordinary W U hW hU dis cover L ne kernel
  have pairs (w : W) := Finset.card_eq_two.mp (pair w)
  choose a b diff eq using pairs
  have member (w : W) : a w ∈ L ∧ G.Adj (a w).val w.val ∧
      b w ∈ L ∧ G.Adj (b w).val w.val := by
    have ha : a w ∈ L.filter (fun u => G.Adj u.val w.val) := by rw [eq]; simp
    have hb : b w ∈ L.filter (fun u => G.Adj u.val w.val) := by rw [eq]; simp
    exact ⟨(Finset.mem_filter.mp ha).1,(Finset.mem_filter.mp ha).2,Finset.mem_filter.mp hb⟩
  let ends (w : W) : ↥L × ↥L := (⟨a w,(member w).1⟩,⟨b w,(member w).2.2.1⟩)
  refine ⟨ends,fun w => ⟨fun h => diff w (congrArg Subtype.val h),eq w⟩,?_⟩
  obtain ⟨c,parity⟩ := parity_labels_of_eight G m x eight ordinary W U hW hU dis cover
  let color (v : ↥L) : Fin 2 := c v.val
  have opposite (w : W) : color (ends w).1 ≠ color (ends w).2 :=
    opposite_projected_ends G m x eight ordinary W U hW hU dis cover L ne kernel c parity
      w _ _ (diff w) (member w).1 (member w).2.2.1 (member w).2.1 (member w).2.2.2
  refine ⟨SimpleGraph.Coloring.mk color ?_⟩
  intro i j edge
  obtain ⟨w,hw⟩ := edge.1
  rcases Sym2.mk_eq_mk_iff.mp hw with h|h
  · simpa only [h] using opposite w
  · simpa only [h,Prod.fst_swap,Prod.snd_swap] using (opposite w).symm

/-- In the projected bipartite graph, the four degree-two marks split
equally between the shores. Each mark contributes one unit of deficit
from the cubic degree sum. -/
theorem four_marks_split_evenly (left right marksLeft marksRight : ℕ)
    (four : marksLeft + marksRight = 4)
    (balance : 3 * left + marksRight = 3 * right + marksLeft) :
    marksLeft = 2 ∧ marksRight = 2 := by
  omega

end Erdos64.EightNeighborApex

