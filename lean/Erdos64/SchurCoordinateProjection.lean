import Erdos64.SchurProjectionDeficit

namespace Erdos64.EightNeighborApex
open SimpleGraph ShortCycleReductions
open scoped Classical
universe u
variable {A W V : Type u}

/-- Keep exactly the middle vertices with two selected neighbors. The
projection counts distinct edges and lifts every simple cycle at double length. -/
theorem paired_projection_realizes [Fintype A] [Fintype W] (G : SimpleGraph V)
    (old : A ↪ V) (mid : W ↪ V) (dis : ∀ a w, old a ≠ mid w)
    (four : ¬ HasCycleLength G 4) :
    let adj := fun a w => G.Adj (old a) (mid w)
    let count := fun w => (Finset.univ.filter fun a => adj a w).card
    ∃ J : SimpleGraph A,
      (∀ a b, J.Adj a b → ∃ w, count w = 2 ∧ adj a w ∧ adj b w) ∧
      (∀ a, Nat.card (J.neighborSet a) =
        (Finset.univ.filter fun w => adj a w ∧ count w = 2).card) ∧
      (∀ n, HasCycleLength J n → HasCycleLength G (2*n)) := by
  classical
  intro adj count
  let B := {w : W // count w = 2}
  have ports (w : B) : ∃ p : A × A, p.1 ≠ p.2 ∧ ∀ a, adj a w.val ↔ a ∈ Sym2.mk p := by
    obtain ⟨a,b,ne,pair⟩ := Finset.card_eq_two.mp w.property
    refine ⟨(a,b),ne,fun j => ?_⟩
    have h := Finset.ext_iff.mp pair j
    simpa [Sym2.mem_iff] using h
  choose ends distinct inc using ports
  have links (w : B) : G.Adj (old (ends w).1) (mid w.val) ∧ G.Adj (old (ends w).2) (mid w.val) :=
    ⟨(inc w _).mpr (Sym2.mem_mk_left ..),(inc w _).mpr (Sym2.mem_mk_right ..)⟩
  obtain ⟨_,degree,f,hf⟩ := midpointProjection_realizes ends old (fun w : B => mid w.val)
    old.injective (mid.injective.comp Subtype.val_injective) (fun a w => dis a w.val) distinct links four
  refine ⟨midpointProjection ends,?_,?_,?_⟩
  · intro a b h
    change (fromEdgeSet (Set.range fun w => Sym2.mk (ends w))).Adj a b at h
    obtain ⟨w,eq⟩ := h.1
    change Sym2.mk (ends w) = s(a,b) at eq
    refine ⟨w.val,w.property,(inc w a).mpr ?_,(inc w b).mpr ?_⟩
    · rw [eq]; exact Sym2.mem_mk_left .. 
    · rw [eq]; exact Sym2.mem_mk_right ..
  · intro a
    rw [degree,Nat.card_eq_fintype_card,Fintype.card_subtype]
    apply Finset.card_bij (fun w _ => w.val)
    · intro w hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(inc w a).mpr (Finset.mem_filter.mp hw).2,w.property⟩
    · exact fun _ _ _ _ h => Subtype.ext h
    · intro w hw
      obtain ⟨aw,two⟩ := (Finset.mem_filter.mp hw).2
      let j : B := ⟨w,two⟩
      exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(inc j a).mp aw⟩,rfl⟩
  · intro n h
    obtain ⟨v,p,hp,len⟩ := cycleLength_double_in_subdivision h
    exact ⟨f v,p.map f,hp.map hf,by simpa using len⟩

/-- The two row labels at any pair of distinct neighbors complete a column triangle. -/
theorem apex_incident_pair_sum [Fintype V] (G : SimpleGraph V)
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
    ∀ (w : W) (a b : U), a ≠ b → adj a w → adj b w →
      ((∃ c, L a + L b = L c) ∨ ∃ j, L a + L b = K (Pi.single j 1)) := by
  classical
  intro T S adj inv K L w a b ab aw bw
  let N := Finset.univ.filter fun u : U => adj u w
  have memA : a ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _,aw⟩
  have memB : b ∈ N.erase a := Finset.mem_erase.mpr ⟨ab.symm,Finset.mem_filter.mpr ⟨Finset.mem_univ _,bw⟩⟩
  let R := (N.erase a).erase b
  have sumA := Finset.sum_erase_add N L memA
  have sumB := Finset.sum_erase_add (N.erase a) L memB
  have sum : (∑ u ∈ R, L u) + (L a + L b) = ∑ u ∈ N, L u := by
    rw [← sumA,← sumB]
    dsimp [R]
    abel
  have card : R.card = N.card - 2 := by
    simp only [R,Finset.card_erase_of_mem memA,Finset.card_erase_of_mem memB]
    omega
  have width := opposite_shore_count G x W U hW cover cubic w
  change N.card = if S w then 2 else 3 at width
  obtain ⟨ordinary,marked⟩ := rowCode_column_sums adj T S inv
  by_cases hw : S w
  · right
    let j : {w // S w} := ⟨w,hw⟩
    refine ⟨j,?_⟩
    have empty : R = ∅ := Finset.card_eq_zero.mp (by simp [card,width,hw])
    simpa [empty] using sum.trans (marked j)
  · left
    have one : R.card = 1 := by simp [card,width,hw]
    obtain ⟨c,hc⟩ := Finset.card_eq_one.mp one
    refine ⟨c,?_⟩
    have zero : L c + (L a + L b) = 0 := by simpa [hc] using sum.trans (ordinary ⟨w,hw⟩)
    funext i
    exact (by decide : ∀ p q r : ZMod 2, r+(p+q)=0 → p+q=r) _ _ _ (congrFun zero i)

set_option maxHeartbeats 1600000 in
/-- A single boundary circle on four, five or six rows contradicts order minimality. -/
theorem apex_no_single_small_circle [Fintype V] (G : SimpleGraph V)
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
      False := by
  classical
  intro T S adj inv K n _ size idx col cycle
  let i := idx 0
  let L := rowCode adj T S inv
  let A := {u : U // L u i ≠ 0}
  let old : A ↪ V := ⟨fun a => a.val.val,Subtype.val_injective.comp Subtype.val_injective⟩
  let mid : ↥W ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  have no4 : ¬ HasCycleLength G 4 := fun hc => m.2.1 ⟨2,by decide,hc⟩
  obtain ⟨J,edges,deg,lift⟩ := paired_projection_realizes G old mid
    (fun a w eq => Set.disjoint_right.mp dis a.val.property (show old a ∈ W by rw [eq]; exact w.property)) no4
  let color (a : A) : Fin 2 := if L a.val = Pi.single i 1 then 0 else 1
  have bip : J.IsBipartite := by
    refine ⟨SimpleGraph.Coloring.mk color ?_⟩
    intro a b edge
    obtain ⟨w,_,aw,bw⟩ := edges a b edge
    have third := apex_incident_pair_sum G m x cubic W U hW hU dis cover w a.val b.val
      (fun eq => edge.ne (Subtype.ext eq)) aw bw
    have opposite := apex_small_circle_projection_colors G m x cubic W U hW hU dis cover n size idx col cycle
      i a.val b.val a.property b.property third
    change L a.val = Pi.single i 1 ↔ L b.val ≠ Pi.single i 1 at opposite
    by_cases h : L a.val = Pi.single i 1
    · simp [color,h,opposite.mp h]
    · have other : L b.val = Pi.single i 1 := by by_contra ne; exact h (opposite.mpr ne)
      simp [color,h,other]
  have budget : (∑ a : A, (3 - Nat.card (J.neighborSet a))) ≤ 3 := by
    have exactCount := apex_small_circle_deficit_three G m x cubic W U hW hU dis cover n size idx col cycle i
    apply le_of_eq
    apply Eq.trans _ exactCount
    apply Finset.sum_congr rfl
    intro a _
    rw [deg]
    try rfl
  have psel : L i.val i ≠ 0 := by
    have unit : L i.val = Pi.single i 1 := marked_rowCode adj T S inv i
    simp [unit]
  let p : A := ⟨i.val,psel⟩
  have rs : (Finset.univ.filter (adj i.val)).card = 2 := by
    have cnt := opposite_shore_count G x U W hU (by rwa [Set.union_comm]) cubic i.val
    simpa only [adj,G.adj_comm i.val.val _,if_pos (show G.Adj x i.val.val from i.property.symm)] using cnt
  have off : i.val.val ≠ x := by
    have h : i.val.val ∈ W ∪ U := Or.inr i.val.property
    rwa [cover] at h
  obtain ⟨w,aw,ordinary⟩ : ∃ w : W, adj i.val w ∧ ¬ S w := by
    by_contra! all
    have cap : (Finset.univ.filter (adj i.val)).card ≤ 1 := Finset.card_le_one.mpr (by
      intro a ha b hb
      have ea := (Finset.mem_filter.mp ha).2
      have eb := (Finset.mem_filter.mp hb).2
      exact Subtype.ext (HighEvenGirth.common_neighbor_unique_of_no_four no4 off ea
        (all a ea).symm eb (all b eb).symm))
    omega
  let N := Finset.univ.filter fun u : U => adj u w
  let count := (Finset.univ.filter fun a : A => adj a.val w).card
  have same : count = (N.filter fun u => L u i ≠ 0).card := by
    apply Finset.card_bij (fun a _ => a.val)
    · intro a ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp ha).2⟩,a.property⟩
    · exact fun _ _ _ _ eq => Subtype.ext eq
    · intro u hu
      obtain ⟨h,nz⟩ := Finset.mem_filter.mp hu
      exact ⟨⟨u,nz⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp h).2⟩,rfl⟩
  have pos : 0 < count := Finset.card_pos.mpr ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,aw⟩⟩
  have cases := (apex_coordinate_column_counts G m x cubic W U hW hU dis cover i).1 ⟨w,ordinary⟩
  change (N.filter fun u => L u i ≠ 0).card = 0 ∨ (N.filter fun u => L u i ≠ 0).card = 2 at cases
  have two : count = 2 := by omega
  have degreePos : 0 < Nat.card (J.neighborSet p) := by
    rw [deg]
    exact Finset.card_pos.mpr ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,aw,two⟩⟩
  obtain ⟨q,hq⟩ := (Set.nonempty_of_ncard_ne_zero (s := J.neighborSet p) (by exact Nat.ne_of_gt degreePos))
  apply small_projection_contradiction G m J bip hq budget (Nat.card_le_card_of_injective old old.injective)
  rintro ⟨k,hk,path⟩
  exact ⟨k+1,by omega,by simpa [pow_succ'] using lift _ path⟩

end Erdos64.EightNeighborApex
