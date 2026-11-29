import Erdos64.SchurKernelDistance

namespace Erdos64.EightNeighborApex
open ShortCycleReductions
open scoped Classical
universe u
variable {V : Type u} [Fintype V]

set_option maxHeartbeats 700000 in
/-- Activate just one marked column and solve the ordinary equations.
At each odd marked row add its spoke to the apex. The chosen column
is free, so the low-carrier theorem forces the apex to have degree one
or two. That degree is exactly the boundary column weight. -/
theorem apex_schur_column_weight (G : SimpleGraph V) (m : IsOrderMinimalCounterexample G)
    (x : V) (cubic : ∀ v, v ≠ x → Nat.card (G.neighborSet v) = 3)
    (W U : Set V) (hW : G.IsIndepSet W) (hU : G.IsIndepSet U)
    (dis : Disjoint W U) (cover : W ∪ U = ({x} : Set V)ᶜ) :
    let T := fun u : U => G.Adj u.val x
    let S := fun w : W => G.Adj w.val x
    let adj := fun (u : U) (w : W) => G.Adj u.val w.val
    let K := boundarySchur adj T S (ordinary_adjacency_bijective G m x cubic W U hW hU dis cover)
    ∀ z : {w // S w},
      let k := (Finset.univ.filter fun t => K (Pi.single z 1) t ≠ 0).card
      k = 1 ∨ k = 2 := by
  classical
  intro T S adj K z
  let d : {w // S w} → ZMod 2 := Pi.single z 1
  let h (u : U) := if t : T u then K d ⟨u,t⟩ else 0
  obtain ⟨b,⟨prescribed,_,test⟩,_⟩ := schur_extension adj T S
    (ordinary_adjacency_bijective G m x cubic W U hW hU dis cover) d h
  have marked : (fun t : {u // T u} => h t.val) = K d := by funext t; simp [h,t.property]
  have ordinary : (fun t : {u // ¬ T u} => h t.val) = 0 := by funext t; simp [h,t.property]
  have full := test.mpr (by rw [ordinary,marked,map_zero,map_zero,add_zero])
  have col (w : W) : (Finset.univ.filter fun u => adj u w).card = if S w then 2 else 3 :=
    opposite_shore_count G x W U hW cover cubic w
  have row (u : U) : (Finset.univ.filter (adj u)).card = if T u then 2 else 3 := by
    have n := opposite_shore_count G x U W hU (by rwa [Set.union_comm]) cubic u
    simpa only [adj,G.adj_comm u.val _,T] using n
  have fw := (four_cubic_neighbors_of_vertex_deletion G m x hW hU dis cover).1
  obtain ⟨o,mo,oz⟩ : ∃ o : W, S o ∧ o ≠ z.val := by
    by_contra! no
    have sub : {v ∈ G.neighborSet x ∩ W | Nat.card (G.neighborSet v) = 3} ⊆ {z.val.val} :=
      fun v hv => congrArg Subtype.val (no ⟨v,hv.1.2⟩ hv.1.1.symm)
    have cap := Set.ncard_le_ncard sub
    rw [Set.ncard_singleton] at cap
    omega
  have off : b o = 0 := by
    have nz : (⟨o,mo⟩ : {w // S w}) ≠ z := fun e => oz (congrArg Subtype.val e)
    simpa [d,Pi.single_apply,nz,nz.symm] using prescribed ⟨o,mo⟩
  let F (u : U) := (Finset.univ.filter (adj u)).filter fun w => b w ≠ 0
  let ends (u : U) := if h u ≠ 0 then insert o (F u) else F u
  have om (u : U) : o ∉ F u := by simp [F,off]
  have par (u : U) : ((F u).card : ZMod 2) = h u := by
    rw [← binary_sum (Finset.univ.filter (adj u)) b]
    have eq := congrFun full u
    change adjacencyMap adj b u = _ at eq
    simpa [adjacencyMap,LinearMap.sum_apply] using eq
  have two (u : U) : (ends u).card = 0 ∨ (ends u).card = 2 := by
    have bound := (Finset.card_filter_le (Finset.univ.filter (adj u)) (fun w => b w ≠ 0)).trans (row u).le
    change (F u).card ≤ _ at bound
    unfold ends
    split_ifs with hu
    · have t : T u := by by_contra nt; exact hu (by simp [h,nt])
      rw [if_pos t] at bound
      have odd := Nat.not_even_iff_odd.mp (fun ev => hu ((par u).symm.trans (ZMod.natCast_eq_zero_iff_even.mpr ev)))
      obtain ⟨n,hn⟩ := odd
      rw [Finset.card_insert_of_notMem (om u)]
      omega
    · obtain ⟨n,hn⟩ := ZMod.natCast_eq_zero_iff_even.mp ((par u).trans (not_not.mp hu))
      split_ifs at bound <;> omega
  have reg (u : U) (w : W) (ne : w ≠ o) : w ∈ ends u ↔ adj u w ∧ b w ≠ 0 := by
    unfold ends
    split <;> simp [F,ne]
  have apex (u : U) : o ∈ ends u ↔ h u ≠ 0 := by
    by_cases p : h u = 0 <;> simp [ends,p,om u]
  have on : b z.val = 1 := by simpa [d] using prescribed z
  obtain ⟨u,hu⟩ := Finset.card_pos.mp (show 0 < (Finset.univ.filter fun u => adj u z.val).card by
    rw [col,if_pos z.property]; decide)
  have active := (reg u z.val oz.symm).2 ⟨(Finset.mem_filter.mp hu).2,by rw [on]; decide⟩
  let old (w : W) := if w = o then x else w.val
  have outside {v : V} (hv : v ∈ W ∪ U) : v ≠ x := by rwa [cover] at hv
  have inj : Function.Injective (Sum.elim old (Subtype.val : ↥U → V)) := by
    apply Sum.elim_injective.mpr
    refine ⟨?_,Subtype.val_injective,?_⟩
    · intro a b eq
      by_cases ha : a = o <;> by_cases hb : b = o <;> simp [old,ha,hb] at eq ⊢
      all_goals first | exact (outside (Or.inl b.property) eq.symm).elim
                      | exact (outside (Or.inl a.property) eq).elim
                      | exact Subtype.ext eq
    · intro w r
      by_cases e : w = o
      · simpa [old,e] using (outside (Or.inr r.property)).symm
      · simpa [old,e] using (show w.val ≠ r.val from fun hv => Set.disjoint_left.mp dis w.property (hv ▸ r.property))
  have bal := (equal_shores_of_vertex_deletion G m hW hU ⟨_,o.property⟩ ⟨_,u.property⟩ dis cover).1
  have total := Fintype.card_congr (shoreEquiv x W U o dis cover)
  have size := Fintype.card_congr (Equiv.optionSubtypeNe o)
  change Nat.card W = Nat.card U at bal
  simp only [Nat.card_eq_fintype_card,Fintype.card_sum,Fintype.card_option] at bal total size
  obtain ⟨a,az,pos,low⟩ := exists_low_with_unused m _ inj ends (by
    intro r w hw
    by_cases e : w = o
    · subst w
      have hit := (apex r).1 hw
      have t : T r := by by_contra nt; exact hit (by simp [h,nt])
      simpa [old] using t.symm
    · simpa [old,e] using (show G.Adj w.val r.val from ((reg r w e).1 hw).1.symm))
    two ⟨u,_,active⟩ z.val (by rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]; omega)
  have ao : a = o := by
    by_contra ne
    have count : uses ends a = if b a ≠ 0 then (Finset.univ.filter fun r => adj r a).card else 0 := by
      by_cases ba : b a = 0 <;> simp [uses,fun r => reg r a ne,ba]
    by_cases sa : S a
    · have diff : (⟨a,sa⟩ : {w // S w}) ≠ z := fun e => az (congrArg Subtype.val e)
      have ba : b a = 0 := by simpa [d,Pi.single_apply,diff,diff.symm] using prescribed ⟨a,sa⟩
      simp [ba] at count
      omega
    · rw [col,if_neg sa] at count
      split_ifs at count <;> omega
  let D := Finset.univ.filter fun u => h u ≠ 0
  have count : uses ends a = D.card := by rw [ao]; simp only [uses,apex,D,Finset.card_filter]
  have card : (Finset.univ.filter fun t => K d t ≠ 0).card = D.card := by
    apply Finset.card_bij (fun t _ => t.val)
    · intro t ht
      simpa [D,h,t.property] using (Finset.mem_filter.mp ht).2
    · exact fun _ _ _ _ e => Subtype.ext e
    · intro v hv
      have hit := (Finset.mem_filter.mp hv).2
      have t : T v := by by_contra nt; exact hit (by simp [h,nt])
      exact ⟨⟨v,t⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [h,t] using hit⟩,rfl⟩
  change (Finset.univ.filter fun t => K d t ≠ 0).card = 1 ∨ (Finset.univ.filter fun t => K d t ≠ 0).card = 2
  rw [card]
  omega

/-- The rows obey the same weight bound, on the same boundary matrix. -/
theorem apex_schur_row_weight (G : SimpleGraph V) (m : IsOrderMinimalCounterexample G)
    (x : V) (cubic : ∀ v, v ≠ x → Nat.card (G.neighborSet v) = 3)
    (W U : Set V) (hW : G.IsIndepSet W) (hU : G.IsIndepSet U)
    (dis : Disjoint W U) (cover : W ∪ U = ({x} : Set V)ᶜ) :
    let T := fun u : U => G.Adj u.val x
    let S := fun w : W => G.Adj w.val x
    let adj := fun (u : U) (w : W) => G.Adj u.val w.val
    let K := boundarySchur adj T S (ordinary_adjacency_bijective G m x cubic W U hW hU dis cover)
    ∀ t : {u // T u},
      let k := (Finset.univ.filter fun s : {w // S w} => K (Pi.single s 1) t ≠ 0).card
      k = 1 ∨ k = 2 := by
  classical
  intro T S adj K t
  have cov : U ∪ W = ({x} : Set V)ᶜ := by rwa [Set.union_comm]
  have bound := apex_schur_column_weight G m x cubic U W hU hW dis.symm cov t
  have entry := apex_schur_transpose G m x cubic W U hW hU dis cover t
  dsimp only at bound ⊢
  change (Finset.univ.filter fun s : {w // S w} => K (Pi.single s 1) t ≠ 0).card = 1 ∨
    (Finset.univ.filter fun s : {w // S w} => K (Pi.single s 1) t ≠ 0).card = 2
  simpa only [← entry] using bound

end Erdos64.EightNeighborApex
