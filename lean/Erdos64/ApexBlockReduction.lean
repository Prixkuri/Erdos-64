import Erdos64.ApexLabelBlocks
import Erdos64.ApexEdgeDeletion

namespace Erdos64.EightNeighborApex
open SimpleGraph ShortCycleReductions
open scoped Classical
universe u
variable {A B W V : Type u}

/-- In the component of the exceptional vertex a tree would have total
degree deficit two. The hypotheses allow at most one. -/
theorem cycle_of_one_possible_leaf [Fintype A] (J : SimpleGraph A) (p : A)
    (degree : ∀ v, 2 ≤ Nat.card (J.neighborSet v) + (if v = p then 1 else 0)) :
    ¬ J.IsAcyclic := by
  classical
  intro forest
  let C := J.connectedComponentMk p
  letI : Fintype C := Fintype.ofFinite _
  let q : C := ⟨p,rfl⟩
  have row (v : C) : 2 ≤ C.toSimpleGraph.degree v + (if v = q then 1 else 0) := by
    let e : C.toSimpleGraph.neighborSet v ≃ J.neighborSet v.val :=
      { toFun := fun y => ⟨y.val.val,y.property⟩
        invFun := fun y => ⟨⟨y.val,C.mem_supp_of_adj_mem_supp v.property y.property⟩,y.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have de := Nat.card_congr e
    rw [Nat.card_eq_fintype_card,C.toSimpleGraph.card_neighborSet_eq_degree] at de
    rw [de]
    simpa [q,Subtype.ext_iff] using degree v.val
  have bound := Finset.sum_le_sum (s := Finset.univ) (fun v _ => row v)
  rw [Finset.sum_add_distrib] at bound
  have tree := (forest.isTree_connectedComponent C).card_edgeFinset
  have handshake := C.toSimpleGraph.sum_degrees_eq_twice_card_edges
  simp at bound
  omega

/-- Removing the one unused column incidence decreases the projected
degree only at the distinguished carrier. -/
theorem block_incidence_count [Fintype W] (keep : W → Prop) (adj : A → W → Prop)
    (p : A) (z : W) (omitted : ¬ keep z) (hit : adj p z)
    (complete : ∀ a w, adj a w → keep w ∨ (a = p ∧ w = z))
    (ends : {w // keep w} → A × A)
    (inc : ∀ a w, a ∈ Sym2.mk (ends w) ↔ adj a w.val) (a : A) :
    Nat.card {w : {w // keep w} // a ∈ Sym2.mk (ends w)} + (if a = p then 1 else 0) =
      (Finset.univ.filter (adj a)).card := by
  classical
  let N := Finset.univ.filter (adj a)
  have base : Nat.card {w : {w // keep w} // a ∈ Sym2.mk (ends w)} = (N.filter keep).card := by
    let e : {w : {w // keep w} // a ∈ Sym2.mk (ends w)} ≃ ↥(N.filter keep) :=
      { toFun := fun w => ⟨w.val.val,by simp [N,(inc a w.val).1 w.property,w.val.property]⟩
        invFun := fun w =>
          let wk := Finset.mem_filter.mp w.property
          ⟨⟨w.val,wk.2⟩,(inc _ _).2 (Finset.mem_filter.mp wk.1).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe]
  have rest : N.filter (fun w => ¬ keep w) = (if a = p then {z} else ∅) := by
    ext w
    by_cases eq : a = p
    · subst a
      simp only [if_true,Finset.mem_filter,N,Finset.mem_univ,true_and,Finset.mem_singleton]
      exact ⟨fun h => ((complete p w h.1).resolve_left h.2).2,fun h => h ▸ ⟨hit,omitted⟩⟩
    · simp only [if_neg eq,Finset.notMem_empty,iff_false,Finset.mem_filter,N,Finset.mem_univ,true_and]
      exact fun h => eq (((complete a w h.1).resolve_left h.2).1)
  have total := Finset.filter_card_add_filter_neg_card_eq_card (s := N) keep
  rw [rest] at total
  rw [base]
  split_ifs at total ⊢ <;> simpa using total

/-- A classified four-block configuration cannot be realized on the
two shores of an order-minimal counterexample. -/
theorem impossible_label_blocks {U : Type u} [Fintype U] [Fintype W] [Fintype V]
    (G : SimpleGraph V) (m : IsOrderMinimalCounterexample G)
    (old : U → V) (mid : W → V) (ho : Function.Injective old) (hm : Function.Injective mid)
    (dis : ∀ u w, old u ≠ mid w) (N : W → Finset U)
    (realizes : ∀ w u, u ∈ N w → G.Adj (old u) (mid w))
    (mark : W → Prop) (name : Fin 4 ≃ {w // mark w}) (label : U → Label)
    (sizes : ∀ w, (N w).card = if mark w then 2 else 3)
    (marked : ∀ i, (N (name i).val).image label = {Finset.univ,Finset.univ.erase i})
    (unmarked : ∀ w, ¬ mark w → ∃ j : Fin 4,
      (N w).image label = {Finset.univ,{j},Finset.univ.erase j})
    (T : Finset U) (four : T.card = 4)
    (row : ∀ u, (Finset.univ.filter fun w => u ∈ N w).card = if u ∈ T then 2 else 3) : False := by
  classical
  obtain ⟨i,few⟩ := exists_block_with_one_mark_or_less label T four
  let A := {u // InLabelBlock i (label u)}
  let keep (w : W) := (N w).image label = {Finset.univ,{i},Finset.univ.erase i}
  let B := {w // keep w}
  obtain ⟨p,ends,labels,inc,complete,hit⟩ := label_block_routes N mark name label sizes marked unmarked i
  let J := midpointProjection ends
  have distinct : ({i} : Label) ≠ Finset.univ.erase i := by
    intro h
    have mem : i ∈ Finset.univ.erase i := h ▸ Finset.mem_singleton_self i
    simp at mem
  have opposite (w : B) : label (ends w).1.val ≠ label (ends w).2.val := by
    rw [(labels w).1,(labels w).2]
    exact distinct
  have lift (w : B) : G.Adj (old (ends w).1.val) (mid w.val) ∧ G.Adj (old (ends w).2.val) (mid w.val) :=
    ⟨realizes _ _ ((inc _ _).1 (Sym2.mem_iff.mpr (Or.inl rfl))),
      realizes _ _ ((inc _ _).1 (Sym2.mem_iff.mpr (Or.inr rfl)))⟩
  obtain ⟨_,hd,f,hf⟩ := midpointProjection_realizes ends (fun a : A => old a.val) (fun w : B => mid w.val)
    (ho.comp Subtype.val_injective) (hm.comp Subtype.val_injective)
    (fun a w => dis a.val w.val) (fun w h => opposite w (congrArg (fun a : A => label a.val) h))
    lift (fun hc => m.2.1 ⟨2,by decide,hc⟩)
  have omitted : ¬ keep (name i).val := by
    intro h
    have eq := (marked i).symm.trans h
    have three : ∀ j : Fin 4, ({Finset.univ,{j},Finset.univ.erase j} : Finset Label).card = 3 := by decide
    have two : ∀ j : Fin 4, ({Finset.univ,Finset.univ.erase j} : Finset Label).card = 2 := by decide
    exact (by decide : (2:ℕ) ≠ 3) ((two i).symm.trans ((congrArg Finset.card eq).trans (three i)))
  have degree (a : A) : Nat.card (J.neighborSet a) + (if a = p then 1 else 0) =
      if a.val ∈ T then 2 else 3 := by
    have h := block_incidence_count keep (fun (a : A) w => a.val ∈ N w) p (name i).val omitted hit complete ends inc a
    rw [hd]
    rw [← row]
    convert h using 1
    · apply congrArg₂ Nat.add
      · rfl
      · by_cases eq : a = p <;> simp only [eq,if_true,if_false]
    · congr 1
      ext w
      simp
  have cyclic := cycle_of_one_possible_leaf J p (fun a => by
    have h := degree a
    by_cases eq : a = p
    · rw [if_pos eq] at h ⊢
      split_ifs at h <;> omega
    · rw [if_neg eq] at h ⊢
      split_ifs at h <;> omega)
  have col : J.IsBipartite := by
    let color (a : A) : Fin 2 := if label a.val = {i} then 0 else 1
    refine ⟨SimpleGraph.Coloring.mk color ?_⟩
    intro a b edge
    obtain ⟨w,hw⟩ := edge.1
    have diff : color (ends w).1 ≠ color (ends w).2 := by
      simp [color,(labels w).1,(labels w).2,distinct.symm]
    rcases Sym2.mk_eq_mk_iff.mp hw with h|h
    · simpa only [h] using diff
    · simpa only [h,Prod.fst_swap,Prod.snd_swap] using diff.symm
  let D := T.filter fun u => InLabelBlock i (label u)
  let low := Finset.univ.filter fun a : A => Nat.card (J.neighborSet a) < 3
  have sub : low.image Subtype.val ⊆ insert p.val D := by
    rintro _ h
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
    by_cases hp : a = p
    · simp [hp]
    · have hdeg := degree a
      have hl : Nat.card (J.neighborSet a) < 3 := (Finset.mem_filter.mp ha).2
      by_cases ht : a.val ∈ T
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨ht,a.property⟩)
      · rw [if_neg hp,if_neg ht,Nat.add_zero] at hdeg
        omega
  have count := (Finset.card_le_card sub).trans (Finset.card_insert_le p.val D)
  rw [Finset.card_image_of_injective _ Subtype.val_injective] at count
  have lowBound : Nat.card {v : A // Nat.card (J.neighborSet v) < 3} ≤ 3 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    change low.card ≤ 3
    change D.card ≤ 1 at few
    omega
  rcases bipartite_powerCycle_or_smaller_graph J col cyclic lowBound with pow|smaller
  · exact noPowerCycle_of_subdivision_embedding f hf m.2.1 pow
  · obtain ⟨X,inst,K,hX,hK,minK,size⟩ := smaller
    letI := inst
    exact hK (m.2.2.2 X K hX minK (size.trans_le (Nat.card_le_card_of_injective
      (fun a : A => old a.val) (ho.comp Subtype.val_injective))))

/-- Section 6.14, unique high vertex. -/
theorem unique_apex_degree_ten [Fintype V] (G : SimpleGraph V) (m : IsOrderMinimalCounterexample G)
    (x : V) (bip : (G.induce ({x} : Set V)ᶜ).IsBipartite)
    (ordinary : ∀ v, v ≠ x → Nat.card (G.neighborSet v) = 3) : 10 ≤ Nat.card (G.neighborSet x) := by
  classical
  rcases unique_apex_eight_or_ten G m x bip ordinary with eight|ten
  · exfalso
    obtain ⟨W,U,hW,hU,dis,cover⟩ := independent_shores_of_deletion G x bip
    obtain ⟨name,label,cls⟩ := apex_classified_neighborhoods G m x eight ordinary W U hW hU dis cover
    have cov : U ∪ W = ({x} : Set V)ᶜ := by rwa [Set.union_comm]
    obtain ⟨other,_,_⟩ := apex_classified_neighborhoods G m x eight ordinary U W hU hW dis.symm cov
    let N (w : W) := Finset.univ.filter fun u : U => G.Adj u.val w.val
    let T := Finset.univ.filter fun u : U => G.Adj u.val x
    have four : T.card = 4 := by
      have h := Fintype.card_congr other
      simpa [T,Fintype.card_subtype] using h.symm
    apply impossible_label_blocks G m (Subtype.val : ↥U → V) (Subtype.val : ↥W → V)
      Subtype.val_injective Subtype.val_injective
      (fun u w h => Set.disjoint_right.mp dis u.property (h ▸ w.property))
      N (fun _ _ h => (Finset.mem_filter.mp h).2)
      (fun w : W => G.Adj w.val x) name label _ (fun i => (cls _).1 i rfl)
      (fun w => (cls w).2) T four
    · intro u
      have modes := (split_rank_at_vertex G m x eight ordinary U W hU hW dis.symm cov u).1
      rcases modes with ⟨h,_,sz⟩|⟨h,_,sz⟩
      · simpa [N,T,h,h.symm,G.adj_comm] using sz
      · have rev : ¬ G.Adj x u.val := fun e => h e.symm
        simpa [N,T,h,rev,G.adj_comm] using sz
    · intro w
      have modes := (split_rank_at_vertex G m x eight ordinary W U hW hU dis cover w).1
      rcases modes with ⟨h,_,sz⟩|⟨h,_,sz⟩ <;> simpa [N,h] using sz
  · exact ten

/-- Section 6.14, one further high vertex, including the adjacent case. -/
theorem two_high_apex_degree_eleven [Fintype V] (G : SimpleGraph V) (m : IsOrderMinimalCounterexample G)
    (x y : V) (hne : y ≠ x) (bip : (G.induce ({x} : Set V)ᶜ).IsBipartite)
    (high : 4 ≤ Nat.card (G.neighborSet y))
    (ordinary : ∀ v, v ≠ x → v ≠ y → Nat.card (G.neighborSet v) = 3) :
    11 ≤ Nat.card (G.neighborSet x) := by
  classical
  rcases degree_eleven_or_eight_witness G m hne bip high ordinary with bound|⟨_,_,hm,hb,eight,ho⟩
  · exact bound
  · have ten := unique_apex_degree_ten _ hm x hb ho
    omega

/-- Theorem 6.14 with the odd-cycle transversal hypothesis stated on
walks of the original graph. The last clause exhibits two more high
vertices when the apex has degree eight or nine. -/
theorem theorem_six_fourteen [Fintype V] (G : SimpleGraph V) (m : IsOrderMinimalCounterexample G)
    (x : V) (meet : ∀ (v : V) (p : G.Walk v v), p.IsCycle → Odd p.length → x ∈ p.support) :
    ((∀ v, v ≠ x → Nat.card (G.neighborSet v) = 3) → 10 ≤ Nat.card (G.neighborSet x)) ∧
    (∀ y ≠ x, 4 ≤ Nat.card (G.neighborSet y) →
      (∀ v, v ≠ x → v ≠ y → Nat.card (G.neighborSet v) = 3) → 11 ≤ Nat.card (G.neighborSet x)) ∧
    (Nat.card (G.neighborSet x) = 8 ∨ Nat.card (G.neighborSet x) = 9 →
      ∃ y ≠ x, ∃ z ≠ x, z ≠ y ∧ 4 ≤ Nat.card (G.neighborSet y) ∧ 4 ≤ Nat.card (G.neighborSet z)) := by
  classical
  have bip : (G.induce ({x} : Set V)ᶜ).IsBipartite := by
    apply bipartite_of_no_odd_cycle
    rintro n odd ⟨v,p,hp,hl⟩
    let f := SimpleGraph.Embedding.induce (G := G) ({x} : Set V)ᶜ
    have mem := meet _ (p.map f.toHom) (hp.map f.injective) (by simpa [hl] using odd)
    rw [Walk.support_map,List.mem_map] at mem
    obtain ⟨u,_,eq⟩ := mem
    exact u.property eq
  have one := unique_apex_degree_ten G m x bip
  have two := two_high_apex_degree_eleven G m x
  refine ⟨one,fun y ne => two y ne bip,?_⟩
  intro small
  have first : ∃ y ≠ x, 4 ≤ Nat.card (G.neighborSet y) := by
    by_contra! h
    have bound := one (fun v hv => by have := m.2.2.1 v; have := h v hv; omega)
    omega
  obtain ⟨y,yx,hy⟩ := first
  refine ⟨y,yx,?_⟩
  by_contra! h
  have bound := two y yx bip hy (fun v vx vy => by
    have := m.2.2.1 v
    have := h v vx vy hy
    omega)
  omega

end Erdos64.EightNeighborApex
