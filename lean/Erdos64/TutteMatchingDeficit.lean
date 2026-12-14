import Erdos64.TwoFactorMatching
import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Combinatorics.SimpleGraph.Bipartite

namespace Erdos64.ShortCycleReductions
open SimpleGraph
open scoped Classical

variable {V : Type*} {K : SimpleGraph V}

private abbrev afterDeleting (K : SimpleGraph V) (D : Set V) :=
  ((⊤ : K.Subgraph).deleteVerts D).coe

/-- Number of odd-order components after deleting `D`, minus the number of
deleted vertices. The difference is signed. -/
noncomputable def tutteDeficit (K : SimpleGraph V) (D : Set V) : ℤ :=
  (afterDeleting K D).oddComponents.ncard - (D.ncard : ℤ)

private def addUniversal (K : SimpleGraph V) (d : ℕ) : SimpleGraph (V ⊕ Fin d) where
  Adj
    | .inl v, .inl w => K.Adj v w
    | v, w => v ≠ w
  symm := by rintro (v | i) (w | j) h <;> exact h.symm
  loopless := by rintro (v | i) h; exact K.loopless v h; exact h rfl

private theorem deleted_card [Finite V] (K : SimpleGraph V) (D : Set V) :
    Nat.card ((⊤ : K.Subgraph).deleteVerts D).verts + D.ncard = Nat.card V := by
  rw [Subgraph.deleteVerts_verts, Subgraph.verts_top, ← Set.compl_eq_univ_diff]
  exact (Nat.add_comm _ _).trans (Set.ncard_add_ncard_compl D)

private theorem odd_components_iso {A B : Type*} {F : SimpleGraph A} {H : SimpleGraph B}
    (e : F ≃g H) : F.oddComponents.ncard = H.oddComponents.ncard := by
  apply Nat.card_congr
  refine Equiv.subtypeEquiv e.connectedComponentEquiv fun c ↦ ?_
  change Odd c.supp.ncard ↔ Odd (e.connectedComponentEquiv c).supp.ncard
  rw [show c.supp.ncard = (e.connectedComponentEquiv c).supp.ncard from
    Nat.card_congr (c.isoEquivSupp e)]

private theorem delete_all_new [Finite V] (K : SimpleGraph V) {d : ℕ}
    (S : Set (V ⊕ Fin d)) (all : ∀ i, Sum.inr i ∈ S) :
    let D : Set V := Sum.inl ⁻¹' S
    (afterDeleting (addUniversal K d) S).oddComponents.ncard =
      (afterDeleting K D).oddComponents.ncard ∧ S.ncard = D.ncard + d := by
  intro D
  let L := (⊤ : (addUniversal K d).Subgraph).deleteVerts S
  let R := (⊤ : K.Subgraph).deleteVerts D
  have left (v : V) : Sum.inl v ∈ L.verts ↔ v ∈ R.verts := by
    simp [L, R, D, Subgraph.verts_top]
  have right (i : Fin d) : Sum.inr i ∉ L.verts := by
    simp [L, Subgraph.verts_top, all]
  let f : R.verts → L.verts := fun v ↦ ⟨.inl v.val, (left v.val).mpr v.property⟩
  have bij : Function.Bijective f := by
    constructor
    · intro u v h
      exact Subtype.ext (Sum.inl.inj (congrArg Subtype.val h))
    · rintro ⟨v | i, hv⟩
      · exact ⟨⟨v, (left v).mp hv⟩, rfl⟩
      · exact (right i hv).elim
  let iso : R.coe ≃g L.coe :=
    { toEquiv := Equiv.ofBijective f bij
      map_rel_iff' := by
        intro u v
        change L.Adj (.inl u.val) (.inl v.val) ↔ R.Adj u.val v.val
        simp only [L, R, Subgraph.deleteVerts_adj, Subgraph.top_adj, Subgraph.verts_top,
          Set.mem_univ, true_and]
        rfl }
  refine ⟨(odd_components_iso iso).symm, ?_⟩
  let e : S ≃ D ⊕ Fin d :=
    { toFun := fun ⟨x, hx⟩ ↦ match x with
        | .inl v => .inl ⟨v, hx⟩
        | .inr i => .inr i
      invFun := fun x ↦ match x with
        | .inl v => ⟨.inl v.val, v.property⟩
        | .inr i => ⟨.inr i, all i⟩
      left_inv := by rintro ⟨v | i, h⟩ <;> rfl
      right_inv := by rintro (v | i) <;> rfl }
  exact (Nat.card_congr e).trans (by rw [Nat.card_sum, Nat.card_fin]; rfl)

private theorem delete_keeps_new_connected (K : SimpleGraph V) {d : ℕ}
    (S : Set (V ⊕ Fin d)) (i : Fin d) (hi : Sum.inr i ∉ S) :
    (afterDeleting (addUniversal K d) S).Connected := by
  let L := (⊤ : (addUniversal K d).Subgraph).deleteVerts S
  have keep (v : L.verts) : v.val ∉ S := v.property.2
  let a : L.verts := ⟨.inr i, by
    rw [Subgraph.deleteVerts_verts, Subgraph.verts_top]
    exact ⟨Set.mem_univ _, hi⟩⟩
  have reach (v : L.verts) : L.coe.Reachable v a := by
    by_cases eq : v = a
    · subst v
      exact Reachable.refl _
    · apply Adj.reachable
      change L.Adj v.val (.inr i)
      apply Subgraph.deleteVerts_adj.mpr
      refine ⟨Set.mem_univ _, keep v, Set.mem_univ _, hi, Subgraph.top_adj.mpr ?_⟩
      have ne : v.val ≠ Sum.inr i := fun h ↦ eq (Subtype.ext h)
      rcases v with ⟨v | j, hv⟩ <;> exact ne
  rw [connected_iff_exists_forall_reachable]
  exact ⟨a, fun v ↦ (reach v).symm⟩

private theorem addUniversal_perfect_of_matching [Fintype V] (M : K.Subgraph) (hm : M.IsMatching) :
    ∃ P : (addUniversal K M.vertsᶜ.ncard).Subgraph, P.IsPerfectMatching := by
  classical
  let d := M.vertsᶜ.ncard
  let e : Fin d ≃ ↥(M.vertsᶜ) := (Fintype.equivFinOfCardEq
    (Nat.card_eq_fintype_card (α := ↥(M.vertsᶜ))).symm).symm
  let R : (V ⊕ Fin d) → (V ⊕ Fin d) → Prop
    | .inl v, .inl w => M.Adj v w
    | .inl v, .inr i | .inr i, .inl v => (e i).val = v
    | .inr _, .inr _ => False
  let P : (addUniversal K d).Subgraph :=
    { verts := Set.univ
      Adj := R
      adj_sub := by
        rintro (v | i) (w | j) h
        · exact M.adj_sub h
        · exact Sum.inl_ne_inr
        · exact Sum.inr_ne_inl
        · exact h.elim
      edge_vert := fun _ ↦ Set.mem_univ _
      symm := by
        rintro (v | i) (w | j) h
        · exact M.symm h
        all_goals exact h }
  refine ⟨P, Subgraph.isPerfectMatching_iff.mpr ?_⟩
  rintro (v | i)
  · by_cases hv : v ∈ M.verts
    · obtain ⟨w, hw, unique⟩ := hm hv
      refine ⟨.inl w, hw, ?_⟩
      rintro (u | j) h
      · exact congrArg Sum.inl (unique u h)
      · exact ((e j).property (show (e j).val ∈ M.verts from (show (e j).val = v from h).symm ▸ hv)).elim
    · let x : ↥(M.vertsᶜ) := ⟨v, hv⟩
      refine ⟨.inr (e.symm x), congrArg Subtype.val (e.apply_symm_apply x), ?_⟩
      rintro (u | j) h
      · exact (hv (M.edge_vert h)).elim
      · have eq : e j = x := Subtype.ext h
        exact congrArg Sum.inr ((e.apply_eq_iff_eq_symm_apply).mp eq)
  · refine ⟨.inl (e i).val, rfl, ?_⟩
    rintro (v | j) h
    · exact congrArg Sum.inl (Eq.symm h)
    · exact h.elim

private theorem matching_of_addUniversal_perfect [Finite V] {d : ℕ}
    (P : (addUniversal K d).Subgraph) (hp : P.IsPerfectMatching) :
    ∃ M : K.Subgraph, M.IsMatching ∧ M.vertsᶜ.ncard ≤ d := by
  classical
  let R (v w : V) := P.Adj (.inl v) (.inl w)
  let M : K.Subgraph :=
    { verts := {v | ∃ w, R v w}
      Adj := R
      adj_sub := fun h ↦ P.adj_sub h
      edge_vert := fun h ↦ ⟨_, h⟩
      symm := fun _ _ h ↦ P.symm h }
  have hm : M.IsMatching := by
    intro v hv
    obtain ⟨w, hw⟩ := hv
    exact ⟨w, hw, fun u hu ↦ Sum.inl.inj (hp.1.eq_of_adj_left hu hw)⟩
  have partner (v : ↥(M.vertsᶜ)) : ∃ i : Fin d, P.Adj (.inl v.val) (.inr i) := by
    obtain ⟨w, h, _⟩ := Subgraph.isPerfectMatching_iff.mp hp (.inl v.val)
    rcases w with (u | i)
    · exact (v.property ⟨u, h⟩).elim
    · exact ⟨i, h⟩
  choose f hf using partner
  have inj : Function.Injective f := by
    intro u v h
    exact Subtype.ext (Sum.inl.inj (hp.1.eq_of_adj_right (hf u) (h.symm ▸ hf v)))
  exact ⟨M, hm, (Nat.card_le_card_of_injective f inj).trans_eq (Nat.card_fin d)⟩

private theorem tutteDeficit_le_unmatched [Fintype V] (M : K.Subgraph) (hm : M.IsMatching)
    (D : Set V) : tutteDeficit K D ≤ (M.vertsᶜ.ncard : ℤ) := by
  let d := M.vertsᶜ.ncard
  let S : Set (V ⊕ Fin d) := {x | match x with
    | .inl v => v ∈ D
    | .inr _ => True}
  obtain ⟨P, perfect⟩ := addUniversal_perfect_of_matching M hm
  have bound := tutte.mp ⟨P, perfect⟩ S
  change ¬ S.ncard < (afterDeleting (addUniversal K d) S).oddComponents.ncard at bound
  have ⟨odd, size⟩ := delete_all_new K S (fun _ ↦ trivial)
  change (afterDeleting (addUniversal K d) S).oddComponents.ncard =
      (afterDeleting K D).oddComponents.ncard at odd
  change S.ncard = D.ncard + d at size
  rw [odd, size] at bound
  unfold tutteDeficit
  omega

/-- Tutte–Berge deficiency formula: for any maximum matching, the number of
unmatched vertices is the greatest signed deficiency over all deletion sets. -/
theorem maximum_matching_unmatched_eq_max_tutteDeficit [Fintype V]
    (M : K.Subgraph) (hm : M.IsMatching)
    (maximum : ∀ N : K.Subgraph, N.IsMatching → Nat.card N.coe.edgeSet ≤ Nat.card M.coe.edgeSet) :
    IsGreatest (Set.range (tutteDeficit K)) (M.vertsᶜ.ncard : ℤ) := by
  classical
  obtain ⟨D, _, maxD⟩ := Set.exists_max_image (Set.univ : Set (Set V)) (tutteDeficit K)
    (Set.toFinite _) Set.univ_nonempty
  have best (T : Set V) : tutteDeficit K T ≤ tutteDeficit K D := maxD T (Set.mem_univ _)
  have zero : 0 ≤ tutteDeficit K D := by
    have h := best ∅
    unfold tutteDeficit at h ⊢
    rw [Set.ncard_empty] at h
    omega
  let d := (tutteDeficit K D).toNat
  have castD : (d : ℤ) = tutteDeficit K D := Int.toNat_of_nonneg zero
  have evenOrder : ¬ Odd (Nat.card (V ⊕ Fin d)) := by
    have parity := odd_ncard_oddComponents (afterDeleting K D)
    change Odd (afterDeleting K D).oddComponents.ncard ↔
      Odd (Nat.card ((⊤ : K.Subgraph).deleteVerts D).verts) at parity
    have card := deleted_card K D
    simp only [Nat.odd_iff] at parity
    rw [Nat.card_sum, Nat.card_fin, Nat.odd_iff]
    unfold tutteDeficit at castD
    omega
  have perfect : ∃ P : (addUniversal K d).Subgraph, P.IsPerfectMatching := by
    apply tutte.mpr
    intro S
    change ¬ S.ncard < (afterDeleting (addUniversal K d) S).oddComponents.ncard
    by_cases all : ∀ i, Sum.inr i ∈ S
    · obtain ⟨odd, size⟩ := delete_all_new K S all
      rw [odd, size]
      have upper := best (Sum.inl ⁻¹' S)
      rw [← castD] at upper
      unfold tutteDeficit at upper
      omega
    · push_neg at all
      obtain ⟨i, hi⟩ := all
      let L := afterDeleting (addUniversal K d) S
      have conn : L.Connected := delete_keeps_new_connected K S i hi
      letI : Subsingleton L.ConnectedComponent := conn.preconnected.subsingleton_connectedComponent
      have bound : L.oddComponents.ncard ≤ 1 :=
        (Set.ncard_le_one (Set.toFinite _)).mpr fun a _ b _ ↦ Subsingleton.elim a b
      change ¬ S.ncard < L.oddComponents.ncard
      by_cases empty : S.ncard = 0
      · have order := deleted_card (addUniversal K d) S
        have same : Nat.card ((⊤ : (addUniversal K d).Subgraph).deleteVerts S).verts =
            Nat.card (V ⊕ Fin d) := by omega
        have notOdd : ¬ Odd L.oddComponents.ncard := fun h ↦
          evenOrder (same ▸ (odd_ncard_oddComponents L).mp h)
        rw [Nat.odd_iff] at notOdd
        omega
      · omega
  obtain ⟨P, hp⟩ := perfect
  obtain ⟨N, hn, few⟩ := matching_of_addUniversal_perfect P hp
  have verts : N.verts.ncard ≤ M.verts.ncard := by
    rw [matching_ncard_verts_eq_twice_card_edges N hn, matching_ncard_verts_eq_twice_card_edges M hm]
    have := maximum N hn
    omega
  have countN := Set.ncard_add_ncard_compl N.verts
  have countM := Set.ncard_add_ncard_compl M.verts
  have upper : (M.vertsᶜ.ncard : ℤ) ≤ tutteDeficit K D := by omega
  have eq := (tutteDeficit_le_unmatched M hm D).antisymm upper
  exact ⟨⟨D, eq⟩, by rintro _ ⟨T, rfl⟩; exact tutteDeficit_le_unmatched M hm T⟩

/-- The maximum matching deficit of the port–filler graph equals the attained
maximum of the signed Tutte deficiencies of its vertex deletion sets. -/
theorem factorMatching_maximum_unmatched_eq_max_tutteDeficit [Fintype V]
    (G : SimpleGraph V) (M : (factorMatchingGraph G).Subgraph) (hm : M.IsMatching)
    (maximum : ∀ N : (factorMatchingGraph G).Subgraph, N.IsMatching →
      Nat.card N.coe.edgeSet ≤ Nat.card M.coe.edgeSet) :
    IsGreatest (Set.range (tutteDeficit (factorMatchingGraph G)))
      (Nat.card {z : FactorMatchingVertex G // z ∉ M.verts} : ℤ) := by
  letI : Fintype (FactorMatchingVertex G) := Fintype.ofFinite _
  exact maximum_matching_unmatched_eq_max_tutteDeficit M hm maximum

/-- Among the deletion sets attaining the maximum matching deficiency, one
can choose a set of maximum cardinality. -/
theorem exists_largest_tutte_barrier [Fintype V] (M : K.Subgraph) (hm : M.IsMatching)
    (maximum : ∀ N : K.Subgraph, N.IsMatching → Nat.card N.coe.edgeSet ≤ Nat.card M.coe.edgeSet) :
    ∃ D : Set V, tutteDeficit K D = (M.vertsᶜ.ncard : ℤ) ∧
      (∀ T, tutteDeficit K T ≤ tutteDeficit K D) ∧
      ∀ T, tutteDeficit K T = tutteDeficit K D → T.ncard ≤ D.ncard := by
  have best := maximum_matching_unmatched_eq_max_tutteDeficit M hm maximum
  let S : Set (Set V) := {D | tutteDeficit K D = (M.vertsᶜ.ncard : ℤ)}
  obtain ⟨D, hD, largest⟩ := Set.exists_max_image S Set.ncard (Set.toFinite _) best.1
  exact ⟨D, hD, fun T ↦ hD ▸ best.2 ⟨T, rfl⟩,
    fun T h ↦ largest T (h.trans hD)⟩

private theorem odd_count_after_deleting_color_class [Finite V] {H : SimpleGraph V}
    (C : H.ConnectedComponent) (oddC : Odd C.supp.ncard) (S T : Set C)
    (color : C.toSimpleGraph.IsBipartiteWith S T) :
    let U : Set V := Subtype.val '' S
    H.oddComponents.ncard + T.ncard ≤ (H.induce Uᶜ).oddComponents.ncard + 1 := by
  classical
  intro U
  let R := H.induce Uᶜ
  let incl : R →g H := ⟨Subtype.val, id⟩
  let Old := H.oddComponents \ {C}
  have keep {E : H.ConnectedComponent} (ne : E ≠ C) (x : E) : x.val ∉ U := by
    rintro ⟨y, _, eq⟩
    exact ne (ConnectedComponent.eq_of_common_vertex x.property (eq ▸ y.property))
  let liftOld (E : Old) : E.val.toSimpleGraph →g R :=
    ⟨fun x ↦ ⟨x.val, keep E.property.2 x⟩, id⟩
  choose rep repMem using fun E : Old ↦ E.val.nonempty_supp
  let root (E : Old) : ↥(Uᶜ) := liftOld E ⟨rep E, repMem E⟩
  let oldComp (E : Old) := R.connectedComponentMk (root E)
  have oldMap (E : Old) : (oldComp E).map incl = E.val :=
    (E.val.mem_supp_iff _).mp (repMem E)
  have sameSupport (E : Old) (x : ↥(Uᶜ)) :
      x ∈ (oldComp E).supp ↔ x.val ∈ E.val.supp := by
    constructor
    · intro hx
      apply (E.val.mem_supp_iff _).mpr
      exact (congrArg (fun F : R.ConnectedComponent ↦ F.map incl)
        (((oldComp E).mem_supp_iff x).mp hx)).trans (oldMap E)
    · intro hx
      apply (oldComp E).mem_supp_iff x |>.mpr
      apply ConnectedComponent.sound
      have path := E.val.reachable_toSimpleGraph hx (repMem E)
      exact path.map (liftOld E)
  have oldOdd (E : Old) : oldComp E ∈ R.oddComponents := by
    have card : (oldComp E).supp.ncard = E.val.supp.ncard := by
      apply Nat.card_congr
      exact
        { toFun := fun x ↦ ⟨x.val.val, (sameSupport E x.val).mp x.property⟩
          invFun := fun x ↦ ⟨⟨x.val, keep E.property.2 x⟩, (sameSupport E _).mpr x.property⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    change Odd (oldComp E).supp.ncard
    rw [card]
    exact E.property.1
  let largeVertex (t : T) : ↥(Uᶜ) :=
    ⟨t.val.val, by
      rintro ⟨y, hy, eq⟩
      exact Set.disjoint_left.mp color.disjoint (Subtype.ext eq ▸ hy) t.property⟩
  have isolated (t : T) (x : ↥(Uᶜ)) : ¬ R.Adj (largeVertex t) x := by
    intro e
    have hx := C.mem_supp_of_adj_mem_supp t.val.property (show H.Adj t.val.val x.val from e)
    have hS := color.symm.mem_of_mem_adj t.property
      (show C.toSimpleGraph.Adj t.val ⟨x.val, hx⟩ from e)
    exact x.property ⟨⟨x.val, hx⟩, hS, rfl⟩
  have single (t : T) : (R.connectedComponentMk (largeVertex t)).supp = {largeVertex t} := by
    ext x
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, Set.mem_singleton_iff]
    constructor
    · intro h
      obtain ⟨p⟩ := h.symm
      cases p with
      | nil => rfl
      | cons e _ => exact (isolated t _ e).elim
    · rintro rfl
      exact Reachable.refl _
  let f : Old ⊕ T → R.oddComponents
    | .inl E => ⟨oldComp E, oldOdd E⟩
    | .inr t => ⟨R.connectedComponentMk (largeVertex t), by
        change Odd (R.connectedComponentMk (largeVertex t)).supp.ncard
        rw [single, Set.ncard_singleton]
        decide⟩
  have onC (t : T) : (R.connectedComponentMk (largeVertex t)).map incl = C :=
    (C.mem_supp_iff _).mp t.val.property
  have apart (E : Old) (t : T) : f (.inl E) ≠ f (.inr t) := by
    intro e
    have h := congrArg (fun x : R.oddComponents ↦ x.val.map incl) e
    change (oldComp E).map incl = (R.connectedComponentMk (largeVertex t)).map incl at h
    rw [oldMap, onC] at h
    exact E.property.2 h
  have inj : Function.Injective f := by
    rintro (E | t) (F | u) e
    · have same := congrArg (fun x : R.oddComponents ↦ x.val.map incl) e
      change (oldComp E).map incl = (oldComp F).map incl at same
      rw [oldMap, oldMap] at same
      exact congrArg Sum.inl (Subtype.ext same)
    · exact (apart E u e).elim
    · exact (apart F t e.symm).elim
    · have same := congrArg (fun x : R.oddComponents ↦ x.val.supp) e
      change (R.connectedComponentMk (largeVertex t)).supp =
        (R.connectedComponentMk (largeVertex u)).supp at same
      rw [single, single] at same
      have eq := Set.singleton_injective same
      exact congrArg Sum.inr (Subtype.ext (Subtype.ext
        (congrArg (fun x : ↥(Uᶜ) ↦ x.val) eq)))
  have count := Nat.card_le_card_of_injective f inj
  rw [Nat.card_sum] at count
  have split := Set.ncard_diff_singleton_add_one
    (s := H.oddComponents) (a := C) (show C ∈ H.oddComponents from oddC)
  change Old.ncard + 1 = H.oddComponents.ncard at split
  change Old.ncard + T.ncard ≤ R.oddComponents.ncard at count
  change H.oddComponents.ncard + T.ncard ≤ R.oddComponents.ncard + 1
  omega

private theorem delete_union_image (K : SimpleGraph V) (D : Set V)
    (U : Set ((⊤ : K.Subgraph).deleteVerts D).verts) :
    (afterDeleting K (D ∪ Subtype.val '' U)).oddComponents.ncard =
      ((afterDeleting K D).induce Uᶜ).oddComponents.ncard := by
  let D' := D ∪ Subtype.val '' U
  let R := ((⊤ : K.Subgraph).deleteVerts D).verts
  let R' := ((⊤ : K.Subgraph).deleteVerts D').verts
  have keep (x : R') : x.val ∉ D' := x.property.2
  let e : R' ≃ ↥(Uᶜ) :=
    { toFun := fun x ↦ ⟨⟨x.val, Set.mem_univ _, fun h ↦ keep x (.inl h)⟩,
        fun h ↦ keep x (.inr ⟨_, h, rfl⟩)⟩
      invFun := fun x ↦ ⟨x.val.val, Set.mem_univ _, by
        rintro (h | ⟨y, hy, eq⟩)
        · exact x.val.property.2 h
        · exact x.property (Subtype.ext eq ▸ hy)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let iso : afterDeleting K D' ≃g (afterDeleting K D).induce Uᶜ :=
    { toEquiv := e
      map_rel_iff' := by
        intro x y
        constructor
        · intro h
          exact ⟨x.property, y.property, h.2.2⟩
        · intro h
          exact ⟨(e x).val.property, (e y).val.property, h.2.2⟩ }
  exact odd_components_iso iso

/-- A deletion set that maximizes Tutte deficiency, and then its cardinality,
has no bipartite, nonsingleton odd component in the remaining graph. -/
theorem largest_tutte_barrier_odd_component_not_bipartite [Finite V]
    (D : Set V) (best : ∀ T, tutteDeficit K T ≤ tutteDeficit K D)
    (largest : ∀ T, tutteDeficit K T = tutteDeficit K D → T.ncard ≤ D.ncard)
    (C : ((⊤ : K.Subgraph).deleteVerts D).coe.ConnectedComponent)
    (oddC : Odd C.supp.ncard) (large : 1 < C.supp.ncard) :
    ¬ C.toSimpleGraph.IsBipartite := by
  classical
  let H := afterDeleting K D
  intro bipartite
  obtain ⟨A, B, color⟩ := bipartite.exists_isBipartiteWith
  obtain ⟨S, T, colored, order⟩ : ∃ S T : Set C,
      C.toSimpleGraph.IsBipartiteWith S T ∧ S.ncard ≤ T.ncard := by
    rcases le_total A.ncard B.ncard with ab | ba
    · exact ⟨A, B, color, ab⟩
    · exact ⟨B, A, color.symm, ba⟩
  letI : Fintype C := Fintype.ofFinite _
  have cardC : 1 < Fintype.card C := by rwa [← Nat.card_eq_fintype_card]
  have hasNeighbor (x : C) : ∃ y, C.toSimpleGraph.Adj x y := by
    obtain ⟨z, ne⟩ := Fintype.exists_ne_of_one_lt_card cardC x
    obtain ⟨p⟩ := C.connected_toSimpleGraph x z
    cases p with
    | nil => exact (ne rfl).elim
    | cons e _ => exact ⟨_, e⟩
  have cover : S ∪ T = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨y, edge⟩ := hasNeighbor x
    exact (colored.mem_of_adj edge).elim (fun h ↦ .inl h.1) (fun h ↦ .inr h.1)
  have split := Set.ncard_union_eq colored.disjoint
  rw [cover, Set.ncard_univ] at split
  change C.supp.ncard = S.ncard + T.ncard at split
  rw [Nat.odd_iff] at oddC
  have more : S.ncard + 1 ≤ T.ncard := by omega
  have sPos : 0 < S.ncard := by
    obtain ⟨x, hx⟩ := (Set.ncard_pos (Set.toFinite T)).mp (by omega : 0 < T.ncard)
    obtain ⟨y, edge⟩ := hasNeighbor x
    exact (Set.ncard_pos (Set.toFinite S)).mpr ⟨y, colored.symm.mem_of_mem_adj hx edge⟩
  let U : Set ((⊤ : K.Subgraph).deleteVerts D).verts := Subtype.val '' S
  let D' := D ∪ Subtype.val '' U
  have countU : U.ncard = S.ncard := Set.ncard_image_of_injective _ Subtype.val_injective
  have dis : Disjoint D (Subtype.val '' U) := by
    apply Set.disjoint_left.mpr
    rintro _ hx ⟨y, _, rfl⟩
    exact y.property.2 hx
  have size : D'.ncard = D.ncard + S.ncard := by
    exact (Set.ncard_union_eq dis).trans (by
      rw [Set.ncard_image_of_injective _ Subtype.val_injective, countU])
  have count := odd_count_after_deleting_color_class C (Nat.odd_iff.mpr oddC) S T colored
  change H.oddComponents.ncard + T.ncard ≤ (H.induce Uᶜ).oddComponents.ncard + 1 at count
  rw [← delete_union_image K D U] at count
  change H.oddComponents.ncard + T.ncard ≤ (afterDeleting K D').oddComponents.ncard + 1 at count
  have notLess : tutteDeficit K D ≤ tutteDeficit K D' := by
    unfold tutteDeficit
    rw [size]
    change (H.oddComponents.ncard : ℤ) - _ ≤ _
    omega
  have tooLarge := largest D' ((best D').antisymm notLess)
  omega

end Erdos64.ShortCycleReductions
