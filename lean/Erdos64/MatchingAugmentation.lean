import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Set.Finite.Lemmas

namespace Erdos64.ShortCycleReductions
open SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] {K : SimpleGraph V}

/-- Each matching edge contributes exactly two covered vertices. -/
theorem matching_ncard_verts_eq_twice_card_edges (M : K.Subgraph) (h : M.IsMatching) :
    M.verts.ncard = 2 * Nat.card M.coe.edgeSet := by
  classical
  rw [Nat.card_eq_fintype_card, ← M.coe.edgeFinset_card, ← M.coe.sum_degrees_eq_twice_card_edges]
  calc
    M.verts.ncard = ∑ _ : M.verts, (1 : ℕ) := by simp [← Nat.card_eq_fintype_card]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro v _
      symm
      rw [Subgraph.coe_degree, Subgraph.degree_eq_one_iff_unique_adj]
      exact h v.property

private theorem degree_le_one (M : K.Subgraph) (h : M.IsMatching) (v : V) :
    Nat.card (M.spanningCoe.neighborSet v) ≤ 1 := by
  classical
  rw [Nat.card_eq_fintype_card, M.spanningCoe.card_neighborSet_eq_degree,
    ← M.spanningCoe.card_neighborFinset_eq_degree]
  apply Finset.card_le_one.mpr
  intro x hx y hy
  exact h.eq_of_adj_left ((M.spanningCoe.mem_neighborFinset v x).mp hx)
    ((M.spanningCoe.mem_neighborFinset v y).mp hy)

private theorem ncard_le_two_of_connected_union (M N : K.Subgraph) (hm : M.IsMatching)
    (hn : N.IsMatching) (conn : (M.spanningCoe ⊔ N.spanningCoe).Connected) :
    ((M.verts \ N.verts) ∪ (N.verts \ M.verts)).ncard ≤ 2 := by
  classical
  let D := M.spanningCoe ⊔ N.spanningCoe
  let S := (M.verts \ N.verts) ∪ (N.verts \ M.verts)
  letI : DecidableRel D.Adj := Classical.decRel _
  have cap (v : V) : D.degree v + (if v ∈ S then 1 else 0) ≤ 2 := by
    have union : D.neighborSet v = M.spanningCoe.neighborSet v ∪ N.spanningCoe.neighborSet v := by
      ext u
      rfl
    have boundM := degree_le_one M hm v
    have boundN := degree_le_one N hn v
    rw [← D.card_neighborSet_eq_degree,← Nat.card_eq_fintype_card,union]
    change (M.spanningCoe.neighborSet v ∪ N.spanningCoe.neighborSet v).ncard +
      (if v ∈ S then 1 else 0) ≤ 2
    by_cases hs : v ∈ S
    · rw [if_pos hs]
      rcases hs with h|h
      · have empty : N.spanningCoe.neighborSet v = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr fun u hu => h.2 (N.edge_vert hu)
        rw [empty,Set.union_empty]
        exact Nat.add_le_add_right boundM 1
      · have empty : M.spanningCoe.neighborSet v = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr fun u hu => h.2 (M.edge_vert hu)
        rw [empty,Set.empty_union]
        exact Nat.add_le_add_right boundN 1
    · rw [if_neg hs,add_zero]
      exact (Set.ncard_union_le _ _).trans (Nat.add_le_add boundM boundN)
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun v _ => cap v)
  rw [Finset.sum_add_distrib,D.sum_degrees_eq_twice_card_edges] at sum
  have cardS : (∑ v : V, if v ∈ S then (1 : ℕ) else 0) = S.ncard := by
    have eq : (Finset.univ.filter fun v => v ∈ S) = S.toFinset := by ext v; simp
    rw [Finset.sum_boole,eq,← Set.ncard_eq_toFinset_card']
    rfl
  rw [cardS] at sum
  simp only [edgeFinset_card,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,
    ← Nat.card_eq_fintype_card] at sum
  have size := conn.card_vert_le_card_edgeSet_add_one
  change Nat.card V ≤ Nat.card D.edgeSet + 1 at size
  change S.ncard ≤ 2
  omega

private theorem subset_of_larger_in_connected_union (M N : K.Subgraph)
    (hm : M.IsMatching) (hn : N.IsMatching)
    (conn : (M.spanningCoe ⊔ N.spanningCoe).Connected) (more : M.verts.ncard < N.verts.ncard) :
    M.verts ⊆ N.verts := by
  classical
  have cap := ncard_le_two_of_connected_union M N hm hn conn
  have d : Disjoint (M.verts \ N.verts) (N.verts \ M.verts) :=
    Set.disjoint_left.mpr fun _ a b => a.2 b.1
  rw [Set.ncard_union_eq d] at cap
  have a := Set.ncard_inter_add_ncard_diff_eq_ncard M.verts N.verts
  have b := Set.ncard_inter_add_ncard_diff_eq_ncard N.verts M.verts
  rw [Set.inter_comm] at b
  have evM : Even M.verts.ncard := by
    rw [Set.ncard_eq_toFinset_card']
    exact hm.even_card
  have evN : Even N.verts.ncard := by
    rw [Set.ncard_eq_toFinset_card']
    exact hn.even_card
  intro x hx
  by_contra off
  have one := (Set.ncard_pos (s := M.verts \ N.verts)).mpr ⟨x,hx,off⟩
  obtain ⟨p,hp⟩ := evM
  obtain ⟨q,hq⟩ := evN
  omega

private def restrictMatching (M : K.Subgraph) {D : SimpleGraph V} (sub : M.spanningCoe ≤ D)
    (C : D.ConnectedComponent) : C.toSimpleGraph.Subgraph where
  verts := {v | v.val ∈ M.verts}
  Adj v w := M.Adj v.val w.val
  adj_sub h := sub h
  edge_vert h := M.edge_vert h
  symm _ _ h := M.symm h

omit [Fintype V] in
private theorem restrictMatching_isMatching (M : K.Subgraph) (hm : M.IsMatching)
    {D : SimpleGraph V} (sub : M.spanningCoe ≤ D) (C : D.ConnectedComponent) :
    (restrictMatching M sub C).IsMatching := by
  intro v hv
  obtain ⟨w,edge,unique⟩ := hm (show v.val ∈ M.verts from hv)
  let partner : C := ⟨w,C.mem_supp_of_adj_mem_supp v.property (sub edge)⟩
  exact ⟨partner,edge,fun z hz => Subtype.ext (unique z.val hz)⟩

private theorem matching_union_component_with_more (M N : K.Subgraph)
    (more : M.verts.ncard < N.verts.ncard) :
    ∃ C : (M.spanningCoe ⊔ N.spanningCoe).ConnectedComponent,
      (restrictMatching M le_sup_left C).verts.ncard <
        (restrictMatching N le_sup_right C).verts.ncard := by
  classical
  let D := M.spanningCoe ⊔ N.spanningCoe
  letI : Fintype D.ConnectedComponent := Fintype.ofFinite _
  let part (R : K.Subgraph) (C : D.ConnectedComponent) :=
    R.verts.toFinset.filter (fun v => D.connectedComponentMk v = C)
  have parts (R : K.Subgraph) : (∑ C : D.ConnectedComponent, (part R C).card) = R.verts.ncard := by
    calc
      _ = (R.verts.toFinset.filter (fun v => D.connectedComponentMk v ∈
        (Finset.univ : Finset D.ConnectedComponent))).card :=
        Finset.sum_card_fiberwise_eq_card_filter R.verts.toFinset Finset.univ D.connectedComponentMk
      _ = _ := by simp [Set.ncard_eq_toFinset_card']
  obtain ⟨C,larger⟩ : ∃ C : D.ConnectedComponent, (part M C).card < (part N C).card := by
    by_contra! h
    have bound := Finset.sum_le_sum (s := Finset.univ) (fun C _ => h C)
    rw [parts,parts] at bound
    omega
  have sizes (R : K.Subgraph) (sub : R.spanningCoe ≤ D) :
      (restrictMatching R sub C).verts.ncard = (part R C).card := by
    rw [Set.ncard_eq_toFinset_card']
    apply Finset.card_bij (fun (v : C) _ => v.val)
    · intro v hv
      have mem : v ∈ (restrictMatching R sub C).verts := Set.mem_toFinset.mp hv
      exact Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr (show v.val ∈ R.verts from mem),
        (C.mem_supp_iff _).mp v.property⟩
    · exact fun _ _ _ _ h => Subtype.ext h
    · intro v hv
      obtain ⟨mem,comp⟩ := Finset.mem_filter.mp hv
      let x : C := ⟨v,(C.mem_supp_iff v).mpr comp⟩
      have xr : v ∈ R.verts := Set.mem_toFinset.mp mem
      exact ⟨x,Set.mem_toFinset.mpr (show x ∈ (restrictMatching R sub C).verts from xr),rfl⟩
  exact ⟨C, (sizes M le_sup_left).trans_lt (larger.trans_le (sizes N le_sup_right).symm.le)⟩

/-- If a larger matching exists, exchanging one connected component of
the union gives a larger matching without uncovering any matched vertex. -/
theorem matching_augment_cover (M N : K.Subgraph) (hm : M.IsMatching) (hn : N.IsMatching)
    (more : M.verts.ncard < N.verts.ncard) :
    ∃ P : K.Subgraph, P.IsMatching ∧ M.verts ⊆ P.verts ∧ M.verts.ncard < P.verts.ncard := by
  classical
  let D := M.spanningCoe ⊔ N.spanningCoe
  obtain ⟨C, localMore⟩ := matching_union_component_with_more M N more
  let X := restrictMatching M (D := D) le_sup_left C
  let Y := restrictMatching N (D := D) le_sup_right C
  change X.verts.ncard < Y.verts.ncard at localMore
  have connected : (X.spanningCoe ⊔ Y.spanningCoe).Connected := by
    have eq : X.spanningCoe ⊔ Y.spanningCoe = C.toSimpleGraph := by
      ext u v
      rfl
    rw [eq]
    exact C.connected_toSimpleGraph
  have covers := subset_of_larger_in_connected_union X Y
    (restrictMatching_isMatching M hm le_sup_left C)
    (restrictMatching_isMatching N hn le_sup_right C) connected localMore
  have extra : ∃ v : C, v.val ∈ N.verts ∧ v.val ∉ M.verts := by
    by_contra! no
    have cap : Y.verts.ncard ≤ X.verts.ncard := Set.ncard_le_ncard (fun v hv => no v hv)
    omega
  let P : K.Subgraph :=
    { verts := {v | if v ∈ C.supp then v ∈ N.verts else v ∈ M.verts}
      Adj := fun v w => if v ∈ C.supp then N.Adj v w else M.Adj v w
      adj_sub := by
        intro v w h
        split_ifs at h with ht
        · exact N.adj_sub h
        · exact M.adj_sub h
      edge_vert := by
        intro v w h
        change if v ∈ C.supp then v ∈ N.verts else v ∈ M.verts
        split_ifs at h ⊢ with ht
        · exact N.edge_vert h
        · exact M.edge_vert h
      symm := by
        intro v w h
        by_cases hv : v ∈ C.supp
        · have n : N.Adj v w := by simpa only [if_pos hv] using h
          have tree : D.Adj v w := Or.inr n
          have hw := (C.mem_supp_congr_adj tree).mp hv
          simpa only [if_pos hw] using N.symm n
        · have m : M.Adj v w := by simpa only [if_neg hv] using h
          have tree : D.Adj v w := Or.inl m
          have hw : w ∉ C.supp := fun h => hv ((C.mem_supp_congr_adj tree).mpr h)
          simpa only [if_neg hw] using M.symm m }
  have pm : P.IsMatching := by
    intro v hv
    change (if v ∈ C.supp then v ∈ N.verts else v ∈ M.verts) at hv
    change ∃! w, if v ∈ C.supp then N.Adj v w else M.Adj v w
    by_cases inside : v ∈ C.supp
    · simp only [if_pos inside] at hv ⊢
      exact hn hv
    · simp only [if_neg inside] at hv ⊢
      exact hm hv
  have sub : M.verts ⊆ P.verts := by
    intro v hv
    change if v ∈ C.supp then v ∈ N.verts else v ∈ M.verts
    by_cases inside : v ∈ C.supp
    · rw [if_pos inside]
      exact covers (show (⟨v,inside⟩ : C) ∈ X.verts from hv)
    · simpa only [if_neg inside] using hv
  obtain ⟨v,hv,notM⟩ := extra
  have inP : v.val ∈ P.verts := by
    change if v.val ∈ C.supp then v.val ∈ N.verts else v.val ∈ M.verts
    rw [if_pos (show v.val ∈ C.supp from v.property)]
    exact hv
  exact ⟨P,pm,sub,Set.ncard_lt_ncard (lt_of_le_not_ge sub (fun h => notM (h inP)))⟩

/-- Two vertices missed by the smaller matching are joined inside the union
of the two matchings. The union is alternating at every vertex. -/
theorem exists_alternating_path_of_larger_matching (M N : K.Subgraph)
    (hm : M.IsMatching) (hn : N.IsMatching) (more : M.verts.ncard < N.verts.ncard) :
    let D := M.spanningCoe ⊔ N.spanningCoe
    D.IsAlternating M.spanningCoe ∧
      ∃ (a b : V) (p : D.Walk a b), a ≠ b ∧ a ∉ M.verts ∧ b ∉ M.verts ∧ p.IsPath := by
  classical
  intro D
  constructor
  · intro v s t ne vs vt
    change M.Adj v s ↔ ¬ M.Adj v t
    constructor
    · exact fun hs ht ↦ ne (hm.eq_of_adj_left hs ht)
    · intro ht
      rcases vs with hs | hs
      · exact hs
      · rcases vt with hs' | hs'
        · exact (ht hs').elim
        · exact (ne (hn.eq_of_adj_left hs hs')).elim
  · obtain ⟨C, moreC⟩ := matching_union_component_with_more M N more
    let X := restrictMatching M (D := D) le_sup_left C
    let Y := restrictMatching N (D := D) le_sup_right C
    have hx := restrictMatching_isMatching M hm le_sup_left C
    have hy := restrictMatching_isMatching N hn le_sup_right C
    have connected : (X.spanningCoe ⊔ Y.spanningCoe).Connected := by
      have eq : X.spanningCoe ⊔ Y.spanningCoe = C.toSimpleGraph := by ext u v; rfl
      rw [eq]
      exact C.connected_toSimpleGraph
    have covers := subset_of_larger_in_connected_union X Y hx hy connected moreC
    have evX : Even X.verts.ncard := by rw [Set.ncard_eq_toFinset_card']; exact hx.even_card
    have evY : Even Y.verts.ncard := by rw [Set.ncard_eq_toFinset_card']; exact hy.even_card
    have split := Set.ncard_diff_add_ncard_of_subset covers
    change X.verts.ncard < Y.verts.ncard at moreC
    have two : 1 < (Y.verts \ X.verts).ncard := by
      obtain ⟨x, hx⟩ := evX
      obtain ⟨y, hy⟩ := evY
      omega
    obtain ⟨u, v, hu, hv, ne⟩ := (Set.one_lt_ncard_iff).mp two
    have reach := C.reachable_of_mem_supp u.property v.property
    obtain ⟨r⟩ := reach
    exact ⟨u.val, v.val, r.toPath.val, fun eq ↦ ne (Subtype.ext eq),
      hu.2, hv.2, r.toPath.property⟩

/-- A maximum matching can be chosen to cover every vertex covered by a
prescribed matching. Here maximum is measured by the number of covered vertices. -/
theorem exists_maximum_matching_cover (M : K.Subgraph) (hm : M.IsMatching) :
    ∃ P : K.Subgraph, P.IsMatching ∧ M.verts ⊆ P.verts ∧
      ∀ N : K.Subgraph, N.IsMatching → N.verts.ncard ≤ P.verts.ncard := by
  classical
  let S : Set K.Subgraph := {P | P.IsMatching ∧ M.verts ⊆ P.verts}
  obtain ⟨P,hP,maximal⟩ := Set.exists_max_image S (fun P => P.verts.ncard)
    (Set.toFinite S) (show S.Nonempty from ⟨M,hm,Set.Subset.rfl⟩)
  refine ⟨P,hP.1,hP.2,fun N hn => ?_⟩
  by_contra! h
  obtain ⟨Q,hQ,sub,more⟩ := matching_augment_cover P N hP.1 hn h
  exact (not_lt_of_ge (maximal Q ⟨hQ,hP.2.trans sub⟩)) more

omit [Fintype V] in
/-- A walk between different labeled sets contains a contiguous segment between
different sets with no labeled internal vertex. -/
theorem walk_exists_segment_between_distinct_labels {I : Type*} (label : V → Option I)
    {a b : V} (p : K.Walk a b) {i j : I} (ha : label a = some i)
    (hb : label b = some j) (ne : i ≠ j) :
    ∃ (x y : V) (r : K.Walk x y) (k l : I), r.IsSubwalk p ∧ k ≠ l ∧
      label x = some k ∧ label y = some l ∧
      ∀ z ∈ r.support, z ≠ x → z ≠ y → label z = none := by
  let Cross {a b : V} (p : K.Walk a b) : Prop :=
    ∃ (x y : V) (r : K.Walk x y) (k l : I), r.IsSubwalk p ∧ k ≠ l ∧
      label x = some k ∧ label y = some l ∧
      ∀ z ∈ r.support, z ≠ x → z ≠ y → label z = none
  have seek {u v : V} (q : K.Walk u v) (hv : label v = some j) :
      label u = some j ∨
      (label u = none ∧ ∃ (y : V) (r : K.Walk u y) (s : K.Walk y v),
        q = r.append s ∧ label y = some j ∧
        ∀ z ∈ r.support, z ≠ y → label z = none) ∨ Cross q := by
    induction q with
    | nil => exact Or.inl hv
    | @cons u t v e q ih =>
      have extend {y : V} (r : K.Walk t y) (s : K.Walk y v)
          (eq : q = r.append s) (hy : label y = some j)
          (clear : ∀ z ∈ r.support, z ≠ y → label z = none) :
          label u = some j ∨
          (label u = none ∧ ∃ (y : V) (r : K.Walk u y) (s : K.Walk y v),
            (Walk.cons e q) = r.append s ∧ label y = some j ∧
            ∀ z ∈ r.support, z ≠ y → label z = none) ∨ Cross (.cons e q) := by
        have joined : Walk.cons e q = (r.cons e).append s := by rw [eq]; rfl
        cases hu : label u with
        | none =>
          refine Or.inr (Or.inl ⟨rfl, y, r.cons e, s, joined, hy, ?_⟩)
          intro z hz nz
          rcases List.mem_cons.mp hz with rfl | hz
          · exact hu
          · exact clear z hz nz
        | some k =>
          by_cases same : k = j
          · exact Or.inl (congrArg some same)
          · refine Or.inr (Or.inr ⟨u, y, r.cons e, k, j,
              ⟨.nil, s, by simpa using joined⟩, same, hu, hy, ?_⟩)
            intro z hz nx ny
            exact clear z ((List.mem_cons.mp hz).resolve_left nx) ny
      rcases ih hv with ht | ⟨_, y, r, s, eq, hy, clear⟩ | ⟨x, y, r, k, l, sub, h⟩
      · exact extend .nil q rfl ht (by simp)
      · exact extend r s eq hy clear
      · exact Or.inr (Or.inr ⟨x, y, r, k, l, sub.cons e, h⟩)
  rcases seek p hb with h | ⟨h, _⟩ | h
  · exact (ne (Option.some.inj (ha.symm.trans h))).elim
  · rw [ha] at h
    contradiction
  · exact h

omit [Fintype V] in
/-- A nonempty alternating path with both end edges outside the matching
has odd length, and each interior vertex has a matching partner on the path. -/
theorem alternating_path_odd_and_internal_partners {L : SimpleGraph V}
    (alt : K.IsAlternating L) {a b : V} (p : K.Walk a b) (path : p.IsPath)
    (ne : a ≠ b)
    (first : ¬ L.Adj a (p.getVert 1))
    (last : ¬ L.Adj (p.getVert (p.length - 1)) b) :
    Odd p.length ∧
      ∀ z ∈ p.support, z ≠ a → z ≠ b → ∃ y ∈ p.support, L.Adj z y := by
  have positive : 0 < p.length := Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne ne)
  have flip (k : ℕ) (hk : k + 1 < p.length) :
      L.Adj (p.getVert k) (p.getVert (k + 1)) ↔
        ¬ L.Adj (p.getVert (k + 1)) (p.getVert (k + 2)) := by
    have distinct : p.getVert k ≠ p.getVert (k + 2) := by
      intro eq
      have same := path.getVert_injOn (show k ≤ p.length by omega)
        (show k + 2 ≤ p.length by omega) eq
      omega
    rw [L.adj_comm (p.getVert k)]
    exact alt distinct (p.adj_getVert_succ (show k < p.length by omega)).symm
      (p.adj_getVert_succ hk)
  have parity (k : ℕ) (hk : k < p.length) :
      L.Adj (p.getVert k) (p.getVert (k + 1)) ↔ Odd k := by
    induction k with
    | zero => simpa [Nat.odd_iff] using first
    | succ k ih =>
      have h := flip k hk
      have h₁ := ih (by omega)
      rw [Nat.odd_iff] at h₁ ⊢
      constructor <;> intro e
      · have no : ¬ L.Adj (p.getVert k) (p.getVert (k + 1)) := fun edge ↦ h.mp edge e
        have n : k % 2 ≠ 1 := fun odd ↦ no (h₁.mpr odd)
        omega
      · have no : ¬ L.Adj (p.getVert k) (p.getVert (k + 1)) := fun edge ↦ by
          have odd := h₁.mp edge
          omega
        by_contra off
        exact no (h.mpr off)
  constructor
  · have endEq : p.length - 1 + 1 = p.length := by omega
    have h := parity (p.length - 1) (by omega)
    rw [endEq, p.getVert_length, Nat.odd_iff] at h
    have no : (p.length - 1) % 2 ≠ 1 := fun odd ↦ last (h.mpr odd)
    rw [Nat.odd_iff]
    omega
  · intro z hz hna hnb
    obtain ⟨k, rfl, hk⟩ := Walk.mem_support_iff_exists_getVert.mp hz
    have kpos : 0 < k := by
      by_contra! h
      exact hna (by simp [show k = 0 by omega])
    have klt : k < p.length := by
      by_contra! h
      exact hnb (by rw [show k = p.length by omega, p.getVert_length])
    by_cases on : L.Adj (p.getVert k) (p.getVert (k + 1))
    · exact ⟨_, p.getVert_mem_support _, on⟩
    · have f := flip (k - 1) (by omega)
      rw [show k - 1 + 1 = k by omega, show k - 1 + 2 = k + 1 by omega] at f
      exact ⟨_, p.getVert_mem_support _, (f.mpr on).symm⟩

end Erdos64.ShortCycleReductions
