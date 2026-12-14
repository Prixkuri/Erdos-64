import Erdos64.SchurSingularity
import Erdos64.SchurSquareMatching

namespace Erdos64.EightNeighborApex
open SimpleGraph ShortCycleReductions
open scoped Classical

/-- Number the cycle first, then use each remaining column to index its
unique matching row. -/
theorem cycle_matching_indices {R C : Type*} [Fintype R] [Fintype C] {n : ℕ} [NeZero n]
    (E : R → C → Prop) (agree : WeightAgreement E)
    (rowPositive : ∀ r, (Finset.univ.filter (E r)).Nonempty)
    (rowWidth : ∀ r, (Finset.univ.filter (E r)).card = 1 ∨
      (Finset.univ.filter (E r)).card = 2)
    (row : Fin n ↪ R) (col : Fin n ↪ C)
    (entries : ∀ i a, E a (col i) ↔ a = row i ∨ a = row (i+1))
    (outside : ∀ d, d ∉ Set.range col → (Finset.univ.filter fun a => E a d).card = 1) :
    let M := {d : C // d ∉ Set.range col}
    ∃ (idx : Fin n ⊕ M ≃ R) (cols : Fin n ⊕ M ≃ C),
      (∀ i a, E a (cols (.inl i)) ↔ a = idx (.inl i) ∨ a = idx (.inl (i+1))) ∧
      (∀ d a, E a (cols (.inr d)) ↔ a = idx (.inr d)) := by
  classical
  intro M
  have port (d : M) : ∃ a, ∀ r, E r d.val ↔ r = a := by
    obtain ⟨a,eq⟩ := Finset.card_eq_one.mp (outside d.val d.property)
    exact ⟨a,fun r => by simpa using Finset.ext_iff.mp eq r⟩
  choose mate singleton using port
  have mateHit (d : M) : E (mate d) d.val := (singleton d _).mpr rfl
  have mateRow (d : M) : (Finset.univ.filter (E (mate d))).card = 1 :=
    (rowWidth _).resolve_right (fun h => by
      have two := (agree _ _ (mateHit d)).mp h
      have one := outside d.val d.property
      omega)
  have mateOnly (d : M) (j : C) (h : E (mate d) j) : j = d.val :=
    Finset.card_le_one.mp (mateRow d).le
      j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
      d.val (Finset.mem_filter.mpr ⟨Finset.mem_univ _,mateHit d⟩)
  have off (i : Fin n) (d : M) : row i ≠ mate d := by
    intro eq
    have h : E (mate d) (col i) := eq ▸ (entries i _).mpr (Or.inl rfl)
    exact d.property ⟨i,mateOnly d (col i) h⟩
  let rf := Sum.elim row mate
  let cf := Sum.elim col (fun d : M => d.val)
  have bijR : Function.Bijective rf := by
    constructor
    · rintro (i|d) (j|e) h
      · exact congrArg Sum.inl (row.injective h)
      · exact (off i e h).elim
      · exact (off j d h.symm).elim
      · change mate d = mate e at h
        have eq : E (mate d) e.val := h.symm ▸ mateHit e
        exact congrArg Sum.inr (Subtype.ext (mateOnly d e.val eq).symm)
    · intro a
      obtain ⟨d,hd⟩ := rowPositive a
      have hit := (Finset.mem_filter.mp hd).2
      by_cases h : d ∈ Set.range col
      · obtain ⟨i,rfl⟩ := h
        rcases (entries i a).mp hit with eq|eq
        · exact ⟨.inl i,eq.symm⟩
        · exact ⟨.inl (i+1),eq.symm⟩
      · exact ⟨.inr ⟨d,h⟩,((singleton ⟨d,h⟩ a).mp hit).symm⟩
  have bijC : Function.Bijective cf := by
    constructor
    · rintro (i|d) (j|e) h
      · exact congrArg Sum.inl (col.injective h)
      · exact (e.property ⟨i,h⟩).elim
      · exact (d.property ⟨j,h.symm⟩).elim
      · exact congrArg Sum.inr (Subtype.ext h)
    · intro d
      by_cases h : d ∈ Set.range col
      · obtain ⟨i,rfl⟩ := h
        exact ⟨.inl i,rfl⟩
      · exact ⟨.inr ⟨d,h⟩,rfl⟩
  exact ⟨Equiv.ofBijective rf bijR,Equiv.ofBijective cf bijC,entries,singleton⟩

set_option maxHeartbeats 3000000 in
/-- With at most six marked columns, the only possible Schur boundary
has a five-row alternating circle and one isolated matching edge. -/
theorem apex_small_boundary_classification {V : Type*} [Fintype V]
    (G : SimpleGraph V) (m : IsOrderMinimalCounterexample G) (x : V)
    (cubic : ∀ v, v ≠ x → Nat.card (G.neighborSet v) = 3)
    (W U : Set V) (hW : G.IsIndepSet W) (hU : G.IsIndepSet U)
    (dis : Disjoint W U) (cover : W ∪ U = ({x} : Set V)ᶜ) :
    let T := fun u : U => G.Adj u.val x
    let S := fun w : W => G.Adj w.val x
    let adj := fun (u : U) (w : W) => G.Adj u.val w.val
    let inv := ordinary_adjacency_bijective G m x cubic W U hW hU dis cover
    let K := boundarySchur adj T S inv
    Fintype.card {w // S w} ≤ 6 →
    ∃ (idx : Fin 5 ⊕ Fin 1 ≃ {u // T u}) (col : Fin 5 ⊕ Fin 1 ≃ {w // S w}),
      (∀ k, K (Pi.single (col (.inl k)) 1) =
        edgeCode (some (idx (.inl k))) (some (idx (.inl (k+1))))) ∧
      (∀ h, K (Pi.single (col (.inr h)) 1) = edgeCode none (some (idx (.inr h)))) := by
  classical
  intro T S adj inv K few
  let E (r : {u // T u}) (c : {w // S w}) := K (Pi.single c 1) r ≠ 0
  let rowSet (r : {u // T u}) :=
    @Finset.filter _ (E r) (fun c => Classical.propDecidable (E r c)) Finset.univ
  let colSet (c : {w // S w}) :=
    @Finset.filter _ (fun r => E r c) (fun r => Classical.propDecidable (E r c)) Finset.univ
  have agree : WeightAgreement E := apex_schur_weight_agreement G m x cubic W U hW hU dis cover
  have rowEq (r : {u // T u}) :
      rowSet r = Finset.univ.filter (fun c => K (Pi.single c 1) r ≠ 0) := by
    ext c
    simp only [rowSet,Finset.mem_filter,Finset.mem_univ,true_and]
    rfl
  have rowWidth (r : {u // T u}) : (rowSet r).card = 1 ∨ (rowSet r).card = 2 := by
    rw [rowEq]
    exact apex_schur_row_weight G m x cubic W U hW hU dis cover r
  have colWidth (c : {w // S w}) : (colSet c).card = 1 ∨ (colSet c).card = 2 := by
    have eq : colSet c = bitSupport (K (Pi.single c 1)) := by
      ext r
      simp only [colSet,bitSupport,Finset.mem_filter,Finset.mem_univ,true_and]
      rfl
    rw [eq]
    exact apex_schur_column_weight G m x cubic W U hW hU dis cover c
  obtain ⟨t,c,hit,two⟩ := apex_schur_double_column G m x cubic W U hW hU dis cover
  have two' : (rowSet t).card = 2 := by
    rw [rowEq]
    exact two
  obtain ⟨n,hn,row,col,large,entries,outside⟩ :=
    small_boundary_cycle_coordinates E agree colWidth (few.trans (by decide))
      (apex_schur_long_cycle_components G m x cubic W U hW hU dis cover) c ((agree t c hit).mp two')
  letI : NeZero n := hn
  have positive (r) : (rowSet r).Nonempty :=
    Finset.card_pos.mp (by rcases rowWidth r with h|h <;> omega)
  let M := {d // d ∉ Set.range col}
  obtain ⟨idx,cols,square,matching⟩ :=
    cycle_matching_indices E agree positive rowWidth row col entries outside
  have size : n + Fintype.card M = Fintype.card {w // S w} := by
    simpa [M] using Fintype.card_congr cols
  have circle (k : Fin n) : K (Pi.single (cols (.inl k)) 1) =
      edgeCode (some (idx (.inl k))) (some (idx (.inl (k+1)))) := by
    have near : idx (.inl k) ≠ idx (.inl (k+1)) := by
      intro eq
      have eq := Sum.inl.inj (idx.injective eq)
      have zero : (0 : Fin n) = 1 := by simpa using congrArg (fun j : Fin n => j-k) eq
      have h := congrArg Fin.val zero
      simp [Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt (show 1 < n by omega)] at h
    funext r
    have atR := square k r
    change K (Pi.single (cols (.inl k)) 1) r ≠ 0 ↔
      r = idx (.inl k) ∨ r = idx (.inl (k+1)) at atR
    by_cases h : r = idx (.inl k)
    · have one := (by decide : ∀ z : ZMod 2, z ≠ 0 → z = 1) _ (atR.mpr (Or.inl h))
      rw [one]
      simp [edgeCode,vertexCode,h,Ne.symm near]
    · by_cases h' : r = idx (.inl (k+1))
      · have one := (by decide : ∀ z : ZMod 2, z ≠ 0 → z = 1) _ (atR.mpr (Or.inr h'))
        rw [one]
        simp [edgeCode,vertexCode,h',near]
      · have zero : K (Pi.single (cols (.inl k)) 1) r = 0 := by
          by_contra nz
          exact (atR.mp nz).elim h h'
        simp [zero,edgeCode,vertexCode,Ne.symm h,Ne.symm h']
  have single (d : M) : K (Pi.single (cols (.inr d)) 1) =
      edgeCode none (some (idx (.inr d))) := by
    funext r
    have atR := matching d r
    change K (Pi.single (cols (.inr d)) 1) r ≠ 0 ↔ r = idx (.inr d) at atR
    by_cases h : r = idx (.inr d)
    · have one := (by decide : ∀ z : ZMod 2, z ≠ 0 → z = 1) _ (atR.mpr h)
      rw [one]
      simp [edgeCode,vertexCode,h]
    · have zero : K (Pi.single (cols (.inr d)) 1) r = 0 := by
        by_contra nz
        exact h (atR.mp nz)
      simp [zero,edgeCode,vertexCode,Ne.symm h]
  have notEmpty : Fintype.card M ≠ 0 := by
    intro empty
    letI : IsEmpty M := Fintype.card_eq_zero_iff.mp empty
    let e := (Equiv.sumEmpty (Fin n) M).symm
    exact apex_no_single_small_circle G m x cubic W U hW hU dis cover
      n (by omega) (e.trans idx) (e.trans cols) circle
  have notFour : n ≠ 4 := by
    intro h
    subst n
    exact apex_no_square_matching G m x cubic W U hW hU dis cover idx cols circle single
  have five : n = 5 := by omega
  have one : Fintype.card M = 1 := by omega
  subst n
  let e : Fin 5 ⊕ Fin 1 ≃ Fin 5 ⊕ M :=
    Equiv.sumCongr (Equiv.refl _) (Fintype.equivFinOfCardEq one).symm
  exact ⟨e.trans idx,e.trans cols,circle,fun h => single ((Fintype.equivFinOfCardEq one).symm h)⟩

private theorem apex_degree_eq_twice_marked [Fintype V] (G : SimpleGraph V)
    (m : IsOrderMinimalCounterexample G) (x : V)
    (cubic : ∀ v, v ≠ x → Nat.card (G.neighborSet v) = 3)
    (W U : Set V) (hW : G.IsIndepSet W) (hU : G.IsIndepSet U)
    (dis : Disjoint W U) (cover : W ∪ U = ({x} : Set V)ᶜ) :
    Nat.card (G.neighborSet x) = 2 * Fintype.card {w : W // G.Adj w.val x} := by
  classical
  let T (u : U) := G.Adj u.val x
  let S (w : W) := G.Adj w.val x
  let old : {w // S w} ⊕ {u // T u} → G.neighborSet x :=
    Sum.elim (fun w => ⟨w.val.val,w.property.symm⟩) (fun u => ⟨u.val.val,u.property.symm⟩)
  have bij : Function.Bijective old := by
    constructor
    · rintro (a|a) (b|b) h
      · exact congrArg Sum.inl
          (Subtype.ext (Subtype.ext (congrArg (fun v : G.neighborSet x => v.val) h)))
      · have eq : a.val.val = b.val.val := congrArg Subtype.val h
        exact (Set.disjoint_left.mp dis a.val.property (eq ▸ b.val.property)).elim
      · have eq : b.val.val = a.val.val := (congrArg Subtype.val h).symm
        exact (Set.disjoint_left.mp dis b.val.property (eq ▸ a.val.property)).elim
      · exact congrArg Sum.inr
          (Subtype.ext (Subtype.ext (congrArg (fun v : G.neighborSet x => v.val) h)))
    · intro v
      have hit : v.val ∈ W ∪ U := by
        rw [cover]
        exact (show G.Adj x v.val from v.property).ne.symm
      rcases hit with w|u
      · exact ⟨.inl ⟨⟨v.val,w⟩,v.property.symm⟩,rfl⟩
      · exact ⟨.inr ⟨⟨v.val,u⟩,v.property.symm⟩,rfl⟩
  have total := Fintype.card_congr (Equiv.ofBijective old bij)
  simp only [Fintype.card_sum] at total
  have four := four_cubic_neighbors_of_vertex_deletion G m x hW hU dis cover
  obtain ⟨w,hw⟩ := Set.nonempty_of_ncard_ne_zero (Nat.ne_of_gt ((by decide : 0 < 4).trans_le four.1))
  obtain ⟨u,hu⟩ := Set.nonempty_of_ncard_ne_zero (Nat.ne_of_gt ((by decide : 0 < 4).trans_le four.2))
  have equal := (equal_shores_of_vertex_deletion G m hW hU ⟨w,hw.1.2⟩ ⟨u,hu.1.2⟩ dis cover).1
  change Nat.card W = Nat.card U at equal
  simp only [Nat.card_eq_fintype_card] at equal
  let F := LinearEquiv.ofBijective _ (ordinary_adjacency_bijective G m x cubic W U hW hU dis cover)
  have plain : Fintype.card {w // ¬ S w} = Fintype.card {u // ¬ T u} := by
    simpa only [Module.finrank_fintype_fun_eq_card] using F.finrank_eq
  have cW := Fintype.card_subtype_compl S
  have cU := Fintype.card_subtype_compl T
  have capW := Fintype.card_le_of_embedding (Function.Embedding.subtype S)
  have capU := Fintype.card_le_of_embedding (Function.Embedding.subtype T)
  simp only [← Nat.card_eq_fintype_card] at total equal plain cW cU capW capU ⊢
  change Nat.card (G.neighborSet x) = 2 * Nat.card (Subtype S)
  change Nat.card {w // ¬ S w} = Nat.card W - Nat.card (Subtype S) at cW
  change Nat.card {u // ¬ T u} = Nat.card U - Nat.card (Subtype T) at cU
  change Nat.card (Subtype S) ≤ Nat.card W at capW
  change Nat.card (Subtype T) ≤ Nat.card U at capU
  have wTotal : Nat.card (Subtype S) + Nat.card {w // ¬ S w} = Nat.card W := by omega
  have uTotal : Nat.card (Subtype T) + Nat.card {u // ¬ T u} = Nat.card U := by omega
  have marks : Nat.card (Subtype S) = Nat.card (Subtype T) := Nat.add_right_cancel (calc
    Nat.card (Subtype S) + Nat.card {u // ¬ T u} =
        Nat.card (Subtype S) + Nat.card {w // ¬ S w} := by rw [plain]
    _ = Nat.card W := wTotal
    _ = Nat.card U := equal
    _ = Nat.card (Subtype T) + Nat.card {u // ¬ T u} := uTotal.symm)
  calc
    _ = Nat.card (Subtype S) + Nat.card (Subtype T) := total.symm
    _ = _ := by rw [← marks, two_mul]

/-- Theorem 6.15: the unique exceptional vertex has degree at least twelve.
At degree twelve, every choice of shores gives a ten-cycle and one edge
in the nonzero incidence graph of the Schur boundary. -/
theorem theorem_six_fifteen [Fintype V] (G : SimpleGraph V) (m : IsOrderMinimalCounterexample G)
    (x : V) (meet : ∀ (v : V) (p : G.Walk v v), p.IsCycle → Odd p.length → x ∈ p.support)
    (cubic : ∀ v, v ≠ x → Nat.card (G.neighborSet v) = 3) :
    (G.induce ({x} : Set V)ᶜ).IsBipartite ∧ 12 ≤ Nat.card (G.neighborSet x) ∧
    (Nat.card (G.neighborSet x) = 12 →
    ∀ (W U : Set V) (hW : G.IsIndepSet W) (hU : G.IsIndepSet U)
      (dis : Disjoint W U) (cover : W ∪ U = ({x} : Set V)ᶜ),
      let T := fun u : U => G.Adj u.val x
      let S := fun w : W => G.Adj w.val x
      let adj := fun (u : U) (w : W) => G.Adj u.val w.val
      let inv := ordinary_adjacency_bijective G m x cubic W U hW hU dis cover
      let K := boundarySchur adj T S inv
      ∃ (idx : Fin 5 ⊕ Fin 1 ≃ {u // T u}) (col : Fin 5 ⊕ Fin 1 ≃ {w // S w}),
        (∀ k, K (Pi.single (col (.inl k)) 1) =
          edgeCode (some (idx (.inl k))) (some (idx (.inl (k+1))))) ∧
        (∀ h, K (Pi.single (col (.inr h)) 1) = edgeCode none (some (idx (.inr h))))) := by
  classical
  have bip : (G.induce ({x} : Set V)ᶜ).IsBipartite := by
    apply bipartite_of_no_odd_cycle
    rintro n odd ⟨v,p,hp,hl⟩
    let f := SimpleGraph.Embedding.induce (G := G) ({x} : Set V)ᶜ
    have mem := meet _ (p.map f.toHom) (hp.map f.injective) (by simpa [hl] using odd)
    rw [Walk.support_map,List.mem_map] at mem
    obtain ⟨u,_,eq⟩ := mem
    exact u.property eq
  refine ⟨bip, ?_, ?_⟩
  · by_contra! small
    obtain ⟨W,U,hW,hU,dis,cover⟩ := independent_shores_of_deletion G x bip
    have size := apex_degree_eq_twice_marked G m x cubic W U hW hU dis cover
    simp only [← Nat.card_eq_fintype_card] at size
    obtain ⟨_,col,_,_⟩ := apex_small_boundary_classification G m x cubic W U hW hU dis cover (by
      rw [← Nat.card_eq_fintype_card]
      change Nat.card {w : W // G.Adj w.val x} ≤ 6
      omega)
    have six := Fintype.card_congr col
    simp only [Fintype.card_sum,Fintype.card_fin] at six
    simp only [← Nat.card_eq_fintype_card] at six
    change 5 + 1 = Nat.card {w : W // G.Adj w.val x} at six
    omega
  · intro twelve W U hW hU dis cover
    have size := apex_degree_eq_twice_marked G m x cubic W U hW hU dis cover
    simp only [← Nat.card_eq_fintype_card] at size
    exact apex_small_boundary_classification G m x cubic W U hW hU dis cover (by
      rw [← Nat.card_eq_fintype_card]
      change Nat.card {w : W // G.Adj w.val x} ≤ 6
      omega)

end Erdos64.EightNeighborApex
