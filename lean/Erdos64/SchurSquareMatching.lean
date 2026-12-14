import Erdos64.SchurCoordinateProjection

namespace Erdos64.EightNeighborApex
open scoped Classical

variable {M I C U : Type*} [Fintype I] [DecidableEq I]

/-- The two bits record the side of the cut and the color within that side.
The auxiliary vertex has both bits zero. -/
def squareMark : Fin 4 ⊕ M → ZMod 2 := Sum.elim (fun _ => 1) (fun _ => 0)
def squareColor : Fin 4 ⊕ M → ZMod 2 := Sum.elim (fun a => (a.val : ZMod 2)) (fun _ => 1)

private theorem square_steps : ∀ i j : Fin 4, i ≠ j → (i.val : ZMod 2) = j.val →
    ∃ k : Fin 4, k = i+1 ∧ j = k+1 ∧ i ≠ k := by decide +kernel

private theorem square_flip : ∀ i : Fin 4, (i.val : ZMod 2) + ((i+1 : Fin 4).val : ZMod 2) = 1 := by
  decide +kernel

private theorem eval_vertex (f : I → ZMod 2) (v : Option I) :
    dotProduct f (vertexCode v) = v.elim 0 f := by
  cases v <;> simp [vertexCode,dotProduct_single]

private theorem eval_edge (f : I → ZMod 2) (a b : Option I) :
    dotProduct f (edgeCode a b) = a.elim 0 f + b.elim 0 f := by
  simp [edgeCode,dotProduct_add,eval_vertex]

/-- Every actual column lies within one side and has opposite endpoint colors. -/
theorem square_matching_column_bits
    (idx : Fin 4 ⊕ M ≃ I) (col : Fin 4 ⊕ M ≃ C) (K : C → I → ZMod 2)
    (square : ∀ k, K (col (.inl k)) = edgeCode (some (idx (.inl k))) (some (idx (.inl (k+1)))))
    (matching : ∀ h, K (col (.inr h)) = edgeCode none (some (idx (.inr h)))) (w : C) :
    dotProduct (squareMark ∘ idx.symm) (K w) = 0 ∧
    dotProduct (squareColor ∘ idx.symm) (K w) = 1 := by
  obtain ⟨k,rfl⟩ := col.surjective w
  cases k with
  | inl k => simp [square,eval_edge,squareMark,squareColor,square_flip,show (1+1 : ZMod 2) = 0 by decide]
  | inr h => simp [matching,eval_edge,squareMark,squareColor]

/-- For distinct corners, having the same side and the same color would make
their edge the sum of two distinct columns. This includes all matching counts. -/
theorem square_matching_label_bits
    (idx : Fin 4 ⊕ M ≃ I) (col : Fin 4 ⊕ M ≃ C) (K : C → I → ZMod 2)
    (square : ∀ k, K (col (.inl k)) = edgeCode (some (idx (.inl k))) (some (idx (.inl (k+1)))))
    (matching : ∀ h, K (col (.inr h)) = edgeCode none (some (idx (.inr h))))
    (v : I → ZMod 2) (low : (bitSupport v).card = 1 ∨ (bitSupport v).card = 2)
    (exclude : ∀ a b, a ≠ b → K a + K b ≠ v) :
    dotProduct (squareMark ∘ idx.symm) v = 0 → dotProduct (squareColor ∘ idx.symm) v = 1 := by
  classical
  obtain ⟨a,b,ne,rfl⟩ := exists_edgeCode v low
  cases a with
  | none =>
    cases b with
    | none => exact (ne rfl).elim
    | some j =>
      obtain ⟨k,rfl⟩ := idx.surjective j
      cases k <;> simp [eval_edge,squareMark,squareColor]
  | some i =>
    obtain ⟨p,rfl⟩ := idx.surjective i
    cases b with
    | none => cases p <;> simp [eval_edge,squareMark,squareColor]
    | some j =>
      obtain ⟨q,rfl⟩ := idx.surjective j
      cases p with
      | inl p =>
        cases q with
        | inr q => simp [eval_edge,squareMark]
        | inl q =>
          have diff : p ≠ q := by intro h; subst q; exact ne rfl
          intro _
          simp only [eval_edge,Option.elim_some,Function.comp_apply,Equiv.symm_apply_apply,squareColor,Sum.elim_inl]
          by_contra bad
          have same : (p.val : ZMod 2) = q.val :=
            (by decide : ∀ a b : ZMod 2, a+b ≠ 1 → a=b) _ _ bad
          obtain ⟨k,rfl,rfl,distinct⟩ := square_steps p q diff same
          apply exclude (col (.inl p)) (col (.inl (p+1))) (col.injective.ne (Sum.inl_injective.ne distinct))
          rw [square,square]
          funext i
          exact (by decide : ∀ x y z : ZMod 2, (x+y)+(y+z)=x+z) _ _ _
      | inr p =>
        cases q with
        | inl q => simp [eval_edge,squareMark]
        | inr q =>
          have diff : p ≠ q := by intro h; subst q; exact ne rfl
          exfalso
          apply exclude (col (.inr p)) (col (.inr q)) (col.injective.ne (Sum.inr_injective.ne diff))
          simp [matching,edgeCode,vertexCode]

open SimpleGraph ShortCycleReductions

set_option maxHeartbeats 2400000 in
/-- A four-row boundary circle with only isolated matching edges outside it
is impossible in an order-minimal counterexample. -/
theorem apex_no_square_matching {V M : Type*} [Fintype V] (G : SimpleGraph V)
    (m : IsOrderMinimalCounterexample G) (x : V)
    (cubic : ∀ v, v ≠ x → Nat.card (G.neighborSet v) = 3)
    (W U : Set V) (hW : G.IsIndepSet W) (hU : G.IsIndepSet U)
    (dis : Disjoint W U) (cover : W ∪ U = ({x} : Set V)ᶜ) :
    let T := fun u : U => G.Adj u.val x
    let S := fun w : W => G.Adj w.val x
    let adj := fun (u : U) (w : W) => G.Adj u.val w.val
    let inv := ordinary_adjacency_bijective G m x cubic W U hW hU dis cover
    let K := boundarySchur adj T S inv
    ∀ (idx : Fin 4 ⊕ M ≃ {u // T u}) (col : Fin 4 ⊕ M ≃ {w // S w}),
      (∀ k, K (Pi.single (col (.inl k)) 1) =
        edgeCode (some (idx (.inl k))) (some (idx (.inl (k+1))))) →
      (∀ h, K (Pi.single (col (.inr h)) 1) = edgeCode none (some (idx (.inr h)))) →
      False := by
  classical
  intro T S adj inv K idx col square matching
  let L := rowCode adj T S inv
  let mark := squareMark ∘ idx.symm
  let shade := squareColor ∘ idx.symm
  let A := {u : U // dotProduct mark (L u) = 1}
  let B := {w : W // (Finset.univ.filter fun a : A => adj a.val w).card = 2}
  let old (a : A) := a.val.val
  let mid (w : Option B) := w.elim x (fun b => b.val.val)
  have columns (j : {w // S w}) :
      dotProduct mark (K (Pi.single j 1)) = 0 ∧
      dotProduct shade (K (Pi.single j 1)) = 1 :=
    square_matching_column_bits idx col (fun j => K (Pi.single j 1)) square matching j
  have label (u : U) (zero : dotProduct mark (L u) = 0) :
      dotProduct shade (L u) = 1 := by
    apply square_matching_label_bits idx col (fun j => K (Pi.single j 1)) square matching (L u)
    · by_cases h : T u
      · let t : {u // T u} := ⟨u,h⟩
        change (bitSupport (rowCode adj T S inv t.val)).card = 1 ∨ _
        left
        rw [marked_rowCode]
        have supp : bitSupport (Pi.single t (1 : ZMod 2)) = {t} := by
          ext j
          simp [bitSupport,Pi.single_apply,eq_comm]
        simp [supp]
      · let v : {u // ¬ T u} := ⟨u,h⟩
        change (bitSupport (rowCode adj T S inv v.val)).card = 1 ∨
          (bitSupport (rowCode adj T S inv v.val)).card = 2
        rw [ordinary_rowCode]
        exact apex_ordinary_label_weight G m x cubic W U hW hU dis cover v
    · exact fun a b ne => apex_no_column_pair_label G m x cubic W U hW hU dis cover a b ne u
    · exact zero
  have width (w : W) (a : A) (aw : adj a.val w) :
      (Finset.univ.filter fun a : A => adj a.val w).card = 2 := by
      let N := Finset.univ.filter fun u : U => adj u w
      let P := N.filter fun u => dotProduct mark (L u) = 1
      have zero : dotProduct mark (∑ u ∈ N, L u) = 0 := by
        obtain ⟨ordinary,marked⟩ := rowCode_column_sums adj T S inv
        by_cases h : S w
        · rw [show (∑ u ∈ N, L u) = K (Pi.single ⟨w,h⟩ 1) from marked ⟨w,h⟩]
          exact (columns ⟨w,h⟩).1
        · rw [show (∑ u ∈ N, L u) = 0 from ordinary ⟨w,h⟩,dotProduct_zero]
      have parity : (P.card : ZMod 2) = 0 := by
        rw [← zero,dotProduct_sum]
        rw [show (P.card : ZMod 2) = ∑ u ∈ N,
            if dotProduct mark (L u) = 1 then (1 : ZMod 2) else 0 from (Finset.sum_boole _ _).symm]
        exact Finset.sum_congr rfl fun u _ => (by decide : ∀ z : ZMod 2, (if z = 1 then 1 else 0) = z) _
      have cap : P.card ≤ 3 := (Finset.card_filter_le ..).trans
        ((opposite_shore_count G x W U hW cover cubic w).le.trans (by split <;> decide))
      have pos : 0 < P.card :=
        Finset.card_pos.mpr ⟨a.val,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,aw⟩,a.property⟩⟩
      have same : (Finset.univ.filter fun a : A => adj a.val w).card = P.card := by
        apply Finset.card_bij (fun a _ => a.val)
        · intro a ha
          simpa [P,N,a.property] using (Finset.mem_filter.mp ha).2
        · exact fun _ _ _ _ eq => Subtype.ext eq
        · intro u hu
          have h : adj u w ∧ dotProduct mark (L u) = 1 := by simpa [P,N] using hu
          exact ⟨⟨u,h.2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.1⟩,rfl⟩
      rw [same]
      interval_cases h : P.card
      · exact False.elim ((by decide : (1 : ZMod 2) ≠ 0) parity)
      · rfl
      · exact False.elim ((by decide : (3 : ZMod 2) ≠ 0) parity)
  have pairs (w : B) : ∃ p : A × A, p.1 ≠ p.2 ∧ ∀ a, adj a.val w.val ↔ a ∈ Sym2.mk p := by
    obtain ⟨a,b,ne,eq⟩ := Finset.card_eq_two.mp w.property
    refine ⟨(a,b),ne,fun j => ?_⟩
    simpa [Sym2.mem_iff] using Finset.ext_iff.mp eq j
  choose ends ne hits using pairs
  have inc (b : B) : G.Adj (old (ends b).1) (mid (some b)) ∧
      G.Adj (old (ends b).2) (mid (some b)) :=
    ⟨(hits b _).mpr (Sym2.mem_mk_left ..),(hits b _).mpr (Sym2.mem_mk_right ..)⟩
  have ho : Function.Injective old := Subtype.val_injective.comp Subtype.val_injective
  have outside {v : V} (h : v ∈ W ∪ U) : v ≠ x := by rwa [cover] at h
  have separated (a : A) (b : Option B) : old a ≠ mid b := by
    cases b with
    | none => exact outside (Or.inr a.val.property)
    | some b =>
      intro eq
      exact Set.disjoint_right.mp dis a.val.property (show old a ∈ W by rw [eq]; exact b.val.property)
  have hm : Function.Injective mid := by
    rintro (_|a) (_|b) eq
    · rfl
    · exact (outside (Or.inl b.val.property) eq.symm).elim
    · exact (outside (Or.inl a.val.property) eq).elim
    · exact congrArg some (Subtype.ext (Subtype.ext eq))
  let J := midpointProjection ends
  have no4 : ¬ HasCycleLength G 4 := fun hc => m.2.1 ⟨2,by decide,hc⟩
  obtain ⟨_,degree,_⟩ := midpointProjection_realizes ends old (mid ∘ some) ho
    (hm.comp (Option.some_injective B)) (fun a b => separated a (some b)) ne inc no4
  have bip : J.IsBipartite := by
    let color (a : A) : Fin 2 := if dotProduct shade (L a.val) = 0 then 0 else 1
    refine ⟨SimpleGraph.Coloring.mk color ?_⟩
    intro a b edge
    obtain ⟨w,eq⟩ := edge.1
    change Sym2.mk (ends w) = s(a,b) at eq
    have aw : adj a.val w.val := (hits w a).mpr (by rw [eq]; exact Sym2.mem_mk_left a b)
    have bw : adj b.val w.val := (hits w b).mpr (by rw [eq]; exact Sym2.mem_mk_right a b)
    have third := apex_incident_pair_sum G m x cubic W U hW hU dis cover w.val a.val b.val
      (fun eq => edge.ne (Subtype.ext eq)) aw bw
    have noMark : dotProduct mark (L a.val + L b.val) = 0 := by
      rw [dotProduct_add,a.property,b.property]
      decide
    have opposite : dotProduct shade (L a.val + L b.val) = 1 := by
      rcases third with ⟨u,eq⟩|⟨j,eq⟩
      · rw [eq] at noMark ⊢
        exact label u noMark
      · rw [eq]
        exact (columns j).2
    rw [dotProduct_add] at opposite
    intro eq
    exact (by decide : ∀ s t : ZMod 2, s + t = 1 →
      (if s = 0 then (0 : Fin 2) else 1) ≠ (if t = 0 then 0 else 1)) _ _ opposite eq
  have markRow (t : {u // T u}) : dotProduct mark (L t.val) = squareMark (idx.symm t) := by
    rw [show L t.val = Pi.single t 1 from marked_rowCode adj T S inv t,dotProduct_single]
    simp [mark]
  let corner : Fin 4 ↪ A :=
    ⟨fun i => ⟨(idx (.inl i)).val,by rw [markRow]; simp [squareMark]⟩,
      fun i j h => Sum.inl_injective (idx.injective (Subtype.ext (congrArg (fun a : A => a.val) h)))⟩
  let D : Finset A := Finset.univ.map corner
  have cardD : D.card = 4 := by simp [D]
  have marked (a : A) : a ∈ D ↔ T a.val := by
    constructor
    · intro h
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp h
      exact (idx (.inl i)).property
    · intro h
      let t : {u // T u} := ⟨a.val,h⟩
      obtain ⟨i,hi⟩ := idx.surjective t
      have eq := (markRow t).symm.trans a.property
      rw [← hi,idx.symm_apply_apply] at eq
      cases i with
      | inl i =>
        exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,Subtype.ext (congrArg (fun t : {u // T u} => t.val) hi)⟩
      | inr i => simp [squareMark] at eq
  have deg (a : A) : Nat.card (J.neighborSet a) = if a ∈ D then 2 else 3 := by
    have eq : Nat.card (J.neighborSet a) = (Finset.univ.filter (adj a.val)).card := by
      rw [show Nat.card (J.neighborSet a) = _ from degree a,Nat.card_eq_fintype_card,Fintype.card_subtype]
      apply Finset.card_bij (fun w _ => w.val)
      · intro w hw
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hits w a).mpr (Finset.mem_filter.mp hw).2⟩
      · exact fun _ _ _ _ h => Subtype.ext h
      · intro w hw
        have aw := (Finset.mem_filter.mp hw).2
        let b : B := ⟨w,width w a aw⟩
        exact ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hits b a).mp aw⟩,rfl⟩
    rw [eq]
    have cnt := opposite_shore_count G x U W hU (by rwa [Set.union_comm]) cubic a.val
    have reverse : (Finset.univ.filter (adj a.val)) =
        (Finset.univ.filter fun w : W => G.Adj w.val a.val.val) := by
      ext w
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      exact G.adj_comm _ _
    rw [reverse]
    simp only [marked]
    change _ = if G.Adj a.val.val x then 2 else 3
    simpa only [G.adj_comm x a.val.val] using cnt
  obtain ⟨s,t,colored,_,left,right⟩ := two_marks_per_color J bip D cardD deg
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (by omega : 0 < (s ∩ D).card)
  obtain ⟨b,hb⟩ := Finset.card_pos.mp (by omega : 0 < (t ∩ D).card)
  exact impossible_repaired_projection G m old mid ho hm separated ends ne inc s t D colored cardD deg
    a b ha hb ((marked a).mp (Finset.mem_inter.mp ha).2) ((marked b).mp (Finset.mem_inter.mp hb).2)

end Erdos64.EightNeighborApex
