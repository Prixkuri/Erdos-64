import Erdos64.SchurColumnPairs
import Erdos64.SchurLabelCycles

namespace Erdos64.EightNeighborApex
open SchurLabelCycles
open scoped Classical

/-- The column indexed by a has ends a and a+1. -/
private def joins {n : Nat} [NeZero n] (a i j : Fin n) : Prop :=
  (a = i ∧ a+1 = j) ∨ (a = j ∧ a+1 = i)

private instance {n} [NeZero n] (a i j : Fin n) : Decidable (joins a i j) := by
  unfold joins
  infer_instance

private def TwoStepAt (n : Nat) [NeZero n] : Prop :=
  ∀ i k : Fin n, cyclicDistance i k = 2 → ∃ j a b : Fin n, a ≠ b ∧ joins a i j ∧ joins b j k

private def ConsecutiveAt (n : Nat) [NeZero n] : Prop :=
  ∀ a i j : Fin n, joins a i j → cyclicDistance i j ≠ 2

private theorem checked_steps : TwoStepAt 4 ∧ TwoStepAt 5 ∧ TwoStepAt 6 := by
  unfold TwoStepAt
  decide +kernel

private theorem checked_consecutive : ConsecutiveAt 4 ∧ ConsecutiveAt 5 ∧ ConsecutiveAt 6 := by
  unfold ConsecutiveAt
  decide +kernel
private theorem two_step_indices {n : Nat} [NeZero n] (size : n = 4 ∨ n = 5 ∨ n = 6) :
    ∀ i k : Fin n, cyclicDistance i k = 2 →
      ∃ j a b : Fin n, a ≠ b ∧ joins a i j ∧ joins b j k := by
  rcases size with rfl|rfl|rfl
  · exact checked_steps.1
  · exact checked_steps.2.1
  · exact checked_steps.2.2

private theorem consecutive_short {n : Nat} [NeZero n] (size : n = 4 ∨ n = 5 ∨ n = 6) :
    ∀ a i j : Fin n, joins a i j → cyclicDistance i j ≠ 2 := by
  rcases size with rfl|rfl|rfl
  · exact checked_consecutive.1
  · exact checked_consecutive.2.1
  · exact checked_consecutive.2.2

variable {I C U : Type*} [DecidableEq I]

/-- A label triangle on a numbered boundary cycle of size four, five, or
six uses the auxiliary vertex. Its three edges may be row labels or columns. -/
theorem small_circle_star {n : Nat} [NeZero n] (size : n = 4 ∨ n = 5 ∨ n = 6)
    (idx : Fin n ≃ I) (col : Fin n ≃ C) (K : C → I → ZMod 2) (label : U → I → ZMod 2)
    (cycle : ∀ a, K (col a) = edgeCode (some (idx a)) (some (idx (a+1))))
    (exclude : ∀ a b, a ≠ b → ∀ u, K a + K b ≠ label u)
    (a b c : Option I) (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a)
    (edges : ∀ v ∈ [edgeCode a b,edgeCode b c,edgeCode c a],
      (∃ u, v = label u) ∨ ∃ j, v = K j) :
    a = none ∨ b = none ∨ c = none := by
  classical
  cases a with
  | none => simp
  | some x =>
    cases b with
    | none => simp
    | some y =>
      cases c with
      | none => simp
      | some z =>
        exfalso
        let enc (i j : Fin n) := edgeCode (some (idx i)) (some (idx j))
        have orient {a i j : Fin n} (h : joins a i j) : K (col a) = enc i j := by
          rw [cycle]
          rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
          · rfl
          · exact add_comm _ _
        have valid (i j : Fin n) (diff : i ≠ j)
            (used : (∃ u, enc i j = label u) ∨ ∃ t, enc i j = K t) :
            (allowed n).Adj i j := by
          refine ⟨diff,?_⟩
          intro two
          rcases used with ⟨u,hu⟩|⟨t,ht⟩
          · obtain ⟨k,a,b,ne,left,right⟩ := two_step_indices size i j two
            apply exclude (col a) (col b) (col.injective.ne ne) u
            rw [orient left,orient right,← hu]
            funext s
            exact (by decide : ∀ p q r : ZMod 2, (p+q)+(q+r)=p+r) _ _ _
          · obtain ⟨a,rfl⟩ := col.surjective t
            have eq := ht.trans (cycle a)
            have ends (k l : Fin n) (kl : k ≠ l) (h : enc k l = enc a (a+1)) :
                k = a ∨ k = a+1 := by
              by_contra! off
              have coord := congrFun h (idx k)
              simp [enc,edgeCode,vertexCode,idx.injective.eq_iff,kl,off.1,off.2,eq_comm] at coord
            have left := ends i j diff eq
            have right := ends j i diff.symm ((add_comm _ _).trans eq)
            apply consecutive_short size a i j _ two
            unfold joins
            grind
        have adj (i j : I) (diff : some i ≠ some j)
            (h : edgeCode (some i) (some j) ∈ [edgeCode (some x) (some y),
              edgeCode (some y) (some z),edgeCode (some z) (some x)]) :
            (allowed n).Adj (idx.symm i) (idx.symm j) := by
          apply valid
          · exact idx.symm.injective.ne (by simpa using diff)
          · simpa [enc] using edges _ h
        have triangle : HasTriangle n := ⟨_,_,_,adj x y ab (by simp),
          adj y z bc (by simp),adj z x ca (by simp)⟩
        rcases size with rfl|rfl|rfl
        · exact no_triangle_four triangle
        · exact no_triangle_five triangle
        · exact no_triangle_six triangle

private theorem edge_touches {a b : Option I} (ab : a ≠ b) (i : I) :
    edgeCode a b i ≠ 0 ↔ a = some i ∨ b = some i := by
  cases a with
  | none => cases b <;> simp [edgeCode,vertexCode,Pi.single_apply,eq_comm]
  | some x =>
    cases b with
    | none => simp [edgeCode,vertexCode,Pi.single_apply,eq_comm]
    | some y =>
      have ne : x ≠ y := by simpa using ab
      by_cases hx : x = i <;> by_cases hy : y = i <;>
        simp_all [edgeCode,vertexCode,Pi.single_apply,eq_comm]

private theorem incident_unit_iff (i : I) (a : Option I) (ne : a ≠ some i) :
    edgeCode a (some i) = Pi.single i 1 ↔ a = none := by
  cases a with
  | none => simp [edgeCode,vertexCode]
  | some j =>
    have ji : j ≠ i := by simpa using ne
    simp only [reduceCtorEq,iff_false]
    intro eq
    have atJ := congrFun eq j
    simp [edgeCode,vertexCode,Pi.single_apply,ji,Ne.symm ji] at atJ

/-- Along a projected edge through a triangle containing the auxiliary
vertex, exactly one endpoint has the unit label of the selected coordinate. -/
theorem projected_labels_opposite (i : I) {a b c : Option I}
    (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a)
    (star : a = none ∨ b = none ∨ c = none)
    (left : edgeCode a b i ≠ 0) (right : edgeCode b c i ≠ 0) :
    edgeCode a b = Pi.single i 1 ↔ edgeCode b c ≠ Pi.single i 1 := by
  have common : b = some i := by
    have l := (edge_touches ab i).mp left
    have r := (edge_touches bc i).mp right
    grind
  subst b
  rw [incident_unit_iff i a ab,show edgeCode (some i) c = edgeCode c (some i) from add_comm _ _]
  rw [ne_eq,incident_unit_iff i c bc.symm]
  grind

open ShortCycleReductions

/-- Specialization to the actual boundary operator and its canonical row labels. -/
theorem apex_small_circle_star [Fintype V] (G : SimpleGraph V)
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
      ∀ a b c : Option {u // T u}, a ≠ b → b ≠ c → c ≠ a →
      (∀ v ∈ [edgeCode a b,edgeCode b c,edgeCode c a],
        (∃ u, v = rowCode adj T S inv u) ∨ ∃ j, v = K (Pi.single j 1)) →
      a = none ∨ b = none ∨ c = none := by
  classical
  intro T S adj inv K n _ size idx col cycle a b c ab bc ca used
  exact small_circle_star size idx col (fun j => K (Pi.single j 1)) (rowCode adj T S inv)
    cycle (apex_no_column_pair_label G m x cubic W U hW hU dis cover) a b c ab bc ca used

/-- The unit label at coordinate i gives opposite colors to every pair of contributing row labels in a column triangle. -/
theorem apex_small_circle_projection_colors [Fintype V] (G : SimpleGraph V)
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
      ∀ (i : {u // T u}) (r s : U),
      let L := rowCode adj T S inv
      L r i ≠ 0 → L s i ≠ 0 →
      ((∃ t, L r + L s = L t) ∨ ∃ j, L r + L s = K (Pi.single j 1)) →
      (L r = Pi.single i 1 ↔ L s ≠ Pi.single i 1) := by
  classical
  intro T S adj inv K n _ size idx col cycle i r s L hr hs third
  have low (u : U) : (bitSupport (L u)).card = 1 ∨ (bitSupport (L u)).card = 2 := by
    by_cases h : T u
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
  have sumLow : (bitSupport (L r + L s)).card = 1 ∨ (bitSupport (L r + L s)).card = 2 := by
    rcases third with ⟨t,eq⟩|⟨j,eq⟩
    · rw [eq]; exact low t
    · rw [eq]; exact apex_schur_column_weight G m x cubic W U hW hU dis cover j
  obtain ⟨a,b,c,ab,bc,ca,ex,ey,ez⟩ := (triangle_iff_sum (L r) (L s) (L r + L s) (by
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl
    · exact low r
    · exact low s
    · exact sumLow)).mp rfl
  have star := apex_small_circle_star G m x cubic W U hW hU dis cover n size idx col cycle
    a b c ab bc ca (by
      intro v hv
      rw [← ex,← ey,← ez] at hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl|rfl|rfl
      · exact Or.inl ⟨r,rfl⟩
      · exact Or.inl ⟨s,rfl⟩
      · exact third)
  rw [ex] at hr
  rw [ey] at hs
  rw [ex,ey]
  exact projected_labels_opposite i ab bc ca star hr hs

end Erdos64.EightNeighborApex
