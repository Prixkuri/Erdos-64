import Erdos64.SchurColumnPairs
import Erdos64.SchurComponentSize

namespace Erdos64.EightNeighborApex
open ShortCycleReductions SimpleGraph
open scoped Classical

/-- A nonempty even column set gives a nonzero kernel vector. -/
private theorem even_columns_kernel {R C : Type*} [DecidableEq C] [Fintype C]
    (K : (C → ZMod 2) →ₗ[ZMod 2] (R → ZMod 2))
    (s : Finset C) (used : s.Nonempty)
    (even : ∀ r, Even (s.filter fun c => K (Pi.single c 1) r ≠ 0).card) :
    ∃ d ≠ 0, K d = 0 := by
  classical
  let d : C → ZMod 2 := ∑ c ∈ s, Pi.single c 1
  refine ⟨d,?_,?_⟩
  · obtain ⟨c,hc⟩ := used
    intro eq
    have atC := congrFun eq c
    simp [d,Finset.sum_apply,hc] at atC
  · funext r
    simp only [d,map_sum,Finset.sum_apply,Pi.zero_apply]
    have bit : ∀ b : ZMod 2, b = if b ≠ 0 then 1 else 0 := by decide
    calc
      _ = ∑ c ∈ s, (if K (Pi.single c 1) r ≠ 0 then (1 : ZMod 2) else 0) :=
        Finset.sum_congr rfl fun c _ => bit _
      _ = _ := Finset.sum_boole _ _
      _ = 0 := by
        obtain ⟨k,hk⟩ := even r
        rw [hk,Nat.cast_add]
        exact (by decide : ∀ z : ZMod 2, z + z = 0) _

set_option maxHeartbeats 1200000 in
/-- A missing unit column forces a weight-two row and hence a weight-two column. -/
theorem apex_schur_double_column [Fintype V] (G : SimpleGraph V)
    (m : IsOrderMinimalCounterexample G) (x : V)
    (cubic : ∀ v, v ≠ x → Nat.card (G.neighborSet v) = 3)
    (W U : Set V) (hW : G.IsIndepSet W) (hU : G.IsIndepSet U)
    (dis : Disjoint W U) (cover : W ∪ U = ({x} : Set V)ᶜ) :
    let T := fun u : U => G.Adj u.val x
    let S := fun w : W => G.Adj w.val x
    let adj := fun (u : U) (w : W) => G.Adj u.val w.val
    let inv := ordinary_adjacency_bijective G m x cubic W U hW hU dis cover
    let K := boundarySchur adj T S inv
    ∃ (t : {u // T u}) (c : {w // S w}), K (Pi.single c 1) t ≠ 0 ∧
      (Finset.univ.filter fun j => K (Pi.single j 1) t ≠ 0).card = 2 := by
  classical
  intro T S adj inv K
  let E := fun (r : {u // T u}) (c : {w // S w}) => K (Pi.single c 1) r ≠ 0
  obtain ⟨t,missing⟩ := apex_missing_unit_column G m x cubic W U hW hU dis cover
  let row := Finset.univ.filter (E t)
  have width := apex_schur_row_weight G m x cubic W U hW hU dis cover t
  change row.card = 1 ∨ row.card = 2 at width
  have two : row.card = 2 := by
    rcases width with one|h
    · obtain ⟨c,hc⟩ := Finset.card_eq_one.mp one
      have support := apex_schur_singleton_row_isolated G m x cubic W U hW hU dis cover t c hc
      exfalso
      apply missing c
      funext r
      have test : r ∈ bitSupport (K (Pi.single c 1)) ↔ r = t := by rw [support,Finset.mem_singleton]
      by_cases hit : r = t
      · have ne := (Finset.mem_filter.mp (test.mpr hit)).2
        subst r
        simpa using (by decide : ∀ z : ZMod 2, z ≠ 0 → z = 1) _ ne
      · have z : K (Pi.single c 1) r = 0 := by
          by_contra nz
          exact hit (test.mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _,nz⟩))
        simpa [hit] using z
    · exact h
  obtain ⟨c,hc⟩ := Finset.card_pos.mp (show 0 < row.card by omega)
  exact ⟨t,c,(Finset.mem_filter.mp hc).2,two⟩

set_option maxHeartbeats 1200000 in
/-- The Schur boundary operator has a nonzero kernel vector. -/
theorem apex_schur_singular [Fintype V] (G : SimpleGraph V)
    (m : IsOrderMinimalCounterexample G) (x : V)
    (cubic : ∀ v, v ≠ x → Nat.card (G.neighborSet v) = 3)
    (W U : Set V) (hW : G.IsIndepSet W) (hU : G.IsIndepSet U)
    (dis : Disjoint W U) (cover : W ∪ U = ({x} : Set V)ᶜ) :
    let T := fun u : U => G.Adj u.val x
    let S := fun w : W => G.Adj w.val x
    let adj := fun (u : U) (w : W) => G.Adj u.val w.val
    let inv := ordinary_adjacency_bijective G m x cubic W U hW hU dis cover
    let K := boundarySchur adj T S inv
    ∃ d ≠ 0, K d = 0 := by
  classical
  intro T S adj inv K
  let E := fun (r : {u // T u}) (c : {w // S w}) => K (Pi.single c 1) r ≠ 0
  obtain ⟨t,c,hit,two⟩ := apex_schur_double_column G m x cubic W U hW hU dis cover
  let H := incidenceGraph (cycleIncidence E)
  let v : {u // T u} ⊕ {w // S w} := .inl t
  let D := H.connectedComponentMk v
  have edge : H.Adj v (.inr c) := ⟨hit,by
    convert two using 1
    congr 1
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    rfl⟩
  obtain ⟨s,used,_,even⟩ := component_even_columns E
    (apex_schur_weight_agreement G m x cubic W U hW hU dis cover) D v rfl ⟨Sum.inr c,edge⟩
  apply even_columns_kernel K s used
  intro r
  let b := @Finset.filter _ (E r) (fun j => Classical.propDecidable (E r j)) s
  apply (show ∀ a : Finset {w // S w}, a = b → Even a.card from fun _ eq => eq ▸ even r)
  ext c
  simp only [b,Finset.mem_filter]
  rfl

end Erdos64.EightNeighborApex
