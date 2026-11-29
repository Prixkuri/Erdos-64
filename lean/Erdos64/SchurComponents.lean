import Erdos64.SchurMatching
import Mathlib.Combinatorics.SimpleGraph.Matching

namespace Erdos64.EightNeighborApex

open SimpleGraph
open scoped Classical

variable {R C : Type*}

def incidenceGraph (E : R → C → Prop) : SimpleGraph (R ⊕ C) where
  Adj
    | .inl r, .inr c | .inr c, .inl r => E r c
    | _, _ => False
  symm := by rintro (r|c) (s|d) <;> exact id
  loopless := by rintro (r|c) <;> exact id

private theorem row_count [Fintype C] (E : R → C → Prop) (r : R) :
    ((incidenceGraph E).neighborSet (.inl r)).ncard = (Finset.univ.filter (E r)).card := by
  classical
  have eq : (incidenceGraph E).neighborSet (.inl r) =
      Sum.inr '' (↑(Finset.univ.filter (E r)) : Set C) := by
    ext v
    cases v <;> simp [incidenceGraph, SimpleGraph.neighborSet, Set.mem_image]
  rw [eq, Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_coe_finset]

private theorem col_count [Fintype R] (E : R → C → Prop) (c : C) :
    ((incidenceGraph E).neighborSet (.inr c)).ncard = (Finset.univ.filter fun r => E r c).card := by
  classical
  have eq : (incidenceGraph E).neighborSet (.inr c) =
      Sum.inl '' (↑(Finset.univ.filter fun r => E r c) : Set R) := by
    ext v
    cases v <;> simp [incidenceGraph, SimpleGraph.neighborSet, Set.mem_image]
  rw [eq, Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_coe_finset]

/-- Retain precisely the entries belonging to weight-two rows. -/
noncomputable def cycleIncidence [Fintype C] (E : R → C → Prop) (r : R) (c : C) : Prop :=
  E r c ∧ (Finset.univ.filter (E r)).card = 2

def WeightAgreement [Fintype R] [Fintype C] (E : R → C → Prop) : Prop :=
  ∀ r c, E r c →
    ((Finset.univ.filter (E r)).card = 2 ↔ (Finset.univ.filter fun i => E i c).card = 2)

theorem residual_isCycles [Fintype R] [Fintype C] (E : R → C → Prop)
    (agree : WeightAgreement E) :
    (incidenceGraph (cycleIncidence E)).IsCycles := by
  classical
  rintro (r|c) ⟨v,hv⟩
  · cases v with
    | inl s => exact False.elim hv
    | inr c =>
      change cycleIncidence E r c at hv
      rw [row_count]
      have eq : cycleIncidence E r = E r := by funext d; exact propext ⟨And.left, fun h => ⟨h,hv.2⟩⟩
      rw [eq]
      exact hv.2
  · cases v with
    | inr d => exact False.elim hv
    | inl r =>
      change cycleIncidence E r c at hv
      have two := (agree r c hv.1).mp hv.2
      have same (i : R) : cycleIncidence E i c ↔ E i c :=
        ⟨And.left, fun h => ⟨h,(agree i c h).mpr two⟩⟩
      rw [col_count]
      simpa only [same] using two

open ShortCycleReductions

set_option maxHeartbeats 1200000 in
/-- At a nonzero boundary entry, both ends have weight two together. -/
theorem apex_schur_weight_agreement [Fintype V] (G : SimpleGraph V)
    (m : IsOrderMinimalCounterexample G) (x : V)
    (cubic : ∀ v, v ≠ x → Nat.card (G.neighborSet v) = 3)
    (W U : Set V) (hW : G.IsIndepSet W) (hU : G.IsIndepSet U)
    (dis : Disjoint W U) (cover : W ∪ U = ({x} : Set V)ᶜ) :
    let T := fun u : U => G.Adj u.val x
    let S := fun w : W => G.Adj w.val x
    let adj := fun (u : U) (w : W) => G.Adj u.val w.val
    let K := boundarySchur adj T S (ordinary_adjacency_bijective G m x cubic W U hW hU dis cover)
    let E := fun (r : {u // T u}) (c : {w // S w}) => K (Pi.single c 1) r ≠ 0
    WeightAgreement E := by
  classical
  intro T S adj K E
  intro r c hit
  let row := Finset.univ.filter (E r)
  let col := Finset.univ.filter fun i => E i c
  have hr := apex_schur_row_weight G m x cubic W U hW hU dis cover r
  have hc := apex_schur_column_weight G m x cubic W U hW hU dis cover c
  change row.card = 1 ∨ row.card = 2 at hr
  change col.card = 1 ∨ col.card = 2 at hc
  suffices localAgreement : row.card = 2 ↔ col.card = 2 by
    apply (show ∀ (a : Finset {w // S w}) (b : Finset {u // T u}), a = row → b = col →
      (a.card = 2 ↔ b.card = 2) from fun _ _ ha hb => ha ▸ hb ▸ localAgreement)
    · ext j; simp [row]
    · ext i; simp [col]
  have memR : c ∈ row := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hit⟩
  have memC : r ∈ col := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hit⟩
  constructor
  · intro two
    rcases hc with one|h
    · obtain ⟨i,hi⟩ := Finset.card_eq_one.mp one
      rw [hi,Finset.mem_singleton] at memC
      subst i
      have paired := apex_schur_singleton_isolated G m x cubic W U hW hU dis cover c r hi
      change row = {c} at paired
      simp [paired] at two
    · exact h
  · intro two
    rcases hr with one|h
    · obtain ⟨j,hj⟩ := Finset.card_eq_one.mp one
      rw [hj,Finset.mem_singleton] at memR
      subst j
      have paired := apex_schur_singleton_row_isolated G m x cubic W U hW hU dis cover r c hj
      change col = {r} at paired
      simp [paired] at two
    · exact h

set_option maxHeartbeats 1200000 in
/-- Every nontrivial residual component is spanned by a single cycle. -/
theorem apex_schur_cycle_components [Fintype V] (G : SimpleGraph V)
    (m : IsOrderMinimalCounterexample G) (x : V)
    (cubic : ∀ v, v ≠ x → Nat.card (G.neighborSet v) = 3)
    (W U : Set V) (hW : G.IsIndepSet W) (hU : G.IsIndepSet U)
    (dis : Disjoint W U) (cover : W ∪ U = ({x} : Set V)ᶜ) :
    let T := fun u : U => G.Adj u.val x
    let S := fun w : W => G.Adj w.val x
    let adj := fun (u : U) (w : W) => G.Adj u.val w.val
    let K := boundarySchur adj T S (ordinary_adjacency_bijective G m x cubic W U hW hU dis cover)
    let E := fun (r : {u // T u}) (c : {w // S w}) => K (Pi.single c 1) r ≠ 0
    let H := incidenceGraph (cycleIncidence E)
    ∀ (D : H.ConnectedComponent) (v), v ∈ D.supp → (H.neighborSet v).Nonempty →
      ∃ p : H.Walk v v, p.IsCycle ∧ p.toSubgraph.verts = D.supp := by
  classical
  intro T S adj K E H D v hv hn
  apply SimpleGraph.IsCycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp _ hv hn
  apply @residual_isCycles {u // T u} {w // S w} (inferInstance : Fintype {u // T u}) (inferInstance : Fintype {w // S w}) E
  exact apex_schur_weight_agreement G m x cubic W U hW hU dis cover

end Erdos64.EightNeighborApex
