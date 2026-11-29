import Erdos64.SchurComponents

namespace Erdos64.EightNeighborApex
open SimpleGraph
open scoped Classical

variable {R C : Type*} [Fintype R] [Fintype C]

/-- The columns of positive residual degree in one component form an even
incidence set in the original matrix, including at deleted matching rows. -/
theorem component_even_columns (E : R → C → Prop)
    (agree : WeightAgreement E)
    (D : (incidenceGraph (cycleIncidence E)).ConnectedComponent)
    (v) (hv : v ∈ D.supp) (hn : ((incidenceGraph (cycleIncidence E)).neighborSet v).Nonempty) :
    ∃ s : Finset C, s.Nonempty ∧ (∀ c ∈ s, Sum.inr c ∈ D.supp) ∧
      ∀ r, Even (s.filter (E r)).card := by
  classical
  let H := incidenceGraph (cycleIncidence E)
  let s := Finset.univ.filter fun c => Sum.inr c ∈ D.supp ∧
    (Finset.univ.filter fun r => E r c).card = 2
  have member (c : C) : c ∈ s ↔ Sum.inr c ∈ D.supp ∧
      (Finset.univ.filter fun r => E r c).card = 2 := by simp [s]
  refine ⟨s, ?_, fun c h => ((member c).mp h).1, ?_⟩
  · obtain ⟨w, hw⟩ := hn

    have ww := D.mem_supp_of_adj_mem_supp hv hw
    cases v with
    | inl r =>
      cases w with
      | inl t => exact False.elim hw
      | inr c =>
        change cycleIncidence E r c at hw
        exact ⟨c,(member c).mpr ⟨ww,(agree r c hw.1).mp hw.2⟩⟩
    | inr c =>
      cases w with
      | inr d => exact False.elim hw
      | inl r =>
        change cycleIncidence E r c at hw
        exact ⟨c,(member c).mpr ⟨hv,(agree r c hw.1).mp hw.2⟩⟩
  · intro r
    by_cases hits : (s.filter (E r)).Nonempty
    · obtain ⟨c,hc⟩ := hits
      obtain ⟨sc,rc⟩ := Finset.mem_filter.mp hc
      obtain ⟨dc,cc⟩ := (member c).mp sc
      have rr := (agree r c rc).mpr cc
      have dr := D.mem_supp_of_adj_mem_supp dc
        (show H.Adj (.inr c) (.inl r) from ⟨rc,rr⟩)
      have allCols : s.filter (E r) = Finset.univ.filter (E r) := by
        ext j
        simp only [Finset.mem_filter,Finset.mem_univ,true_and]
        refine ⟨And.right,fun h => ⟨(member j).mpr ⟨?_,(agree r j h).mp rr⟩,h⟩⟩
        exact D.mem_supp_of_adj_mem_supp dr (show H.Adj (.inl r) (.inr j) from ⟨h,rr⟩)
      rw [allCols,rr]
      decide
    · simp [Finset.not_nonempty_iff_eq_empty.mp hits]

private def readColumn : R ⊕ C → Option C := Sum.elim (fun _ => none) some

private def side : R ⊕ C → Nat := Sum.elim (fun _ => 0) (fun _ => 1)

private theorem alternating_length (E : R → C → Prop) {v w}
    (p : (incidenceGraph E).Walk v w) :
    2 * (p.support.tail.filterMap readColumn).length + side v = p.length + side w := by
  induction p with
  | nil => simp
  | @cons u v w h p ih =>
    rw [Walk.support_cons, List.tail_cons, p.support_eq_cons, Walk.length_cons]
    cases u <;> cases v <;> try exact False.elim h
    all_goals simp [readColumn,side] at ih ⊢ <;> omega

/-- In a closed alternating walk, the distinct columns it visits occupy at
most half its steps. Repeated visits are permitted. -/
theorem twice_columns_le_length (E : R → C → Prop) {v}
    (p : (incidenceGraph E).Walk v v) (hn : ¬p.Nil)
    (s : Finset C) (mem : ∀ c ∈ s, Sum.inr c ∈ p.toSubgraph.verts) :
    2*s.card ≤ p.length := by
  classical
  let visits := p.support.tail.filterMap readColumn
  have subset : s ⊆ visits.toFinset := by
    intro c hc
    have seen := p.mem_verts_toSubgraph.mp (mem c hc)
    rw [p.support_eq_cons, List.mem_cons] at seen
    have tail : Sum.inr c ∈ p.support.tail := seen.elim
      (fun h => h ▸ p.end_mem_tail_support hn) id
    exact List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨Sum.inr c,tail,rfl⟩)
  have cap := (Finset.card_le_card subset).trans visits.toFinset_card_le
  have steps := alternating_length E p
  change 2*visits.length + side v = p.length + side v at steps
  omega

open ShortCycleReductions

set_option maxHeartbeats 1200000 in
/-- Every nontrivial residual boundary component is spanned by a cycle of length at least eight. -/
theorem apex_schur_long_cycle_components [Fintype V] (G : SimpleGraph V)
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
      ∃ p : H.Walk v v, p.IsCycle ∧ p.toSubgraph.verts = D.supp ∧ 8 ≤ p.length := by
  classical
  intro T S adj K E H D v hv hn
  obtain ⟨p,hp,verts⟩ := apex_schur_cycle_components G m x cubic W U hW hU dis cover D v hv hn
  obtain ⟨s,used,inside,parity⟩ := component_even_columns E
    (apex_schur_weight_agreement G m x cubic W U hW hU dis cover) D v hv hn
  have four := apex_schur_four_columns G m x cubic W U hW hU dis cover s used
  have cap := twice_columns_le_length (cycleIncidence E) p hp.not_nil s
    (fun c hc => verts.symm ▸ inside c hc)
  have bound : 4 ≤ s.card := four (by
    intro r
    let b := @Finset.filter _ (E r) (fun j => Classical.propDecidable (E r j)) s
    apply (show ∀ a : Finset {w // S w}, a = b → Even a.card from fun _ eq => eq ▸ parity r)
    ext j
    simp only [b, Finset.mem_filter]
    rfl)
  exact ⟨p,hp,verts,by omega⟩

end Erdos64.EightNeighborApex
