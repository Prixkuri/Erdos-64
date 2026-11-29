import Erdos64.ThetaCactusLabels

namespace Erdos64
open SimpleGraph
variable {V Ω : Type*} [DecidableEq V]

private theorem ambient_cycle_set (G : SimpleGraph V) (s : Finset (Sym2 V)) :
    (∃ v, ∃ C : G.Walk v v, C.IsCycle ∧ C.edges.toFinset = s) ↔
    (∃ v, ∃ C : (⊤ : SimpleGraph V).Walk v v, C.IsCycle ∧ C.edges.toFinset = s) ∧
      ∀ f ∈ s, f ∈ G.edgeSet := by
  constructor
  · rintro ⟨v,C,hc,rfl⟩
    exact ⟨⟨v,C.mapLe le_top,hc.mapLe _,by simp [Walk.mapLe,Walk.edges_map]⟩,
      fun _ h => C.edges_subset_edgeSet (List.mem_toFinset.mp h)⟩
  · rintro ⟨⟨v,C,hc,rfl⟩,sub⟩
    have incl := fun f (h : f ∈ C.edges) => sub f (List.mem_toFinset.mpr h)
    exact ⟨v,C.transfer G incl,hc.transfer incl,by rw [Walk.edges_transfer]⟩

omit [DecidableEq V] in
private theorem unmarked_pair (marks : Set V) (a b : V) :
    UnmarkedEdge marks s(a,b) ↔ a ∉ marks ∧ b ∉ marks := by
  constructor
  · intro h
    exact ⟨fun ha => h a ha b rfl,fun hb => h b hb a (Sym2.eq_swap ..)⟩
  · rintro ⟨ha,hb⟩ x hx y eq
    rcases Sym2.eq_iff.mp eq with ⟨rfl,_⟩ | ⟨_,rfl⟩
    · exact ha hx
    · exact hb hx

/-- Cut decisions transport along embeddings that preserve marks and labels. -/
theorem map_mem_cactusLabelCuts {W : Type*} [DecidableEq W] {G : SimpleGraph V}
    {H : SimpleGraph W} (φ : G ↪g H) {A : Set V} {B : Set W}
    {l : Sym2 V → ℝ} {m : Sym2 W → ℝ} (marks : ∀ a, φ a ∈ B ↔ a ∈ A)
    (labels : ∀ e, m (Sym2.map φ e) = l e) {e : Sym2 V}
    (he : e ∈ cactusLabelCuts G A l) : Sym2.map φ e ∈ cactusLabelCuts H B m := by
  classical
  have unmarked (f : Sym2 V) : UnmarkedEdge B (Sym2.map φ f) ↔ UnmarkedEdge A f := by
    induction f using Sym2.ind with
    | _ a b => simp only [Sym2.map_pair_eq,unmarked_pair,marks]
  obtain ⟨s,mem,eligible,minimal⟩ := he
  obtain ⟨v,C,hc,hs⟩ := s.property
  let P := C.map φ.toHom
  have edge (f : Sym2 W) : f ∈ P.edges.toFinset ↔ ∃ d ∈ s.val, Sym2.map φ d = f := by
    rw [← hs]
    simp [P,Walk.edges_map]
  exact ⟨⟨_,φ v,P,hc.map φ.injective,rfl⟩,(edge _).mpr ⟨e,mem,rfl⟩,
    (unmarked e).mpr eligible,fun f hf hm => by
      obtain ⟨d,hd,rfl⟩ := (edge f).mp hf
      rw [labels,labels]
      exact minimal _ hd ((unmarked d).mp hm)⟩

/-- An isomorphism of marked, labelled graphs preserves every cut decision.
In particular the forest rule descends to isomorphism classes. -/
theorem iso_mem_cactusLabelCuts_iff {W : Type*} [DecidableEq W] {G : SimpleGraph V}
    {H : SimpleGraph W} (φ : G ≃g H) {A : Set V} {B : Set W}
    {l : Sym2 V → ℝ} {m : Sym2 W → ℝ} (marks : ∀ a, φ a ∈ B ↔ a ∈ A)
    (labels : ∀ e, m (Sym2.map φ e) = l e) (e : Sym2 V) :
    Sym2.map φ e ∈ cactusLabelCuts H B m ↔ e ∈ cactusLabelCuts G A l := by
  have inverse (f : Sym2 W) : Sym2.map φ (Sym2.map φ.symm f) = f := by
    induction f using Sym2.ind with
    | _ a b => simp
  have back (f : Sym2 V) : Sym2.map φ.symm (Sym2.map φ f) = f := by
    induction f using Sym2.ind with
    | _ a b => simp
  refine ⟨fun h => ?_,map_mem_cactusLabelCuts φ.toEmbedding marks labels⟩
  have revMark (b : W) : φ.symm b ∈ A ↔ b ∈ B := by simpa using (marks (φ.symm b)).symm
  have revLabel (f : Sym2 W) : l (Sym2.map φ.symm f) = m f := by
    simpa only [inverse] using (labels (Sym2.map φ.symm f)).symm
  simpa only [RelIso.coe_toRelEmbedding,back] using
    map_mem_cactusLabelCuts φ.symm.toEmbedding revMark revLabel h

variable [MeasurableSpace Ω] [Countable V]

/-- Joint measurability on a countable vertex set: adjacency, marks and edge
labels can all depend on the same sample without any independence assumption. -/
theorem measurableSet_random_cactus_cut (G : Ω → SimpleGraph V) (marks : Ω → Set V)
    (label : Ω → Sym2 V → ℝ) (adj : ∀ a b, MeasurableSet {ω | (G ω).Adj a b})
    (marked : ∀ a, MeasurableSet {ω | a ∈ marks ω}) (labels : ∀ e, Measurable (label · e))
    (e : Sym2 V) : MeasurableSet {ω | e ∈ cactusLabelCuts (G ω) (marks ω) (label ω)} := by
  classical
  have eligible (f : Sym2 V) : MeasurableSet {ω | UnmarkedEdge (marks ω) f} := by
    induction f using Sym2.ind with
    | _ a b =>
      simp_rw [unmarked_pair,Set.setOf_and]
      exact (marked a).compl.inter (marked b).compl
  have present (f : Sym2 V) : MeasurableSet {ω | f ∈ (G ω).edgeSet} :=
    Sym2.ind (fun a b => adj a b) f
  let I := {s : CactusCycleSet (⊤ : SimpleGraph V) // e ∈ s.val}
  have repr : {ω | e ∈ cactusLabelCuts (G ω) (marks ω) (label ω)} =
      ⋃ s : I, {ω | UnmarkedEdge (marks ω) e} ∩
        ⋂ f : ↥s.val.val, {ω | f.val ∈ (G ω).edgeSet} ∩
          ({ω | ¬ UnmarkedEdge (marks ω) f.val} ∪ {ω | label ω e ≤ label ω f.val}) := by
    ext ω
    simp only [Set.mem_iUnion,Set.mem_iInter,Set.mem_inter_iff,Set.mem_union,Set.mem_setOf_eq]
    constructor
    · rintro ⟨s,he,good,minimal⟩
      obtain ⟨amb,edges⟩ := (ambient_cycle_set (G ω) s.val).mp s.property
      exact ⟨⟨⟨s.val,amb⟩,he⟩,good,fun f => ⟨edges _ f.property,
        or_iff_not_imp_left.mpr fun h => minimal _ f.property (not_not.mp h)⟩⟩
    · rintro ⟨s,good,all⟩
      have graph := (ambient_cycle_set (G ω) s.val.val).mpr
        ⟨s.val.property, fun f hf => (all ⟨f,hf⟩).1⟩
      exact ⟨⟨s.val.val,graph⟩,s.property,good,
        fun f hf hm => (all ⟨f,hf⟩).2.resolve_left (not_not.mpr hm)⟩
  rw [repr]
  exact MeasurableSet.iUnion fun s => (eligible e).inter (MeasurableSet.iInter fun f =>
    (present f.val).inter ((eligible f.val).compl.union (measurableSet_le (labels e) (labels f.val))))

theorem measurableSet_random_cactus_forest_adj (G : Ω → SimpleGraph V) (marks : Ω → Set V)
    (label : Ω → Sym2 V → ℝ) (adj : ∀ a b, MeasurableSet {ω | (G ω).Adj a b})
    (marked : ∀ a, MeasurableSet {ω | a ∈ marks ω}) (labels : ∀ e, Measurable (label · e))
    (a b : V) : MeasurableSet {ω |
      ((G ω).deleteEdges (cactusLabelCuts (G ω) (marks ω) (label ω))).Adj a b} := by
  simp only [deleteEdges_adj,Set.setOf_and]
  exact (adj a b).inter (measurableSet_random_cactus_cut G marks label adj marked labels s(a,b)).compl

end Erdos64
