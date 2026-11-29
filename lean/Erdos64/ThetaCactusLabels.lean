import Erdos64.ThetaCactusForest
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Probability.Independence.Basic

namespace Erdos64
open SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- An edge is deleted exactly when it minimizes the label on the eligible
edges of some cycle. Neither a starting vertex nor an orientation is used. -/
def cactusLabelCuts (G : SimpleGraph V) (marks : Set V) (label : Sym2 V → ℝ) :
    Set (Sym2 V) := {e | ∃ s : CactusCycleSet G, e ∈ s.val ∧ UnmarkedEdge marks e ∧
      ∀ f ∈ s.val, UnmarkedEdge marks f → label e ≤ label f}

/-- On a fixed countable graph, each deletion event is measurable in the labels. -/
theorem measurableSet_cactusLabelCuts [Countable V] (marks : Set V) (e : Sym2 V) :
    MeasurableSet {label : Sym2 V → ℝ | e ∈ cactusLabelCuts G marks label} := by
  classical
  let I := {s : CactusCycleSet G // e ∈ s.val ∧ UnmarkedEdge marks e}
  let J (s : I) := {f : Sym2 V // f ∈ s.val.val ∧ UnmarkedEdge marks f}
  have repr : {label : Sym2 V → ℝ | e ∈ cactusLabelCuts G marks label} =
      ⋃ s : I, ⋂ f : J s, {label : Sym2 V → ℝ | label e ≤ label f.val} := by
    ext label
    simp only [Set.mem_iUnion,Set.mem_iInter,Set.mem_setOf_eq]
    constructor
    · rintro ⟨s,he,hm,minimal⟩
      exact ⟨⟨s,he,hm⟩,fun f => minimal _ f.property.1 f.property.2⟩
    · rintro ⟨s,small⟩
      exact ⟨s.val,s.property.1,s.property.2,fun f hf hm => small ⟨f,hf,hm⟩⟩
  rw [repr]
  exact MeasurableSet.iUnion fun s => MeasurableSet.iInter fun f =>
    measurableSet_le (measurable_pi_apply e) (measurable_pi_apply f.val)

/-- With distinct labels the explicit measurable deletion rule produces
the spanning forest and satisfies the same incidence bounds. -/
theorem cactusLabelCuts_forest (free : IsEmpty (Theta G)) (marks : Set V)
    (avoid : ∀ {a b}, a ∈ marks → b ∈ marks → a ≠ b → ∀ p : G.Walk a b,
      p.IsPath → p.length ≠ 2) (label : Sym2 V → ℝ) (distinct : Function.Injective label) :
    let H := G.deleteEdges (cactusLabelCuts G marks label)
    H.IsAcyclic ∧ (∀ a b, H.Reachable a b ↔ G.Reachable a b) ∧
      (∀ a ∈ marks, H.neighborSet a = G.neighborSet a) ∧
      ∀ a, (G.neighborSet a).Finite → (G.neighborSet a).ncard ≤ 2 * (H.neighborSet a).ncard := by
  classical
  have pick (s : CactusCycleSet G) : ∃ e ∈ s.val, UnmarkedEdge marks e ∧
      ∀ f ∈ s.val, UnmarkedEdge marks f → label e ≤ label f := by
    let F := s.val.filter (UnmarkedEdge marks)
    obtain ⟨e,he,hm⟩ := cycleSet_has_unmarked marks avoid s
    obtain ⟨m,mem,minimal⟩ := F.exists_min_image label ⟨e,Finset.mem_filter.mpr ⟨he,hm⟩⟩
    exact ⟨m,(Finset.mem_filter.mp mem).1,(Finset.mem_filter.mp mem).2,
      fun f hf hm => minimal f (Finset.mem_filter.mpr ⟨hf,hm⟩)⟩
  choose cut member eligible small using pick
  have eq : cactusLabelCuts G marks label = Set.range cut := by
    ext e
    constructor
    · rintro ⟨s,he,hm,minimal⟩
      exact ⟨s,distinct (le_antisymm (small s e he hm) (minimal _ (member s) (eligible s)))⟩
    · rintro ⟨s,rfl⟩
      exact ⟨s,member s,eligible s,small s⟩
  rw [eq]
  exact cactus_forest_of_selector free marks cut member eligible

open MeasureTheory ProbabilityTheory

/-- Independent diffuse labels separate every pair of indices simultaneously. -/
theorem ae_distinct_cactus_labels {I Ω : Type*} [Countable I] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : I → Ω → ℝ)
    (meas : ∀ i, Measurable (X i))
    (indep : ∀ i j, i ≠ j → IndepFun (X i) (X j) μ)
    (diffuse : ∀ i (r : ℝ), (μ.map (X i)) {r} = 0) :
    ∀ᵐ ω ∂μ, Function.Injective (fun i => X i ω) := by
  have pair (i j : I) : ∀ᵐ ω ∂μ, X i ω = X j ω → i = j := by
    by_cases eq : i = j
    · exact Filter.Eventually.of_forall fun _ _ => eq
    have event : MeasurableSet {p : ℝ × ℝ | p.1 ≠ p.2} :=
      (measurableSet_eq_fun measurable_fst measurable_snd).compl
    have dis : ∀ᵐ p ∂(μ.map (X i)).prod (μ.map (X j)), p.1 ≠ p.2 := by
      apply (Measure.ae_prod_iff_ae_ae event).2
      apply Filter.Eventually.of_forall
      intro r
      rw [ae_iff]
      simpa [eq_comm] using diffuse j r
    rw [← (indepFun_iff_map_prod_eq_prod_map_map (meas i).aemeasurable
      (meas j).aemeasurable).mp (indep i j eq)] at dis
    exact ((ae_map_iff ((meas i).prodMk (meas j)).aemeasurable event).mp dis).mono
      fun _ ne h => (ne h).elim
  exact ((ae_all_iff.mpr fun i => ae_all_iff.mpr (pair i))).mono fun _ h _ _ eq => h _ _ eq

/-- The randomly labelled forest on a fixed countable locally finite cactus
has minimum degree two almost surely under the marked-degree hypotheses. -/
theorem ae_min_two_label_forest [Countable V] (free : IsEmpty (Theta G)) (marks : Set V)
    (finite : ∀ a, (G.neighborSet a).Finite) (degree : ∀ a, 2 ≤ (G.neighborSet a).ncard)
    (marked : ∀ a, (G.neighborSet a).ncard = 2 → a ∈ marks)
    (avoid : ∀ {a b}, a ∈ marks → b ∈ marks → a ≠ b → ∀ p : G.Walk a b,
      p.IsPath → p.length ≠ 2) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Sym2 V → Ω → ℝ)
    (meas : ∀ i, Measurable (X i)) (indep : ∀ i j, i ≠ j → IndepFun (X i) (X j) μ)
    (diffuse : ∀ i (r : ℝ), (μ.map (X i)) {r} = 0) :
    ∀ᵐ ω ∂μ, let H := G.deleteEdges (cactusLabelCuts G marks (fun e => X e ω))
      H.IsAcyclic ∧ (∀ a b, H.Reachable a b ↔ G.Reachable a b) ∧
        (∀ a ∈ marks, H.neighborSet a = G.neighborSet a) ∧ ∀ a, 2 ≤ (H.neighborSet a).ncard := by
  filter_upwards [ae_distinct_cactus_labels μ X meas indep diffuse] with ω inj
  obtain ⟨forest,reach,keep,half⟩ := cactusLabelCuts_forest free marks avoid _ inj
  refine ⟨forest,reach,keep,fun a => ?_⟩
  by_cases two : (G.neighborSet a).ncard = 2
  · rw [keep a (marked a two),two]
  · have := half a (finite a)
    have := degree a
    omega

end Erdos64
