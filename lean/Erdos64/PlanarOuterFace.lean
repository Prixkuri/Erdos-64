import Erdos64.PlanarPortAccess
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.NormedSpace.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Algebra.Module.LocallyConvex

namespace Erdos64.PlanarSixHub

open Set

variable {V : Type*} {G : SimpleGraph V}

namespace CurveEmbedding

/-- Apply an injective coordinate change, continuous on the occupied set. -/
def reembed (E : CurveEmbedding G) (f : (ℝ × ℝ) → ℝ × ℝ)
    (inj : Function.Injective f) (cont : ContinuousOn f E.trace) : CurveEmbedding G where
  point := f ∘ E.point
  injective := inj.comp E.injective
  arc := fun _ _ e ↦ f ∘ E.arc e
  continuousOn := fun u v e ↦ cont.comp (E.continuousOn e) fun t ht ↦
    Or.inr (mem_iUnion.mpr ⟨⟨(u, v), e⟩, ⟨t, ht, rfl⟩⟩)
  injOn := fun _ _ e _ hs _ ht eq ↦ E.injOn e hs ht (inj eq)
  start := fun _ _ e ↦ congrArg f (E.start e)
  finish := fun _ _ e ↦ congrArg f (E.finish e)
  reverse := fun _ _ e _ ht ↦ congrArg f (E.reverse e ht)
  avoidsVertex := by
    intro _ _ e w
    rintro ⟨t, ht, eq⟩
    exact E.avoidsVertex e w ⟨t, ht, inj eq⟩
  disjointInterior := by
    intro _ _ _ _ e g distinct
    refine disjoint_left.mpr ?_
    rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, eq⟩
    exact disjoint_left.mp (E.disjointInterior e g distinct) ⟨s, hs, rfl⟩ ⟨t, ht, inj eq⟩

theorem trace_reembed (E : CurveEmbedding G) (f : (ℝ × ℝ) → ℝ × ℝ)
    (inj : Function.Injective f) (cont : ContinuousOn f E.trace) :
    (E.reembed f inj cont).trace = f '' E.trace := by
  simp only [trace, reembed, image_union, image_iUnion, image_image, ← range_comp, Function.comp_apply]

end CurveEmbedding

private theorem punctured_complex_ball {r : ℝ} (hr : 0 < r) :
    IsPreconnected (Metric.ball (0 : ℂ) r \ {0}) := by
  let h := OpenPartialHomeomorph.univBall (0 : ℂ) r
  have source (q : ℂ) : q ∈ h.source := by simp [h]
  have target : h.target = Metric.ball 0 r := OpenPartialHomeomorph.univBall_target _ hr
  have zero : h 0 = 0 := by simp [h]
  have im : h '' ({0}ᶜ : Set ℂ) = Metric.ball 0 r \ {0} := by
    ext q
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨target ▸ h.map_source (source x), fun eq ↦ hx ?_⟩
      exact h.injOn (source x) (source 0) (eq.trans zero.symm)
    · intro hq
      have tq : q ∈ h.target := target.symm ▸ hq.1
      refine ⟨h.symm q, ?_, h.right_inv tq⟩
      intro eq
      change h.symm q = 0 at eq
      exact hq.2 ((h.right_inv tq).symm.trans ((congrArg h eq).trans zero))
  rw [← im]
  exact (isConnected_compl_singleton_of_one_lt_rank
    (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) (0 : ℂ)).isPreconnected.image _
      (OpenPartialHomeomorph.continuous_univBall _ _).continuousOn

private theorem isPreconnected_puncture {X : Type*} [TopologicalSpace X] [T1Space X]
    {F N : Set X} {z : X} (conn : IsPreconnected F) (hz : z ∈ F)
    (openN : IsOpen N) (near : z ∈ N) (sub : N ⊆ F)
    (punctured : IsPreconnected (N \ {z})) :
    IsPreconnected (F \ {z}) := by
  rw [isPreconnected_iff_subset_of_disjoint]
  intro U W hU hW cover disj
  have apart {p : X} (hp : p ∈ F \ {z}) (hu : p ∈ U) (hw : p ∈ W) : False := by
    have : p ∈ (F \ {z}) ∩ (U ∩ W) := ⟨hp, hu, hw⟩
    simp only [disj, mem_empty_iff_false] at this
  have side := isPreconnected_iff_subset_of_disjoint.mp punctured U W hU hW
    (fun _ h ↦ cover ⟨sub h.1, h.2⟩) (eq_empty_iff_forall_notMem.mpr fun _ h ↦
      apart ⟨sub h.1.1, h.1.2⟩ h.2.1 h.2.2)
  have extend {A B : Set X} (hA : IsOpen A) (hB : IsOpen B)
      (cov : F \ {z} ⊆ A ∪ B)
      (sep : ∀ p ∈ F \ {z}, p ∈ A → p ∈ B → False) (incl : N \ {z} ⊆ A) :
      F \ {z} ⊆ A := by
    have cov' : F ⊆ (A ∪ N) ∪ (B \ {z}) := by
      intro p hp
      by_cases eq : p = z
      · exact Or.inl (Or.inr (eq.symm ▸ near))
      · rcases cov ⟨hp, eq⟩ with ha | hb
        · exact Or.inl (Or.inl ha)
        · exact Or.inr ⟨hb, eq⟩
    have sep' : F ∩ ((A ∪ N) ∩ (B \ {z})) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun p h ↦ ?_
      exact sep p ⟨h.1, h.2.2.2⟩
        (h.2.1.elim id fun hn ↦ incl ⟨hn, h.2.2.2⟩) h.2.2.1
    rcases isPreconnected_iff_subset_of_disjoint.mp conn _ _ (hA.union openN)
      (hB.inter isClosed_singleton.isOpen_compl) cov' sep' with all | impossible
    · intro p hp
      exact (all hp.1).elim id fun hn ↦ incl ⟨hn, hp.2⟩
    · exact ((impossible hz).2 (mem_singleton z)).elim
  rcases side with a | b
  · exact Or.inl (extend hU hW cover (fun _ hp ↦ apart hp) a)
  · exact Or.inr (extend hW hU (fun _ hp ↦ (cover hp).symm)
      (fun _ hp hw hu ↦ apart hp hu hw) b)

/-- The coordinate change that makes the specified face exterior. It maps
the punctured old face into the new exterior component. -/
theorem CurveEmbedding.exists_outer_reembedding [Finite V] (E : CurveEmbedding G)
    {z : ℝ × ℝ} (off : z ∉ E.trace) :
    ∃ (f : (ℝ × ℝ) → ℝ × ℝ) (inj : Function.Injective f)
      (cont : ContinuousOn f E.trace) (w : ℝ × ℝ) (R : ℝ),
      let D := E.reembed f inj cont
      ContinuousOn f ({z}ᶜ : Set (ℝ × ℝ)) ∧ w ∉ D.trace ∧ 0 < R ∧
      (∀ p : ℝ × ℝ, R < ‖Complex.equivRealProdCLM.symm p‖ →
        p ∈ connectedComponentIn D.traceᶜ w) ∧
      (f '' (connectedComponentIn E.traceᶜ z \ {z}) ⊆ connectedComponentIn D.traceᶜ w) ∧
      ∀ v : V, E.point v ∈ frontier (connectedComponentIn E.traceᶜ z) →
        D.point v ∈ frontier (connectedComponentIn D.traceᶜ w) := by
  let F := connectedComponentIn E.traceᶜ z
  let κ := Complex.equivRealProdCLM
  let shift (q : ℂ) := κ q + z
  let coord (p : ℝ × ℝ) := κ.symm (p - z)
  have coord_shift (q : ℂ) : coord (shift q) = q := by simp [coord, shift]
  have shift_coord (p : ℝ × ℝ) : shift (coord p) = p := by simp [coord, shift]
  have injCoord : Function.Injective coord := fun _ _ eq ↦ by
    simpa only [shift_coord] using congrArg shift eq
  have coordZero : coord z = 0 := by simp [coord]
  have contShift : Continuous shift := κ.continuous.add continuous_const
  have contCoord : Continuous coord := κ.symm.continuous.comp (continuous_id.sub continuous_const)
  let f (p : ℝ × ℝ) := κ (coord p)⁻¹
  have inj : Function.Injective f := fun _ _ eq ↦
    injCoord (inv_injective (κ.injective eq))
  have contAt (p : ℝ × ℝ) (hp : p ≠ z) : ContinuousAt f p :=
    κ.continuous.continuousAt.comp (contCoord.continuousAt.inv₀
      (fun eq ↦ hp (injCoord (eq.trans coordZero.symm))))
  have contOn : ContinuousOn f E.trace :=
    fun p hp ↦ (contAt p (fun eq ↦ off (eq ▸ hp))).continuousWithinAt
  let D := E.reembed f inj contOn
  have trace : D.trace = f '' E.trace := E.trace_reembed f inj contOn
  have openF : IsOpen F := E.trace_compact.isClosed.isOpen_compl.connectedComponentIn
  have hz : z ∈ F := mem_connectedComponentIn off
  have shiftZero : shift 0 = z := by simp [shift]
  obtain ⟨r, hr, ball⟩ := Metric.mem_nhds_iff.mp
    ((openF.preimage contShift).mem_nhds (show shift 0 ∈ F by rwa [shiftZero]))
  let N := coord ⁻¹' Metric.ball 0 r
  have openN : IsOpen N := Metric.isOpen_ball.preimage contCoord
  have near : z ∈ N := by
    change coord z ∈ Metric.ball (0 : ℂ) r
    rw [coordZero]
    exact Metric.mem_ball_self hr
  have sub : N ⊆ F := fun p hp ↦ by
    have mem : shift (coord p) ∈ F := ball hp
    simpa only [shift_coord] using mem
  have punctured : IsPreconnected (N \ {z}) := by
    have im : shift '' (Metric.ball 0 r \ {0}) = N \ {z} := by
      ext p
      constructor
      · rintro ⟨q, hq, rfl⟩
        refine ⟨by simpa only [N, mem_preimage, coord_shift] using hq.1, ?_⟩
        intro eq
        exact hq.2 ((coord_shift q).symm.trans ((congrArg coord eq).trans coordZero))
      · intro hp
        exact ⟨coord p, ⟨hp.1, fun eq ↦ hp.2
          ((shift_coord p).symm.trans ((congrArg shift eq).trans shiftZero))⟩, shift_coord p⟩
    rw [← im]
    exact (punctured_complex_ball hr).image _ contShift.continuousOn
  have imageConn : IsPreconnected (f '' (F \ {z})) :=
    (isPreconnected_puncture isPreconnected_connectedComponentIn hz openN near sub punctured).image _
      (fun p hp ↦ (contAt p hp.2).continuousWithinAt)
  have imageOff : f '' (F \ {z}) ⊆ D.traceᶜ := by
    rintro _ ⟨p, hp, rfl⟩ h
    rw [trace] at h
    obtain ⟨q, hq, eq⟩ := h
    exact (connectedComponentIn_subset _ _ hp.1) (inj eq ▸ hq)
  have exterior (p : ℝ × ℝ) (far : r⁻¹ < ‖κ.symm p‖) : p ∈ f '' (F \ {z}) := by
    let q := κ.symm p
    have positive : 0 < ‖q‖ := (inv_pos.mpr hr).trans far
    have qne : q ≠ 0 := norm_pos_iff.mp positive
    have small : q⁻¹ ∈ Metric.ball (0 : ℂ) r := by
      rw [Metric.mem_ball, dist_zero_right, norm_inv]
      exact (inv_lt_comm₀ positive hr).2 far
    refine ⟨shift q⁻¹, ⟨ball small, ?_⟩, ?_⟩
    · intro eq
      exact qne (inv_eq_zero.mp ((coord_shift _).symm.trans
        ((congrArg coord eq).trans coordZero)))
    · simp [f, coord_shift, q]
  let w := κ ((r⁻¹ + 1 : ℝ) : ℂ)
  have farW : r⁻¹ < ‖κ.symm w‖ := by
    simp only [w, ContinuousLinearEquiv.symm_apply_apply, Complex.norm_real, Real.norm_eq_abs]
    exact (lt_add_one _).trans_le (le_abs_self _)
  have inW := exterior w farW
  have subOuter := imageConn.subset_connectedComponentIn inW imageOff
  refine ⟨f, inj, contOn, w, r⁻¹, fun p hp ↦ (contAt p hp).continuousWithinAt,
    imageOff inW, inv_pos.mpr hr, fun p hp ↦ subOuter (exterior p hp), subOuter, ?_⟩
  intro v front
  have hvTrace : E.point v ∈ E.trace := Or.inl (mem_range_self v)
  have vz : E.point v ≠ z := fun eq ↦ off (eq ▸ hvTrace)
  have nearOld : E.point v ∈ closure (F \ {z}) := by
    have close : E.point v ∈ closure F := frontier_subset_closure front
    rw [mem_closure_iff_nhds] at close ⊢
    intro U hU
    have exclude : ({z}ᶜ : Set (ℝ × ℝ)) ∈ nhds (E.point v) :=
      isClosed_singleton.isOpen_compl.mem_nhds vz
    obtain ⟨q, ⟨hqU, hqz⟩, hqF⟩ := close _ (Filter.inter_mem hU exclude)
    exact ⟨q, hqU, ⟨hqF, hqz⟩⟩
  have nearNew : f (E.point v) ∈ closure (f '' (F \ {z})) :=
    (contAt _ vz).continuousWithinAt.mem_closure_image nearOld
  rw [frontier]
  exact ⟨closure_mono subOuter (show D.point v ∈ _ from nearNew),
    fun h ↦ (connectedComponentIn_subset _ _ (interior_subset h))
      (show D.point v ∈ D.trace from Or.inl (mem_range_self v))⟩

/-- Make the chosen face the exterior by taking the complex reciprocal with
pole at an interior point of that face. Every vertex on the old face boundary
is on the boundary of the new exterior component. The latter contains the
entire exterior of a Euclidean disk. -/
theorem CurveEmbedding.exists_outer_face [Finite V] (E : CurveEmbedding G)
    {z : ℝ × ℝ} (off : z ∉ E.trace) :
    ∃ (D : CurveEmbedding G) (w : ℝ × ℝ) (R : ℝ), w ∉ D.trace ∧ 0 < R ∧
      (∀ p : ℝ × ℝ, R < ‖Complex.equivRealProdCLM.symm p‖ →
        p ∈ connectedComponentIn D.traceᶜ w) ∧
      ∀ v : V, E.point v ∈ frontier (connectedComponentIn E.traceᶜ z) →
        D.point v ∈ frontier (connectedComponentIn D.traceᶜ w) := by
  obtain ⟨f, inj, cont, w, R, _, hw, hR, exterior, _, boundary⟩ :=
    E.exists_outer_reembedding off
  exact ⟨E.reembed f inj cont, w, R, hw, hR, exterior, boundary⟩

/-- Carry a disjoint family of access arcs to the new outer face. Each arc is
shortened near its port before applying the coordinate change, to avoid the pole. -/
theorem CurveEmbedding.exists_outer_face_with_access [Finite V] (E : CurveEmbedding G)
    {ι : Type*} (port : ι → V) {z : ℝ × ℝ} (off : z ∉ E.trace)
    (arc : ι → ℝ → ℝ × ℝ)
    (access : ∀ i, ContinuousOn (arc i) (Icc 0 1) ∧ InjOn (arc i) (Icc 0 1) ∧
      arc i 0 = E.point (port i) ∧ arc i '' Ioc 0 1 ⊆ connectedComponentIn E.traceᶜ z)
    (disjoint : Pairwise (fun i j ↦ Disjoint (arc i '' Icc 0 1) (arc j '' Icc 0 1))) :
    ∃ (D : CurveEmbedding G) (w : ℝ × ℝ) (R : ℝ) (out : ι → ℝ → ℝ × ℝ),
      w ∉ D.trace ∧ 0 < R ∧
      (∀ p : ℝ × ℝ, R < ‖Complex.equivRealProdCLM.symm p‖ →
        p ∈ connectedComponentIn D.traceᶜ w) ∧
      (∀ i, ContinuousOn (out i) (Icc 0 1) ∧ InjOn (out i) (Icc 0 1) ∧
        out i 0 = D.point (port i) ∧ out i '' Ioc 0 1 ⊆ connectedComponentIn D.traceᶜ w) ∧
      Pairwise (fun i j ↦ Disjoint (out i '' Icc 0 1) (out j '' Icc 0 1)) := by
  obtain ⟨f, inj, cont, w, R, contOff, hw, pos, exterior, face, _⟩ :=
    E.exists_outer_reembedding off
  have short (i : ι) : ∃ t ∈ Ioc (0 : ℝ) 1, MapsTo (arc i) (Icc 0 t) {z}ᶜ := by
    have hz : arc i 0 ≠ z := by
      rw [(access i).2.2.1]
      exact fun eq ↦ off (Or.inl ⟨port i, eq⟩)
    exact exists_short_initial_interval (access i).1 isClosed_singleton.isOpen_compl hz
  choose t ht avoid using short
  let out := fun i (s : ℝ) ↦ f (arc i (s * t i))
  have scale (i : ι) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : s * t i ∈ Icc (0 : ℝ) (t i) :=
    ⟨mul_nonneg hs.1 (ht i).1.le, mul_le_of_le_one_left (ht i).1.le hs.2⟩
  have unit (i : ι) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : s * t i ∈ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc_right (ht i).2 (scale i hs)
  refine ⟨E.reembed f inj cont, w, R, out, hw, pos, exterior, ?_, ?_⟩
  · intro i
    obtain ⟨continuity, injective, start, enters⟩ := access i
    refine ⟨contOff.comp (continuity.comp (continuous_id.mul continuous_const).continuousOn
      (fun _ hs ↦ unit i hs)) (fun _ hs ↦ avoid i (scale i hs)), ?_, ?_, ?_⟩
    · intro a ha b hb eq
      exact mul_right_cancel₀ (ht i).1.ne' (injective (unit i ha) (unit i hb) (inj eq))
    · simp [out, reembed, start]
    · rintro _ ⟨s, hs, rfl⟩
      have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
      exact face ⟨_, ⟨enters ⟨s * t i, ⟨mul_pos hs.1 (ht i).1, (unit i hs').2⟩, rfl⟩,
        avoid i (scale i hs')⟩, rfl⟩
  · intro i j ne
    refine disjoint_left.mpr ?_
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, eq⟩
    exact disjoint_left.mp (disjoint ne) ⟨a * t i, unit i ha, rfl⟩
      ⟨b * t j, unit j hb, inj eq⟩

/-- Make a specified face exterior while giving all its distinct bivalent
ports pairwise disjoint simple initial arcs in the reembedded drawing. -/
theorem CurveEmbedding.exists_outer_face_with_bivalent_access
    [Fintype V] [DecidableRel G.Adj] (E : CurveEmbedding G)
    {ι : Type*} [Finite ι] (port : ι ↪ V) (degree : ∀ i, G.degree (port i) = 2)
    {z : ℝ × ℝ} (off : z ∉ E.trace)
    (front : ∀ i, E.point (port i) ∈ frontier (connectedComponentIn E.traceᶜ z)) :
    ∃ (D : CurveEmbedding G) (w : ℝ × ℝ) (R : ℝ) (out : ι → ℝ → ℝ × ℝ),
      w ∉ D.trace ∧ 0 < R ∧
      (∀ p : ℝ × ℝ, R < ‖Complex.equivRealProdCLM.symm p‖ →
        p ∈ connectedComponentIn D.traceᶜ w) ∧
      (∀ i, ContinuousOn (out i) (Icc 0 1) ∧ InjOn (out i) (Icc 0 1) ∧
        out i 0 = D.point (port i) ∧ out i '' Ioc 0 1 ⊆ connectedComponentIn D.traceᶜ w) ∧
      Pairwise (fun i j ↦ Disjoint (out i '' Icc 0 1) (out j '' Icc 0 1)) := by
  obtain ⟨arc, access, disjoint⟩ := E.exists_disjoint_bivalent_face_access port degree front
  exact E.exists_outer_face_with_access port off arc access disjoint

/-- Start an access arc along each of several different embedded edges.
Truncating before their far endpoints allows those endpoints to coincide. -/
theorem CurveEmbedding.initial_edge_access (E : CurveEmbedding G) {ι : Type*}
    (port : ι ↪ V) (tip : ι → V) (edge : ∀ i, G.Adj (port i) (tip i))
    (different : Pairwise (fun i j ↦ DistinctEdges (port i) (tip i) (port j) (tip j)))
    {F : Set (ℝ × ℝ)} (enters : ∀ i, E.arc (edge i) '' Ioo 0 1 ⊆ F) :
    ∃ arc : ι → ℝ → ℝ × ℝ,
      (∀ i, ContinuousOn (arc i) (Icc 0 1) ∧ InjOn (arc i) (Icc 0 1) ∧
        arc i 0 = E.point (port i) ∧ arc i '' Ioc 0 1 ⊆ F) ∧
      Pairwise (fun i j ↦ Disjoint (arc i '' Icc 0 1) (arc j '' Icc 0 1)) := by
  let arc (i : ι) (t : ℝ) := E.arc (edge i) (t / 2)
  have scale {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : t / 2 ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have inner {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) : t / 2 ∈ Ioo (0 : ℝ) 1 :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have start (i : ι) : arc i 0 = E.point (port i) := by
    simpa [arc] using E.start (edge i)
  refine ⟨arc, ?_, ?_⟩
  · intro i
    refine ⟨(E.continuousOn (edge i)).comp (continuous_id.div_const 2).continuousOn
      (fun _ ht ↦ scale ht), ?_, start i, ?_⟩
    · intro a ha b hb eq
      have h := E.injOn (edge i) (scale ha) (scale hb) eq
      linarith
    · rintro _ ⟨s, hs, rfl⟩
      exact enters i ⟨s / 2, inner hs, rfl⟩
  · intro i j ne
    refine disjoint_left.mpr ?_
    rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, eq⟩
    rcases eq_or_lt_of_le hs.1 with zeroS | posS <;>
      rcases eq_or_lt_of_le ht.1 with zeroT | posT
    · rw [← zeroS, ← zeroT, start, start] at eq
      exact ne (port.injective (E.injective eq.symm))
    · rw [← zeroS, start] at eq
      exact E.avoidsVertex (edge j) (port i) ⟨t / 2, inner ⟨posT, ht.2⟩, eq⟩
    · rw [← zeroT, start] at eq
      exact E.avoidsVertex (edge i) (port j) ⟨s / 2, inner ⟨posS, hs.2⟩, eq.symm⟩
    · exact disjoint_left.mp (E.disjointInterior (edge i) (edge j) (different ne))
        ⟨s / 2, inner ⟨posS, hs.2⟩, rfl⟩ ⟨t / 2, inner ⟨posT, ht.2⟩, eq⟩

end Erdos64.PlanarSixHub
