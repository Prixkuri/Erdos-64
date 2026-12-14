import Erdos64.CurvePlaneEmbedding
import Erdos64.PlanarWinding
import JordanCurveTheorem
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Connected.LocPathConnected

namespace Erdos64.PlanarSixHub

open Set SimpleGraph Topology
open scoped Classical

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

private theorem continuous_angle_of_ne_zero {X : Type*} [TopologicalSpace X]
    {g : X → ℂ} (h : Continuous g) (nonzero : ∀ x, g x ≠ 0) :
    Continuous (fun x ↦ ((g x).arg : Real.Angle)) := by
  rw [continuous_iff_continuousAt]
  intro x
  exact (Complex.continuousAt_arg_coe_angle (nonzero x)).comp' (h.continuousAt (x := x))

/-- The circle-valued direction from `z` to a continuous family of points
avoiding `z`. The angle is taken modulo a full turn. -/
noncomputable def directionsFrom {X : Type*} [TopologicalSpace X]
    (f : C(X, ℝ × ℝ)) (z : ℝ × ℝ) (off : z ∉ range f) : C(X, Real.Angle) where
  toFun x := ((Complex.equivRealProdCLM.symm (f x - z)).arg : Real.Angle)
  continuous_toFun := by
    have h : Continuous (fun y ↦ Complex.equivRealProdCLM.symm (f y - z)) :=
      Complex.equivRealProdCLM.symm.continuous.comp (f.continuous.sub continuous_const)
    apply continuous_angle_of_ne_zero h
    intro x eq
    exact off ⟨x, sub_eq_zero.mp (Complex.equivRealProdCLM.symm.injective (by simpa using eq))⟩

/-- Moving the reference point along a path avoiding the drawing gives a
homotopy of the direction maps. -/
theorem directionsFrom_homotopic_of_joinedIn {X : Type*} [TopologicalSpace X]
    (f : C(X, ℝ × ℝ)) {z w : ℝ × ℝ} (offZ : z ∉ range f) (offW : w ∉ range f)
    (joined : JoinedIn (range f)ᶜ z w) :
    ContinuousMap.Homotopic (directionsFrom f z offZ) (directionsFrom f w offW) := by
  obtain ⟨path, avoid⟩ := joined
  let d : unitInterval × X → ℂ := fun p ↦ Complex.equivRealProdCLM.symm (f p.2 - path p.1)
  have cont : Continuous d :=
    Complex.equivRealProdCLM.symm.continuous.comp
      ((f.continuous.comp continuous_snd).sub (path.continuous.comp continuous_fst))
  have nonzero (p : unitInterval × X) : d p ≠ 0 := by
    intro eq
    exact avoid p.1 ⟨p.2, sub_eq_zero.mp (Complex.equivRealProdCLM.symm.injective
      (by simpa [d] using eq))⟩
  refine ⟨{ toFun := fun p ↦ ((d p).arg : Real.Angle)
            continuous_toFun := continuous_angle_of_ne_zero cont nonzero
            map_zero_left := ?_, map_one_left := ?_ }⟩
  · intro x
    simp [d, directionsFrom]
  · intro x
    simp [d, directionsFrom]

/-- An isotopy of the plane preserves the homotopy class of the direction
map when it moves the drawing and the reference point together. -/
theorem OrientedPlaneChart.directionsFrom_homotopic {X : Type*} [TopologicalSpace X]
    (R : OrientedPlaneChart) (f : C(X, ℝ × ℝ)) (z : ℝ × ℝ) (off : z ∉ range f) :
    ContinuousMap.Homotopic (directionsFrom f z off)
      (directionsFrom ⟨R.homeo ∘ f, R.homeo.continuous.comp f.continuous⟩ (R.homeo z)
        (fun ⟨x, hx⟩ ↦ off ⟨x, R.homeo.injective hx⟩)) := by
  obtain ⟨path, cont, _, start, finish⟩ := R.isotopy
  let difference : unitInterval × X → ℂ := fun p ↦
    Complex.equivRealProdCLM.symm (path p.1 (f p.2) - path p.1 z)
  have continuous₀ : Continuous (fun p : unitInterval × X ↦ path p.1 (f p.2)) :=
    cont.comp (continuous_fst.prodMk (f.continuous.comp continuous_snd))
  have continuous₁ : Continuous (fun p : unitInterval × X ↦ path p.1 z) :=
    cont.comp (continuous_fst.prodMk continuous_const)
  have diffCont : Continuous difference :=
    Complex.equivRealProdCLM.symm.continuous.comp (continuous₀.sub continuous₁)
  have nonzero (p : unitInterval × X) : difference p ≠ 0 := by
    intro h
    have eq : path p.1 (f p.2) = path p.1 z :=
      sub_eq_zero.mp (Complex.equivRealProdCLM.symm.injective (by simpa [difference] using h))
    exact off ⟨p.2, (path p.1).injective eq⟩
  refine ⟨{ toFun := fun p ↦ ((difference p).arg : Real.Angle)
            continuous_toFun := continuous_angle_of_ne_zero diffCont nonzero
            map_zero_left := ?_, map_one_left := ?_ }⟩
  · intro x
    change ((Complex.equivRealProdCLM.symm (path 0 (f x) - path 0 z)).arg : Real.Angle) = _
    rw [show path 0 = Homeomorph.refl _ from start]
    rfl
  · intro x
    change ((Complex.equivRealProdCLM.symm (path 1 (f x) - path 1 z)).arg : Real.Angle) = _
    rw [show path 1 = R.homeo from finish]
    rfl

namespace CurveEmbedding

variable {V : Type*} {G : SimpleGraph V} (E : CurveEmbedding G)
variable {x p q : V} (xp : G.Adj x p) (xq : G.Adj x q) (pq : G.Adj p q)

local instance : Fact ((0 : ℝ) < 3) := ⟨by norm_num⟩

private noncomputable def triangleLoop (t : ℝ) : ℝ × ℝ :=
  if t < 1 then E.arc xp t
  else if t < 2 then E.arc pq (t - 1)
  else E.arc xq.symm (t - 2)

private theorem triangleLoop_first {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    triangleLoop E xp xq pq t = E.arc xp t := by
  rcases lt_or_eq_of_le ht.2 with lt | rfl
  · simp [triangleLoop, lt]
  · norm_num [triangleLoop, E.start, E.finish]

private theorem triangleLoop_second {t : ℝ} (ht : t ∈ Icc (1 : ℝ) 2) :
    triangleLoop E xp xq pq t = E.arc pq (t - 1) := by
  rcases lt_or_eq_of_le ht.2 with lt | rfl
  · simp [triangleLoop, not_lt_of_ge ht.1, lt]
  · norm_num [triangleLoop, E.start, E.finish]

private theorem triangleLoop_third {t : ℝ} (ht : t ∈ Icc (2 : ℝ) 3) :
    triangleLoop E xp xq pq t = E.arc xq.symm (t - 2) := by
  have lo : 1 ≤ t := by linarith [ht.1]
  simp [triangleLoop, not_lt_of_ge ht.1, not_lt_of_ge lo]

private theorem triangleLoop_continuousOn :
    ContinuousOn (triangleLoop E xp xq pq) (Icc 0 3) := by
  have first : ContinuousOn (triangleLoop E xp xq pq) (Icc 0 1) :=
    (E.continuousOn xp).congr (fun _ ht ↦ E.triangleLoop_first xp xq pq ht)
  have second : ContinuousOn (triangleLoop E xp xq pq) (Icc 1 2) := by
    refine ((E.continuousOn pq).comp
      ((continuous_id.sub continuous_const).continuousOn) ?_).congr
      (fun _ ht ↦ E.triangleLoop_second xp xq pq ht)
    intro t ht
    exact ⟨by dsimp; linarith [ht.1], by dsimp; linarith [ht.2]⟩
  have third : ContinuousOn (triangleLoop E xp xq pq) (Icc 2 3) := by
    refine ((E.continuousOn xq.symm).comp
      ((continuous_id.sub continuous_const).continuousOn) ?_).congr
      (fun _ ht ↦ E.triangleLoop_third xp xq pq ht)
    intro t ht
    exact ⟨by dsimp; linarith [ht.1], by dsimp; linarith [ht.2]⟩
  rw [← Icc_union_Icc_eq_Icc (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) ≤ 3),
    ← Icc_union_Icc_eq_Icc (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 2)]
  exact (first.union_of_isClosed second isClosed_Icc isClosed_Icc).union_of_isClosed
    third (isClosed_Icc.union isClosed_Icc) isClosed_Icc

private theorem triangleLoop_closes :
    triangleLoop E xp xq pq 0 = triangleLoop E xp xq pq 3 := by
  rw [E.triangleLoop_first xp xq pq (by norm_num), E.triangleLoop_third xp xq pq (by norm_num)]
  norm_num [E.start, E.finish]

private theorem halfOpenArcs_disjoint {u v w z : V} (e : G.Adj u v) (f : G.Adj w z)
    (start_ne : u ≠ w) (different : DistinctEdges u v w z) :
    Disjoint (E.arc e '' Ico 0 1) (E.arc f '' Ico 0 1) := by
  rw [Set.disjoint_left]
  rintro b ⟨s, hs, rfl⟩ ⟨t, ht, eq⟩
  rcases eq_or_lt_of_le hs.1 with h₀ | hs₀ <;> rcases eq_or_lt_of_le ht.1 with j₀ | ht₀
  · exact start_ne (E.injective (by rwa [← h₀, ← j₀, E.start, E.start, eq_comm] at eq))
  · rw [← h₀, E.start] at eq
    exact E.avoidsVertex f u ⟨t, ⟨ht₀, ht.2⟩, eq⟩
  · rw [← j₀, E.start] at eq
    exact E.avoidsVertex e w ⟨s, ⟨hs₀, hs.2⟩, eq.symm⟩
  · exact Set.disjoint_left.mp (E.disjointInterior e f different)
      ⟨s, ⟨hs₀, hs.2⟩, rfl⟩ ⟨t, ⟨ht₀, ht.2⟩, eq⟩

private theorem triangleLoop_injOn : InjOn (triangleLoop E xp xq pq) (Ico 0 3) := by
  have i₁ : Disjoint (E.arc xp '' Ico 0 1) (E.arc pq '' Ico 0 1) :=
    E.halfOpenArcs_disjoint xp pq xp.ne
      ⟨fun h ↦ xp.ne h.1, fun h ↦ xq.ne h.1⟩
  have i₂ : Disjoint (E.arc xp '' Ico 0 1) (E.arc xq.symm '' Ico 0 1) :=
    E.halfOpenArcs_disjoint xp xq.symm xq.ne
      ⟨fun h ↦ xq.ne h.1, fun h ↦ pq.ne h.2⟩
  have i₃ : Disjoint (E.arc pq '' Ico 0 1) (E.arc xq.symm '' Ico 0 1) :=
    E.halfOpenArcs_disjoint pq xq.symm pq.ne
      ⟨fun h ↦ pq.ne h.1, fun h ↦ xp.ne h.1.symm⟩
  intro s hs t ht same
  have classify {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 3) :
      (r ∈ Ico (0 : ℝ) 1 ∧ triangleLoop E xp xq pq r = E.arc xp r) ∨
      (r - 1 ∈ Ico (0 : ℝ) 1 ∧ triangleLoop E xp xq pq r = E.arc pq (r - 1)) ∨
      (r - 2 ∈ Ico (0 : ℝ) 1 ∧ triangleLoop E xp xq pq r = E.arc xq.symm (r - 2)) := by
    by_cases h : r < 1
    · exact Or.inl ⟨⟨hr.1, h⟩, E.triangleLoop_first xp xq pq ⟨hr.1, h.le⟩⟩
    by_cases j : r < 2
    · have lo := le_of_not_gt h
      exact Or.inr (Or.inl ⟨⟨by linarith, by linarith⟩,
        E.triangleLoop_second xp xq pq ⟨lo, j.le⟩⟩)
    · have lo := le_of_not_gt j
      exact Or.inr (Or.inr ⟨⟨by linarith, by linarith [hr.2]⟩,
        E.triangleLoop_third xp xq pq ⟨lo, hr.2.le⟩⟩)
  have collision {u v w z : V} {e : G.Adj u v} {f : G.Adj w z}
      (d : Disjoint (E.arc e '' Ico 0 1) (E.arc f '' Ico 0 1))
      {r j : ℝ} (hr : r ∈ Ico 0 1) (hj : j ∈ Ico 0 1) (eq : E.arc e r = E.arc f j) : False :=
    Set.disjoint_left.mp d ⟨r, hr, rfl⟩ ⟨j, hj, eq.symm⟩
  rcases classify hs with ⟨hs, es⟩ | ⟨hs, es⟩ | ⟨hs, es⟩ <;>
    rcases classify ht with ⟨ht, et⟩ | ⟨ht, et⟩ | ⟨ht, et⟩ <;> rw [es, et] at same
  · exact E.injOn xp (Ico_subset_Icc_self hs) (Ico_subset_Icc_self ht) same
  · exact (collision i₁ hs ht same).elim
  · exact (collision i₂ hs ht same).elim
  · exact (collision i₁ ht hs same.symm).elim
  · have eq := E.injOn pq (Ico_subset_Icc_self hs) (Ico_subset_Icc_self ht) same
    linarith
  · exact (collision i₃ hs ht same).elim
  · exact (collision i₂ ht hs same.symm).elim
  · exact (collision i₃ ht hs same.symm).elim
  · have eq := E.injOn xq.symm (Ico_subset_Icc_self hs) (Ico_subset_Icc_self ht) same
    linarith

private noncomputable def triangleCircleMap : AddCircle (3 : ℝ) → ℝ × ℝ :=
  AddCircle.liftIco 3 0 (triangleLoop E xp xq pq)

private theorem triangleCircleMap_coe {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 3) :
    triangleCircleMap E xp xq pq (t : AddCircle (3 : ℝ)) = triangleLoop E xp xq pq t := by
  rcases lt_or_eq_of_le ht.2 with lt | rfl
  · exact AddCircle.liftIco_zero_coe_apply ⟨ht.1, lt⟩
  · rw [AddCircle.coe_period, ← E.triangleLoop_closes xp xq pq]
    exact AddCircle.liftIco_zero_coe_apply (by norm_num : (0 : ℝ) ∈ Ico 0 3)

/-- Traverse the three arcs, identifying only the start and end of the full
traversal, to obtain a continuous injective map from a circle. -/
noncomputable def triangleCircle : C(AddCircle (3 : ℝ), ℝ × ℝ) :=
  ⟨triangleCircleMap E xp xq pq, AddCircle.liftIco_zero_continuous
    (E.triangleLoop_closes xp xq pq) (E.triangleLoop_continuousOn xp xq pq)⟩

theorem triangleCircle_injective : Function.Injective (E.triangleCircle xp xq pq) := by
  intro u v eq
  let rep := AddCircle.equivIco (3 : ℝ) 0
  let s := rep u
  let t := rep v
  have hu : (s.val : AddCircle (3 : ℝ)) = u := rep.symm_apply_apply u
  have hv : (t.val : AddCircle (3 : ℝ)) = v := rep.symm_apply_apply v
  have hs : s.val ∈ Ico (0 : ℝ) 3 := by simpa using s.property
  have ht : t.val ∈ Ico (0 : ℝ) 3 := by simpa using t.property
  rw [← hu, ← hv] at eq
  change triangleCircleMap E xp xq pq s.val = triangleCircleMap E xp xq pq t.val at eq
  rw [E.triangleCircleMap_coe xp xq pq (Ico_subset_Icc_self hs),
    E.triangleCircleMap_coe xp xq pq (Ico_subset_Icc_self ht)] at eq
  exact hu.symm.trans ((congrArg (fun r : ℝ ↦ (r : AddCircle (3 : ℝ)))
    (E.triangleLoop_injOn xp xq pq hs ht eq)).trans hv)

private theorem triangleLoop_image :
    triangleLoop E xp xq pq '' Icc 0 3 = E.triangleTrace xp xq pq := by
  unfold triangleTrace
  rw [← E.reverse_arc_image xq, ← Icc_union_Icc_eq_Icc (by norm_num : (0 : ℝ) ≤ 2)
    (by norm_num : (2 : ℝ) ≤ 3), ← Icc_union_Icc_eq_Icc (by norm_num : (0 : ℝ) ≤ 1)
    (by norm_num : (1 : ℝ) ≤ 2), image_union, image_union]
  have first : triangleLoop E xp xq pq '' Icc 0 1 = E.arc xp '' Icc 0 1 :=
    Set.image_congr (fun _ ht ↦ E.triangleLoop_first xp xq pq ht)
  have second : triangleLoop E xp xq pq '' Icc 1 2 = E.arc pq '' Icc 0 1 := by
    rw [Set.image_congr (g := fun t ↦ E.arc pq (t - 1))
      (fun _ ht ↦ E.triangleLoop_second xp xq pq ht)]
    rw [← image_image]
    congr 1
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · intro hy
      exact ⟨y + 1, ⟨by linarith [hy.1], by linarith [hy.2]⟩, by ring⟩
  have third : triangleLoop E xp xq pq '' Icc 2 3 = E.arc xq.symm '' Icc 0 1 := by
    rw [Set.image_congr (g := fun t ↦ E.arc xq.symm (t - 2))
      (fun _ ht ↦ E.triangleLoop_third xp xq pq ht)]
    rw [← image_image]
    congr 1
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · intro hy
      exact ⟨y + 2, ⟨by linarith [hy.1], by linarith [hy.2]⟩, by ring⟩
  rw [first, second, third, union_assoc, union_comm (E.arc pq '' Icc 0 1)]

/-- The embedded circle has exactly the original three edge arcs as its image. -/
theorem triangleCircle_range : range (E.triangleCircle xp xq pq) = E.triangleTrace xp xq pq := by
  rw [← E.triangleLoop_image xp xq pq]
  ext y
  constructor
  · rintro ⟨u, rfl⟩
    let rep := AddCircle.equivIco (3 : ℝ) 0
    let s := rep u
    have hu : (s.val : AddCircle (3 : ℝ)) = u := rep.symm_apply_apply u
    have hs : s.val ∈ Icc (0 : ℝ) 3 := Ico_subset_Icc_self (by simpa using s.property)
    exact ⟨s.val, hs, (E.triangleCircleMap_coe xp xq pq hs).symm.trans
      (congrArg (E.triangleCircle xp xq pq) hu)⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨(t : AddCircle (3 : ℝ)), E.triangleCircleMap_coe xp xq pq ht⟩

/-- Starting the same oriented traversal at `p` adds one to its circle
parameter. -/
theorem triangleCircle_cycle_apply (t : AddCircle (3 : ℝ)) :
    E.triangleCircle pq xp.symm xq.symm t = E.triangleCircle xp xq pq (t + (1 : ℝ)) := by
  let s := AddCircle.equivIco (3 : ℝ) 0 t
  have hs : s.val ∈ Ico (0 : ℝ) 3 := by simpa using s.property
  have rep : (s.val : AddCircle (3 : ℝ)) = t :=
    (AddCircle.equivIco (3 : ℝ) 0).symm_apply_apply t
  rw [← rep, ← AddCircle.coe_add]
  change triangleCircleMap E pq xp.symm xq.symm (s.val : AddCircle (3 : ℝ)) =
    triangleCircleMap E xp xq pq ((s.val + 1 : ℝ) : AddCircle (3 : ℝ))
  rw [E.triangleCircleMap_coe pq xp.symm xq.symm (Ico_subset_Icc_self hs)]
  rcases le_or_gt s.val 1 with h | h
  · rw [E.triangleLoop_first pq xp.symm xq.symm ⟨hs.1, h⟩,
      E.triangleCircleMap_coe xp xq pq ⟨by linarith [hs.1], by linarith⟩,
      E.triangleLoop_second xp xq pq ⟨by linarith [hs.1], by linarith⟩, add_sub_cancel_right]
  rcases le_or_gt s.val 2 with h' | h'
  · rw [E.triangleLoop_second pq xp.symm xq.symm ⟨h.le, h'⟩,
      E.triangleCircleMap_coe xp xq pq ⟨by linarith, by linarith⟩,
      E.triangleLoop_third xp xq pq ⟨by linarith, by linarith⟩]
    congr 1
    ring
  · have wrap : ((s.val + 1 : ℝ) : AddCircle (3 : ℝ)) = (s.val - 2 : ℝ) := by
      rw [show s.val + 1 = (s.val - 2) + 3 by ring, AddCircle.coe_add,
        AddCircle.coe_period (3 : ℝ), add_zero]
    rw [wrap, E.triangleLoop_third pq xp.symm xq.symm ⟨h'.le, hs.2.le⟩,
      E.triangleCircleMap_coe xp xq pq ⟨by linarith, by linarith [hs.2]⟩,
      E.triangleLoop_first xp xq pq ⟨by linarith, by linarith [hs.2]⟩]

/-- The triangle trace is the range of a topologically embedded unit circle. -/
theorem triangleTrace_isJordanCurve :
    ∃ f : Circle → ℝ × ℝ, IsEmbedding f ∧ range f = E.triangleTrace xp xq pq := by
  let h := AddCircle.homeomorphCircle (T := (3 : ℝ)) (by norm_num)
  let f := E.triangleCircle xp xq pq ∘ h.symm
  refine ⟨f, ?_, ?_⟩
  · exact ((E.triangleCircle xp xq pq).continuous.comp h.symm.continuous).isClosedEmbedding
      ((E.triangleCircle_injective xp xq pq).comp h.symm.injective) |>.isEmbedding
  · exact h.symm.surjective.range_comp _ |>.trans (E.triangleCircle_range xp xq pq)

end CurveEmbedding

private theorem connected_compl_closedBall (r : ℝ) :
    IsConnected ((Metric.closedBall (0 : ℝ × ℝ) r)ᶜ) := by
  let R : Set (ℝ × ℝ) := Ioi r ×ˢ univ
  let T : Set (ℝ × ℝ) := univ ×ˢ Ioi r
  let L : Set (ℝ × ℝ) := Iio (-r) ×ˢ univ
  let B : Set (ℝ × ℝ) := univ ×ˢ Iio (-r)
  have Rn : IsConnected R :=
    ((convex_Ioi r).prod convex_univ).isConnected ⟨(r + 1, 0), by simp [R]⟩
  have Tn : IsConnected T :=
    (convex_univ.prod (convex_Ioi r)).isConnected ⟨(0, r + 1), by simp [T]⟩
  have Ln : IsConnected L :=
    ((convex_Iio (-r)).prod convex_univ).isConnected ⟨(-r - 1, 0), by simp [L]⟩
  have Bn : IsConnected B :=
    (convex_univ.prod (convex_Iio (-r))).isConnected ⟨(0, -r - 1), by simp [B]⟩
  have RT : IsConnected (R ∪ T) :=
    Rn.union ⟨(r + 1, r + 1), ⟨by simp [R], by simp [T]⟩⟩ Tn
  have RTL : IsConnected (R ∪ T ∪ L) :=
    RT.union ⟨(-r - 1, r + 1), ⟨Or.inr (by simp [T]), by simp [L]⟩⟩ Ln
  have total : IsConnected (R ∪ T ∪ L ∪ B) :=
    RTL.union ⟨(-r - 1, -r - 1), ⟨Or.inr (by simp [L]), by simp [B]⟩⟩ Bn
  convert total using 1
  ext z
  change z ∈ (Metric.closedBall ((0 : ℝ), (0 : ℝ)) r)ᶜ ↔ z ∈ R ∪ T ∪ L ∪ B
  rw [← closedBall_prod_same, Real.closedBall_eq_Icc, zero_sub, zero_add]
  simp only [mem_compl_iff, mem_prod, mem_Icc, mem_union, R, T, L, B,
    mem_Iio, mem_Ioi, mem_univ, and_true, true_and, not_and_or, not_le]
  tauto

private theorem not_bounded_compl_closedBall (r : ℝ) :
    ¬ Bornology.IsBounded ((Metric.closedBall (0 : ℝ × ℝ) r)ᶜ) := by
  intro bd
  obtain ⟨s, hs⟩ := bd.subset_closedBall (0 : ℝ × ℝ)
  let z : ℝ × ℝ := (max r s + 1, 0)
  have outside (a : ℝ) (le : a ≤ max r s) : z ∉ Metric.closedBall (0 : ℝ × ℝ) a := by
    change z ∉ Metric.closedBall ((0 : ℝ), (0 : ℝ)) a
    rw [← closedBall_prod_same, Real.closedBall_eq_Icc, zero_sub, zero_add]
    intro h
    have hz : max r s + 1 ≤ a := h.1.2
    linarith
  exact outside s (le_max_right _ _) (hs (outside r (le_max_left _ _)))

/-- The complement of any bounded plane set has exactly one unbounded
connected component. This part of Jordan separation does not use the curve. -/
theorem existsUnique_unbounded_plane_component {trace : Set (ℝ × ℝ)}
    (bd : Bornology.IsBounded trace) :
    ∃! U : Set (ℝ × ℝ),
      (∃ z ∈ traceᶜ, U = connectedComponentIn traceᶜ z) ∧ ¬ Bornology.IsBounded U := by
  obtain ⟨r, hr⟩ := bd.subset_closedBall (0 : ℝ × ℝ)
  let outside := (Metric.closedBall (0 : ℝ × ℝ) r)ᶜ
  have nonempty := (connected_compl_closedBall r).nonempty
  obtain ⟨z, hz : z ∈ outside⟩ := nonempty
  have sub : outside ⊆ traceᶜ := compl_subset_compl.mpr hr
  have Usub := (connected_compl_closedBall r).isPreconnected.subset_connectedComponentIn hz sub
  refine ⟨connectedComponentIn traceᶜ z, ⟨⟨z, sub hz, rfl⟩,
    fun h ↦ not_bounded_compl_closedBall r (h.subset Usub)⟩, ?_⟩
  rintro _ ⟨⟨w, _, rfl⟩, unbounded⟩
  have hit : (connectedComponentIn traceᶜ w ∩ outside).Nonempty := by
    by_contra h
    have inside : connectedComponentIn traceᶜ w ⊆ Metric.closedBall (0 : ℝ × ℝ) r := by
      intro y hy
      by_contra hy'
      exact h ⟨y, hy, hy'⟩
    exact unbounded (Metric.isBounded_closedBall.subset inside)
  obtain ⟨y, hyw, hyOut⟩ := hit
  exact (connectedComponentIn_eq hyw).trans (connectedComponentIn_eq (Usub hyOut)).symm

/-- If a bounded plane set has a complement split into two disjoint nonempty
connected open regions, exactly one of those regions is bounded. -/
theorem OpenTriangleSides.ofOpenPartition {trace A B : Set (ℝ × ℝ)}
    (compactBound : Bornology.IsBounded trace)
    (ha : IsOpen A) (hb : IsOpen B) (ca : IsConnected A) (cb : IsConnected B)
    (disjoint : Disjoint A B) (cover : A ∪ B = traceᶜ) : Nonempty (OpenTriangleSides trace) := by
  obtain ⟨r, hr⟩ := compactBound.subset_closedBall (0 : ℝ × ℝ)
  have extSub : (Metric.closedBall (0 : ℝ × ℝ) r)ᶜ ⊆ A ∪ B := cover.symm ▸ compl_subset_compl.mpr hr
  have otherBounded {U W : Set (ℝ × ℝ)}
      (ext : (Metric.closedBall (0 : ℝ × ℝ) r)ᶜ ⊆ U) (d : Disjoint U W) :
      Bornology.IsBounded W := by
    apply Metric.isBounded_closedBall.subset
    intro z hz
    by_contra h
    exact Set.disjoint_left.mp d (ext h) hz
  rcases (connected_compl_closedBall r).isPreconnected.subset_or_subset ha hb disjoint extSub
    with h | h
  · exact ⟨⟨B, A, hb, ha, cb, ca, otherBounded h disjoint,
      fun bd ↦ not_bounded_compl_closedBall r (bd.subset h), disjoint.symm,
      (union_comm B A).trans cover⟩⟩
  · exact ⟨⟨A, B, ha, hb, ca, cb, otherBounded h disjoint.symm,
      fun bd ↦ not_bounded_compl_closedBall r (bd.subset h), disjoint, cover⟩⟩

/-- The separation part of the Jordan curve theorem in the project's
circle-and-coordinate-pair formulation. -/
def JordanPlaneSeparation : Prop :=
  ∀ (f : Circle → ℝ × ℝ), IsEmbedding f →
    ∃ A B : Set (ℝ × ℝ), IsOpen A ∧ IsOpen B ∧ IsConnected A ∧ IsConnected B ∧
      Disjoint A B ∧ A ∪ B = (range f)ᶜ

/-- Translate the interval-parameter version of Jordan separation in
`EuclideanSpace ℝ (Fin 2)` to the circle version used by this project. -/
theorem jordanPlaneSeparation_of_interval
    (jordan : ∀ C : Set (EuclideanSpace ℝ (Fin 2)),
      (∃ f : ℝ → EuclideanSpace ℝ (Fin 2),
        C = f '' Icc 0 1 ∧ Continuous f ∧ InjOn f (Ico 0 1) ∧ f 0 = f 1) →
      ∃ A B : Set (EuclideanSpace ℝ (Fin 2)),
        IsOpen A ∧ IsOpen B ∧ IsConnected A ∧ IsConnected B ∧
        Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧ A ∪ B ∪ C = univ) :
    JordanPlaneSeparation := by
  intro f hf
  let chart : EuclideanSpace ℝ (Fin 2) ≃ₜ ℝ × ℝ :=
    (PiLp.homeomorph _ _).trans (Homeomorph.piFinTwo (fun _ : Fin 2 ↦ ℝ))
  letI : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  let circ := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
  let param : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ chart.symm (f (circ (t : AddCircle (1 : ℝ))))
  have continuous : Continuous param :=
    chart.symm.continuous.comp (hf.continuous.comp (circ.continuous.comp
      (AddCircle.continuous_mk' 1)))
  have ends : param 0 = param 1 := by
    change chart.symm (f (circ (0 : AddCircle (1 : ℝ)))) =
      chart.symm (f (circ ((1 : ℝ) : AddCircle (1 : ℝ))))
    rw [AddCircle.coe_period]
  have inj : InjOn param (Ico 0 1) := by
    intro u hu v hv eq
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0) (p := 1)
      (by simpa using hu) (by simpa using hv)).mp (circ.injective
        (hf.injective (chart.symm.injective eq)))
  have img : param '' Icc 0 1 = chart ⁻¹' range f := by
    ext y
    constructor
    · rintro ⟨t, _, rfl⟩
      exact ⟨circ (t : AddCircle (1 : ℝ)), chart.apply_symm_apply _ |>.symm⟩
    · rintro ⟨u, hu⟩
      let t := AddCircle.equivIco (1 : ℝ) 0 (circ.symm u)
      have ht : (t.val : AddCircle (1 : ℝ)) = circ.symm u :=
        (AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply _
      refine ⟨t.val, Ico_subset_Icc_self (by simpa using t.property), ?_⟩
      change chart.symm (f (circ (t.val : AddCircle (1 : ℝ)))) = y
      rw [ht, circ.apply_symm_apply, hu, chart.symm_apply_apply]
  let C := param '' Icc 0 1
  obtain ⟨A, B, ha, hb, ca, cb, d, ac, bc, cover⟩ :=
    jordan C ⟨param, rfl, continuous, inj, ends⟩
  refine ⟨chart.symm ⁻¹' A, chart.symm ⁻¹' B, ha.preimage chart.symm.continuous,
    hb.preimage chart.symm.continuous, chart.symm.isConnected_preimage.mpr ca,
    chart.symm.isConnected_preimage.mpr cb, ?_, ?_⟩
  · exact Set.disjoint_left.mpr fun {_} hy hz ↦ Set.disjoint_left.mp d hy hz
  · have compl : A ∪ B = Cᶜ := by
      ext y
      constructor
      · intro h mem
        exact h.elim (fun h ↦ Set.disjoint_left.mp ac h mem)
          (fun h ↦ Set.disjoint_left.mp bc h mem)
      · intro h
        have hy : y ∈ A ∪ B ∪ C := cover.symm ▸ mem_univ y
        exact hy.resolve_right h
    rw [← preimage_union, compl, preimage_compl]
    change (chart.symm ⁻¹' (param '' Icc 0 1))ᶜ = _
    rw [img]
    ext z
    change chart (chart.symm z) ∉ range f ↔ z ∉ range f
    rw [chart.apply_symm_apply]

/-- The Jordan curve theorem for embedded circles in the coordinate plane. -/
theorem jordanPlaneSeparation : JordanPlaneSeparation :=
  jordanPlaneSeparation_of_interval (fun _ h ↦ JordanCurveTheorem.jordan_curve_theorem h)

private theorem start_mem_closure_jordan_side {f : ℝ → ℝ × ℝ}
    (hf : Continuous f) (inj : InjOn f (Ico 0 1)) (ends : f 0 = f 1)
    {A B : Set (ℝ × ℝ)} (ha : IsOpen A) (hb : IsOpen B)
    (aNonempty : A.Nonempty) (bNonempty : B.Nonempty)
    (disj : Disjoint A B) (cover : A ∪ B = (f '' Icc 0 1)ᶜ) :
    f 0 ∈ closure A := by
  by_contra outside
  let U := (closure A)ᶜ
  have uOpen : IsOpen U := isClosed_closure.isOpen_compl
  have atStart : f 0 ∈ U := outside
  have atEnd : f 1 ∈ U := ends ▸ atStart
  obtain ⟨r, hr, rsub⟩ := Metric.mem_nhds_iff.mp
    ((uOpen.preimage hf).mem_nhds (show (0 : ℝ) ∈ f ⁻¹' U from atStart))
  obtain ⟨s, hs, ssub⟩ := Metric.mem_nhds_iff.mp
    ((uOpen.preimage hf).mem_nhds (show (1 : ℝ) ∈ f ⁻¹' U from atEnd))
  let a := min (r / 2) (1 / 4)
  let b := 1 - min (s / 2) (1 / 4)
  have ha₀ : 0 < a := lt_min (by positivity) (by norm_num)
  have hb₁ : b < 1 := sub_lt_self _ (lt_min (by positivity) (by norm_num))
  have hab : a < b := by
    have qa : a ≤ 1 / 4 := min_le_right _ _
    have qb : (3 / 4 : ℝ) ≤ b := by
      dsimp [b]
      linarith [min_le_right (s / 2) (1 / 4)]
    linarith
  let C := f '' Icc a b
  have rest : Cᶜ ⊆ A ∪ U := by
    intro y hy
    by_cases htrace : y ∈ f '' Icc 0 1
    · obtain ⟨t, ht, rfl⟩ := htrace
      have ht' : t ∉ Icc a b := fun mem ↦ hy ⟨t, mem, rfl⟩
      right
      by_cases left : t < a
      · apply rsub
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
        have bound : a ≤ r / 2 := min_le_left _ _
        linarith
      · have right : b < t := lt_of_not_ge fun le ↦ ht' ⟨le_of_not_gt left, le⟩
        apply ssub
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht.2)]
        have bound : 1 - b ≤ s / 2 := by
          dsimp [b]
          linarith [min_le_left (s / 2) (1 / 4)]
        linarith
    · have mem : y ∈ A ∪ B := cover.symm ▸ (show y ∈ (f '' Icc 0 1)ᶜ from htrace)
      exact mem.imp_right (fun h ↦ fun cl ↦
        Set.disjoint_left.mp (disj.closure_left hb) cl h)
  let chart : (ℝ × ℝ) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    (Homeomorph.piFinTwo (fun _ : Fin 2 ↦ ℝ)).symm.trans (PiLp.homeomorph _ _).symm
  have arc : IsSimpleArc (chart '' C) := by
    let t : ℝ → ℝ := fun r ↦ a + (b - a) * r
    have ht : t '' Icc 0 1 = Icc a b := by
      ext u
      constructor
      · rintro ⟨r, hr, rfl⟩
        dsimp [t]
        constructor <;> nlinarith [hr.1, hr.2]
      · intro hu
        have pos : 0 < b - a := sub_pos.mpr hab
        refine ⟨(u - a) / (b - a), ⟨div_nonneg (sub_nonneg.mpr hu.1) pos.le, ?_⟩, ?_⟩
        · apply (div_le_iff₀ pos).mpr
          linarith [hu.2]
        · dsimp [t]
          field_simp
          ring
    refine ⟨chart ∘ f ∘ t, ?_, chart.continuous.comp (hf.comp (by fun_prop)), ?_⟩
    · rw [image_comp, image_comp, ht]
    · have maps : MapsTo t (Icc 0 1) (Ico 0 1) := by
        intro r hr
        have mem : t r ∈ Icc a b := ht ▸ mem_image_of_mem t hr
        exact ⟨ha₀.le.trans mem.1, mem.2.trans_lt hb₁⟩
      intro r hr u hu eq
      have eq' := inj (maps hr) (maps hu) (chart.injective eq)
      change a + (b - a) * r = a + (b - a) * u at eq'
      exact (mul_right_inj' (sub_ne_zero.mpr hab.ne')).mp (add_left_cancel eq')
  obtain ⟨x, hx⟩ := aNonempty
  obtain ⟨y, hy⟩ := bNonempty
  have avoid {z : ℝ × ℝ} (hz : z ∈ A ∪ B) : chart z ∉ chart '' C := by
    rintro ⟨w, ⟨t, ht, rfl⟩, eq⟩
    have notTrace : z ∈ (f '' Icc 0 1)ᶜ := cover ▸ hz
    exact notTrace
      ⟨t, ⟨ha₀.le.trans ht.1, ht.2.trans hb₁.le⟩, chart.injective eq⟩
  obtain ⟨P, path, avoids⟩ := JordanCurveTheorem.simple_arc_conn_complement arc
    (avoid (Or.inl hx)) (avoid (Or.inr hy))
    (fun eq ↦ Set.disjoint_left.mp disj hx (chart.injective eq ▸ hy))
  have sub : chart.symm '' P ⊆ Cᶜ := by
    rintro _ ⟨z, hz, rfl⟩ hc
    exact Set.disjoint_left.mp avoids ⟨chart.symm z, hc, chart.apply_symm_apply z⟩ hz
  have conn : IsPreconnected (chart.symm '' P) :=
    (isSimpleArc_isConnected (isSimpleArcEnd_isSimpleArc path)).isPreconnected.image _
      chart.symm.continuous.continuousOn
  have xMem : x ∈ chart.symm '' P :=
    ⟨chart x, isSimpleArcEnd_mem_left path, chart.symm_apply_apply x⟩
  have yMem : y ∈ chart.symm '' P :=
    ⟨chart y, isSimpleArcEnd_mem_right path, chart.symm_apply_apply y⟩
  rcases conn.subset_or_subset ha uOpen
    (Set.disjoint_left.mpr fun {_} h h' ↦ h' (subset_closure h)) (sub.trans rest) with h | h
  · exact Set.disjoint_left.mp disj (h yMem) hy
  · exact h xMem (subset_closure hx)

/-- Every point on an embedded circle is in the closure of each of its
two complementary open sides. -/
theorem OpenTriangleSides.trace_subset_closure {trace : Set (ℝ × ℝ)}
    (S : OpenTriangleSides trace) {f : AddCircle (1 : ℝ) → ℝ × ℝ}
    (hf : Continuous f) (inj : Function.Injective f) (image : range f = trace) :
    trace ⊆ closure S.inner ∩ closure S.outer := by
  intro y hy
  obtain ⟨base, rfl⟩ := image.symm ▸ hy
  let param : ℝ → ℝ × ℝ := fun t ↦ f (base + (t : AddCircle (1 : ℝ)))
  have cont : Continuous param := hf.comp (continuous_const.add (AddCircle.continuous_mk' 1))
  have noRepeat : InjOn param (Ico 0 1) := by
    intro u hu v hv eq
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0) (p := 1)
      (by simpa using hu) (by simpa using hv)).mp (add_left_cancel (inj eq))
  have endEq : param 0 = param 1 := by
    change f (base + (0 : AddCircle (1 : ℝ))) = f (base + ((1 : ℝ) : AddCircle (1 : ℝ)))
    rw [AddCircle.coe_period]
  have img : param '' Icc 0 1 = trace := by
    rw [← image]
    apply subset_antisymm
    · rintro _ ⟨t, _, rfl⟩
      exact ⟨base + (t : AddCircle (1 : ℝ)), rfl⟩
    · rintro y ⟨t, rfl⟩
      let r := AddCircle.equivIco (1 : ℝ) 0 (t - base)
      have hr : (r.val : AddCircle (1 : ℝ)) = t - base :=
        (AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply _
      refine ⟨r.val, Ico_subset_Icc_self (by simpa using r.property), ?_⟩
      change f (base + (r.val : AddCircle (1 : ℝ))) = f t
      rw [hr, add_comm base, sub_add_cancel]
  have both := S.complement.trans (congrArg (fun T : Set (ℝ × ℝ) ↦ Tᶜ) img.symm)
  have i := start_mem_closure_jordan_side cont noRepeat endEq S.innerOpen S.outerOpen
    S.innerConnected.nonempty S.outerConnected.nonempty S.disjoint both
  have o := start_mem_closure_jordan_side cont noRepeat endEq S.outerOpen S.innerOpen
    S.outerConnected.nonempty S.innerConnected.nonempty S.disjoint.symm
    ((union_comm _ _).trans both)
  simpa [param] using And.intro i o

namespace CurveEmbedding

variable {V : Type*} {G : SimpleGraph V} (E : CurveEmbedding G)
variable {x p q : V} (xp : G.Adj x p) (xq : G.Adj x q) (pq : G.Adj p q)

/-- Apply a Jordan separation proof to the constructed circle and classify
the bounded inner and unbounded outer sides. -/
theorem triangle_openSides_of_jordan :
    Nonempty (OpenTriangleSides (E.triangleTrace xp xq pq)) := by
  obtain ⟨f, hf, trace⟩ := E.triangleTrace_isJordanCurve xp xq pq
  obtain ⟨A, B, ha, hb, ca, cb, d, cover⟩ := jordanPlaneSeparation f hf
  rw [trace] at cover
  exact OpenTriangleSides.ofOpenPartition
    (E.triangleTrace_compact xp xq pq).isBounded ha hb ca cb d cover

/-- The common boundary of both Jordan sides is the entire triangle trace. -/
theorem triangleTrace_frontiers (S : OpenTriangleSides (E.triangleTrace xp xq pq)) :
    frontier S.inner = E.triangleTrace xp xq pq ∧
    frontier S.outer = E.triangleTrace xp xq pq := by
  obtain ⟨f, embedding, region⟩ := E.triangleTrace_isJordanCurve xp xq pq
  let h := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
  have both := S.trace_subset_closure (embedding.continuous.comp h.continuous)
    (embedding.injective.comp h.injective) ((h.surjective.range_comp f).trans region)
  have sideOff : Disjoint (S.inner ∪ S.outer) (E.triangleTrace xp xq pq) := by
    rw [S.complement]
    exact disjoint_compl_left
  have identifies (A B : Set (ℝ × ℝ)) (hA : IsOpen A) (hB : IsOpen B) (disj : Disjoint A B)
      (cover : A ∪ B = (E.triangleTrace xp xq pq)ᶜ)
      (cl : E.triangleTrace xp xq pq ⊆ closure A)
      (off : Disjoint A (E.triangleTrace xp xq pq)) :
      frontier A = E.triangleTrace xp xq pq := by
    rw [frontier, hA.interior_eq]
    refine subset_antisymm ?_ (fun _ hz ↦ ⟨cl hz, fun hAz ↦ Set.disjoint_left.mp off hAz hz⟩)
    rintro z ⟨hz, outA⟩
    by_contra outTrace
    have side : z ∈ A ∪ B := cover.symm ▸ (show z ∈ (E.triangleTrace xp xq pq)ᶜ from outTrace)
    exact Set.disjoint_left.mp (disj.closure_left hB) hz (side.resolve_left outA)
  exact ⟨identifies _ _ S.innerOpen S.outerOpen S.disjoint S.complement
      (both.trans inter_subset_left) (sideOff.mono_left subset_union_left),
    identifies _ _ S.outerOpen S.innerOpen S.disjoint.symm ((union_comm _ _).trans S.complement)
      (both.trans inter_subset_right) (sideOff.mono_left subset_union_right)⟩

/-- The directional loop has the same homotopy class at any two reference
points on the same Jordan side. -/
theorem triangle_directions_homotopic_on_side (S : OpenTriangleSides (E.triangleTrace xp xq pq))
    {z w : ℝ × ℝ} (hz : z ∉ range (E.triangleCircle xp xq pq))
    (hw : w ∉ range (E.triangleCircle xp xq pq))
    (same : (z ∈ S.inner ∧ w ∈ S.inner) ∨ (z ∈ S.outer ∧ w ∈ S.outer)) :
    ContinuousMap.Homotopic (directionsFrom (E.triangleCircle xp xq pq) z hz)
      (directionsFrom (E.triangleCircle xp xq pq) w hw) := by
  apply directionsFrom_homotopic_of_joinedIn
  rw [E.triangleCircle_range, ← S.complement]
  rcases same with ⟨hz, hw⟩ | ⟨hz, hw⟩
  · exact JoinedIn.mono
      ((S.innerOpen.isConnected_iff_isPathConnected.mp S.innerConnected).joinedIn z hz w hw)
      subset_union_left
  · exact JoinedIn.mono
      ((S.outerOpen.isConnected_iff_isPathConnected.mp S.outerConnected).joinedIn z hz w hw)
      subset_union_right

/-- The lifted angular increase, in radians, on one traversal `x → p → q → x`. -/
noncomputable def triangleWindingAngle (z : ℝ × ℝ)
    (off : z ∉ range (E.triangleCircle xp xq pq)) : ℝ :=
  loopAngleChange (directionsFrom (E.triangleCircle xp xq pq) z off)

theorem triangleWindingAngle_eq_on_side (S : OpenTriangleSides (E.triangleTrace xp xq pq))
    {z w : ℝ × ℝ} (hz : z ∉ range (E.triangleCircle xp xq pq))
    (hw : w ∉ range (E.triangleCircle xp xq pq))
    (same : (z ∈ S.inner ∧ w ∈ S.inner) ∨ (z ∈ S.outer ∧ w ∈ S.outer)) :
    E.triangleWindingAngle xp xq pq z hz = E.triangleWindingAngle xp xq pq w hw :=
  loopAngleChange_eq_of_homotopic (E.triangle_directions_homotopic_on_side xp xq pq S hz hw same)

theorem triangleWindingAngle_eq_in_chart (R : OrientedPlaneChart) (z : ℝ × ℝ)
    (off : z ∉ range (E.triangleCircle xp xq pq)) :
    E.triangleWindingAngle xp xq pq z off =
      loopAngleChange (directionsFrom
        ⟨R.homeo ∘ E.triangleCircle xp xq pq,
          R.homeo.continuous.comp (E.triangleCircle xp xq pq).continuous⟩
        (R.homeo z) (fun ⟨t, eq⟩ ↦ off ⟨t, R.homeo.injective eq⟩)) :=
  loopAngleChange_eq_of_homotopic (R.directionsFrom_homotopic (E.triangleCircle xp xq pq) z off)

/-- The winding angle is unchanged by cycling the starting corner, with the
traversal direction fixed. -/
theorem triangleWindingAngle_cycle (z : ℝ × ℝ)
    (off : z ∉ range (E.triangleCircle xp xq pq))
    (off' : z ∉ range (E.triangleCircle pq xp.symm xq.symm)) :
    E.triangleWindingAngle pq xp.symm xq.symm z off' =
      E.triangleWindingAngle xp xq pq z off := by
  apply Eq.symm
  apply loopAngleChange_eq_of_homotopic
  let direction := directionsFrom (E.triangleCircle xp xq pq) z off
  let shift : unitInterval × AddCircle (3 : ℝ) → AddCircle (3 : ℝ) :=
    fun st ↦ st.2 + ((st.1 : ℝ) : AddCircle (3 : ℝ))
  refine ⟨{ toFun := fun st ↦ direction (shift st)
            continuous_toFun := direction.continuous.comp
              (continuous_snd.add ((AddCircle.continuous_mk' 3).comp
                (continuous_subtype_val.comp continuous_fst)))
            map_zero_left := ?_, map_one_left := ?_ }⟩
  · intro t
    change direction (t + ((0 : ℝ) : AddCircle (3 : ℝ))) = direction t
    rw [AddCircle.coe_zero, add_zero]
  · intro t
    change (((Complex.equivRealProdCLM.symm
      (E.triangleCircle xp xq pq (t + ((1 : ℝ) : AddCircle (3 : ℝ))) - z)).arg : ℝ) : Real.Angle) =
      (((Complex.equivRealProdCLM.symm
        (E.triangleCircle pq xp.symm xq.symm t - z)).arg : ℝ) : Real.Angle)
    rw [E.triangleCircle_cycle_apply xp xq pq t]

private theorem complex_linePoint (o a : ℝ × ℝ) (t : ℝ) :
    Complex.equivRealProdCLM.symm (linePoint o a t) =
      Complex.equivRealProdCLM.symm o +
        (t : ℂ) * (Complex.equivRealProdCLM.symm a - Complex.equivRealProdCLM.symm o) := by
  apply Complex.ext
  · change (1 - t) * o.1 + t * a.1 = o.1 + (t * (a.1 - o.1) - 0 * (a.2 - o.2))
    ring
  · change (1 - t) * o.2 + t * a.2 = o.2 + (t * (a.2 - o.2) + 0 * (a.1 - o.1))
    ring

open scoped unitInterval in
/-- In the actual chart at `x`, a crossing from right to left of a sufficiently
short initial part of the outgoing edge `xp` increases the triangle's net
angle by `2π`. The crossing can be put arbitrarily close to `x`. -/
theorem triangleWindingAngle_outgoing_crossing (R : LocalCurveRays E x)
    {r : ℝ} (hr : 0 < r) :
    let o := R.chart.homeo (E.point x)
    let a := R.tip ⟨p, xp⟩
    let κ := Complex.equivRealProdCLM
    ∃ u ∈ Ioc (0 : ℝ) 1, rayRadius o (linePoint o a u) < r ∧
      let d := ((u / 2 : ℝ) : ℂ) * (κ.symm a - κ.symm o)
      let z := fun h : ℝ ↦ R.chart.homeo.symm (κ (κ.symm o + d + d * ((h : ℂ) * Complex.I)))
      ∃ δ > 0, ∀ h, 0 < h → h < δ →
        ∃ (hp : z h ∉ range (E.triangleCircle xp xq pq))
          (hm : z (-h) ∉ range (E.triangleCircle xp xq pq)),
          E.triangleWindingAngle xp xq pq (z h) hp -
            E.triangleWindingAngle xp xq pq (z (-h)) hm = 2 * Real.pi := by
  intro o a κ
  letI : Fact ((0 : ℝ) < 3) := ⟨by norm_num⟩
  let f := R.chart.homeo
  obtain ⟨τ, hτ, initial⟩ := R.initial ⟨p, xp⟩
  let rad (t : ℝ) := rayRadius o (f (E.arc xp t))
  have radCont : ContinuousOn rad (Icc 0 1) :=
    ((continuous_rayRadius o).comp f.continuous).comp_continuousOn (E.continuousOn xp)
  have radZero : rad 0 = 0 := by
    change rayRadius o (f (E.arc xp 0)) = 0
    rw [E.start]
    exact rayRadius_self o
  obtain ⟨ε, εpos, near⟩ := Metric.continuousWithinAt_iff.mp
    (radCont 0 ⟨le_rfl, zero_le_one⟩) r hr
  let s := min (τ / 2) (ε / 2)
  have s₀ : 0 < s := lt_min (by linarith [hτ.1]) (by linarith)
  have sτ : s ≤ τ := (min_le_left _ _).trans (by linarith [hτ.1])
  have s₁ : s ≤ 1 := sτ.trans hτ.2
  have small : rad s < r := by
    have distSmall : dist s 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_pos s₀]
      exact (min_le_right _ _).trans_lt (by linarith)
    have h := near ⟨s₀.le, s₁⟩ distSmall
    simpa [Real.dist_eq, radZero, abs_of_nonneg (show 0 ≤ rad s from norm_nonneg _)] using h
  have sketch {t : ℝ} (ht : t ∈ Icc 0 s) :
      ∃ u ∈ Icc (0 : ℝ) 1, linePoint o a u = f (E.arc xp t) := by
    have mem : f (E.arc xp t) ∈ f '' (E.arc xp '' Icc 0 τ) :=
      ⟨_, ⟨t, ⟨ht.1, ht.2.trans sτ⟩, rfl⟩, rfl⟩
    change f (E.arc xp t) ∈ linePoint o a '' Icc 0 1
    exact initial ▸ mem
  obtain ⟨u, hu, endₛ⟩ := sketch ⟨s₀.le, le_rfl⟩
  have upos : 0 < u := lt_of_le_of_ne hu.1 (fun eq ↦ by
    have same : E.arc xp s = E.arc xp 0 := f.injective (by
      rw [E.start, ← endₛ, ← eq]
      simp [linePoint, o, f])
    exact s₀.ne' (E.injOn xp ⟨s₀.le, s₁⟩ ⟨le_rfl, zero_le_one⟩ same))
  refine ⟨u, ⟨upos, hu.2⟩, ?_, ?_⟩
  · rw [endₛ]
    exact small
  let d := ((u / 2 : ℝ) : ℂ) * (κ.symm a - κ.symm o)
  let m := κ.symm o + d
  let z (h : ℝ) := f.symm (κ (m + d * ((h : ℂ) * Complex.I)))
  have dNe : d ≠ 0 := mul_ne_zero
    (Complex.ofReal_ne_zero.mpr (by positivity)) (sub_ne_zero.mpr
      (fun h ↦ R.away ⟨p, xp⟩ (κ.symm.injective h)))
  let C := E.triangleCircle xp xq pq
  let c : I := ⟨s / 3, ⟨by positivity, by linarith⟩⟩
  let Γ : C(I, ℂ) := ⟨fun t ↦ κ.symm (f (C (circleTraversal 3 t))),
    κ.symm.continuous.comp (f.continuous.comp (C.continuous.comp (circleTraversal 3).continuous))⟩
  let G : C(I, ℂ) := ⟨fun t ↦ d⁻¹ * (Γ t - m),
    continuous_const.mul (Γ.continuous.sub continuous_const)⟩
  have startEdge {t : I} (ht : (t : ℝ) ≤ c) :
      Γ t = κ.symm (f (E.arc xp (3 * (t : ℝ)))) := by
    have bound : 3 * (t : ℝ) ≤ s := by
      change (t : ℝ) ≤ s / 3 at ht
      linarith
    have lo : 0 ≤ 3 * (t : ℝ) := mul_nonneg (by norm_num) t.property.1
    change κ.symm (f (triangleCircleMap E xp xq pq ((3 * (t : ℝ) : ℝ) : AddCircle (3 : ℝ)))) = _
    rw [E.triangleCircleMap_coe xp xq pq ⟨lo, by linarith⟩,
      E.triangleLoop_first xp xq pq ⟨lo, bound.trans s₁⟩]
  have normLine (v : ℝ) :
      d⁻¹ * (κ.symm (linePoint o a v) - m) = ((2 * v / u - 1 : ℝ) : ℂ) := by
    have eq : κ.symm (linePoint o a v) - m = ((2 * v / u - 1 : ℝ) : ℂ) * d := by
      rw [complex_linePoint]
      dsimp only [m, d]
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr upos.ne']
      <;> ring
    rw [eq]
    calc
      _ = ((2 * v / u - 1 : ℝ) : ℂ) * (d⁻¹ * d) := by ring
      _ = _ := by simp [dNe]
  have realInit {t : I} (ht : (t : ℝ) ≤ c) : (G t).im = 0 := by
    have bound : 3 * (t : ℝ) ≤ s := by
      change (t : ℝ) ≤ s / 3 at ht
      linarith
    obtain ⟨v, _, ev⟩ := sketch ⟨mul_nonneg (by norm_num) t.property.1, bound⟩
    change (d⁻¹ * (Γ t - m)).im = 0
    rw [startEdge ht, ← ev, normLine]
    rfl
  have c₀ : 0 < (c : ℝ) := by dsimp [c]; positivity
  have c₁ : (c : ℝ) < 1 := by dsimp [c]; linarith
  have atZero : G 0 = -1 := by
    change d⁻¹ * (Γ 0 - m) = -1
    rw [startEdge c₀.le]
    norm_num [E.start]
    change d⁻¹ * (κ.symm o - (κ.symm o + d)) = _
    rw [show κ.symm o - (κ.symm o + d) = -d by ring, mul_neg, inv_mul_cancel₀ dNe]
  have atCut : G c = 1 := by
    change d⁻¹ * (Γ c - m) = 1
    rw [startEdge le_rfl, show 3 * (c : ℝ) = s by dsimp [c]; ring, ← endₛ, normLine]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr upos.ne']
    <;> ring
  have closed : G 0 = G 1 := by
    change d⁻¹ * (κ.symm (f (C (circleTraversal 3 0))) - m) = _
    rw [circleTraversal_closed]
    rfl
  have cutRange (v : I) : ((intervalSlice 0 c v : I) : ℝ) ≤ c := by
    change (1 - (v : ℝ)) * 0 + (v : ℝ) * (c : ℝ) ≤ c
    nlinarith [v.property.2, c₀.le]
  have midpoint : ∃ t : I, (t : ℝ) < c ∧ G t = 0 := by
    let re := fun v : I ↦ (pathSlice G 0 c v).re
    have cont : Continuous re := Complex.continuous_re.comp (pathSlice G 0 c).continuous
    have h₀ : re 0 = -1 := by simp [re, pathSlice, atZero]
    have h₁ : re 1 = 1 := by simp [re, pathSlice, atCut]
    obtain ⟨v, eq⟩ := intermediate_value_univ 0 1 cont
      (show (0 : ℝ) ∈ Icc (re 0) (re 1) by rw [h₀, h₁]; norm_num)
    let t := intervalSlice 0 c v
    have zero : G t = 0 := Complex.ext eq (realInit (cutRange v))
    exact ⟨t, lt_of_le_of_ne (cutRange v) (fun eq ↦ by
      rw [show t = c from Subtype.ext eq, atCut] at zero
      exact one_ne_zero zero), zero⟩
  have tailOff : (0 : ℂ) ∉ range (pathSlice G c 1) := by
    rintro ⟨v, eq⟩
    let t' := intervalSlice c 1 v
    have before : (c : ℝ) ≤ t' := by
      change (c : ℝ) ≤ (1 - (v : ℝ)) * (c : ℝ) + (v : ℝ) * 1
      nlinarith [v.property.1, c₁.le]
    change G t' = 0 at eq
    have endNe : t' ≠ 1 := by
      intro he
      rw [he, ← closed, atZero] at eq
      exact neg_ne_zero.mpr one_ne_zero eq
    obtain ⟨t, ht, ht0⟩ := midpoint
    have img : C (circleTraversal 3 t) = C (circleTraversal 3 t') := by
      have e : G t = G t' := ht0.trans eq.symm
      change d⁻¹ * (κ.symm (f (C (circleTraversal 3 t))) - m) =
        d⁻¹ * (κ.symm (f (C (circleTraversal 3 t'))) - m) at e
      exact f.injective (κ.symm.injective
        (sub_left_injective ((mul_right_inj' (inv_ne_zero dNe)).mp e)))
    have circ := (E.triangleCircle_injective xp xq pq) img
    have t'lt : (t' : ℝ) < 1 := lt_of_le_of_ne t'.property.2 (fun h ↦ endNe (Subtype.ext h))
    have eqT : 3 * (t : ℝ) = 3 * (t' : ℝ) :=
      (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0) (p := (3 : ℝ))
        (by constructor <;> linarith [t.property.1])
        (by constructor <;> linarith [t'.property.1])).mp circ
    linarith
  obtain ⟨δ, δpos, jump⟩ := horizontal_crossing_of_loop G closed c c₀ c₁
    (fun t ↦ realInit (cutRange t)) atZero atCut tailOff
  have changeEq (h : ℝ) (avoid : ∀ t, viewedFrom G h t ≠ 0) :
      ∃ off : z h ∉ range C, E.triangleWindingAngle xp xq pq (z h) off =
        angleChange (directionPath (viewedFrom G h) avoid) := by
    have chartBase : κ.symm (f (z h)) = m + d * ((h : ℂ) * Complex.I) := by simp [z]
    let diff : C(I, ℂ) := ⟨fun t ↦ Γ t - κ.symm (f (z h)), Γ.continuous.sub continuous_const⟩
    have diffEq (t : I) : viewedFrom G h t = d⁻¹ * diff t := by
      change d⁻¹ * (Γ t - m) - (h : ℂ) * Complex.I = d⁻¹ * (Γ t - κ.symm (f (z h)))
      rw [chartBase]
      field_simp [dNe]
      <;> ring
    have diffOff (t : I) : diff t ≠ 0 := by
      intro h
      exact avoid t (by rw [diffEq, h, mul_zero])
    have off : z h ∉ range C := by
      rintro ⟨v, eq⟩
      let l := AddCircle.equivIco (3 : ℝ) 0 v
      have hmem : l.val ∈ Ico (0 : ℝ) 3 := by simpa using l.property
      let t : I := ⟨l.val / 3, ⟨by linarith [hmem.1], by linarith [hmem.2]⟩⟩
      have rep : circleTraversal 3 t = v := by
        change ((3 * (l.val / 3) : ℝ) : AddCircle (3 : ℝ)) = v
        rw [show 3 * (l.val / 3) = l.val by ring]
        exact (AddCircle.equivIco (3 : ℝ) 0).symm_apply_apply v
      exact diffOff t (by change κ.symm (f (C (circleTraversal 3 t))) - κ.symm (f (z h)) = 0
                          rw [rep, eq, sub_self])
    refine ⟨off, ?_⟩
    rw [E.triangleWindingAngle_eq_in_chart xp xq pq R.chart (z h) off]
    have first : loopAngleChange (directionsFrom
        ⟨f ∘ C, f.continuous.comp C.continuous⟩ (f (z h))
        (fun ⟨t, eq⟩ ↦ off ⟨t, f.injective eq⟩)) =
        angleChange (directionPath diff diffOff) := rfl
    rw [first, ← angleChange_direction_mul diff diffOff d⁻¹ (inv_ne_zero dNe)]
    congr 1
    ext t
    change (((d⁻¹ * diff t).arg) : Real.Angle) = ((viewedFrom G h t).arg : Real.Angle)
    rw [diffEq]
  refine ⟨δ, δpos, fun h positive small ↦ ?_⟩
  obtain ⟨hp, hm, eq⟩ := jump h positive small
  obtain ⟨offP, eqP⟩ := changeEq h hp
  obtain ⟨offM, eqM⟩ := changeEq (-h) hm
  exact ⟨offP, offM, by rw [eqP, eqM, eq]⟩

/-- The positive crossing point lies in the counterclockwise sector from
the outgoing ray to the reverse incoming ray. The negative crossing point
lies in the other sector, and their net-angle difference is one turn. -/
theorem triangleWindingAngle_sector_crossing (R : LocalCurveRays E x)
    {r : ℝ} (hr : 0 < r) :
    let o := R.chart.homeo (E.point x)
    let a := R.tip ⟨p, xp⟩
    let b := R.tip ⟨q, xq⟩
    let θ := ccwDistance (rayAngle o a) (rayAngle o b)
    ∃ (z w : ℝ × ℝ) (hz : z ∉ range (E.triangleCircle xp xq pq))
        (hw : w ∉ range (E.triangleCircle xp xq pq)),
      R.chart.homeo z ∈ raySector o a r 0 θ ∧
      R.chart.homeo w ∈ raySector o a r θ (2 * Real.pi) ∧
      E.triangleWindingAngle xp xq pq z hz -
        E.triangleWindingAngle xp xq pq w hw = 2 * Real.pi := by
  intro o a b θ
  let κ := Complex.equivRealProdCLM
  obtain ⟨u, hu, small, δ, δpos, crossing⟩ := E.triangleWindingAngle_outgoing_crossing xp xq pq R hr
  let d := ((u / 2 : ℝ) : ℂ) * (κ.symm a - κ.symm o)
  let g (h : ℝ) := κ (κ.symm o + d + d * ((h : ℂ) * Complex.I))
  let z (h : ℝ) := R.chart.homeo.symm (g h)
  have g0 : g 0 = linePoint o a (u / 2) := by
    apply κ.symm.injective
    calc
      κ.symm (g 0) = κ.symm o + d := by simp [g]
      _ = κ.symm (linePoint o a (u / 2)) := (complex_linePoint o a (u / 2)).symm
  have centerSmall : rayRadius o (g 0) < r := by
    rw [g0, rayRadius_linePoint o a (half_pos hu.1).le]
    rw [rayRadius_linePoint o a hu.1.le] at small
    have nn : 0 ≤ rayRadius o a := norm_nonneg _
    nlinarith [mul_nonneg hu.1.le nn]
  have radiusNear : ∀ᶠ h in 𝓝 (0 : ℝ), rayRadius o (g h) < r := by
    have cont : Continuous g := by unfold g; fun_prop
    exact (((continuous_rayRadius o).comp cont).continuousAt.eventually_lt continuousAt_const
      centerSmall)
  let φ (h : ℝ) := (1 + (h : ℂ) * Complex.I).arg
  have phiCont : ContinuousAt φ 0 := by
    have h1 : (1 + ((0 : ℝ) : ℂ) * Complex.I) ∈ Complex.slitPlane := by
      left
      norm_num
    exact (Complex.continuousAt_arg h1).comp'
      (f := fun h : ℝ ↦ 1 + (h : ℂ) * Complex.I)
      ((by fun_prop : Continuous (fun h : ℝ ↦ 1 + (h : ℂ) * Complex.I)).continuousAt (x := 0))
  have phi0 : φ 0 = 0 := by simp [φ]
  have θlt : θ < 2 * Real.pi := (ccwDistance_rayAngle_range o a b).2
  have θpos : 0 < θ := by
    refine lt_of_le_of_ne (ccwDistance_rayAngle_range o a b).1 fun h ↦ ?_
    have equal := ccwDistance_rayAngle_eq_zero.mp h.symm
    exact pq.ne (congrArg Subtype.val (R.distinct equal))
  have angleNear : ∀ᶠ h in 𝓝 (0 : ℝ), φ h < θ ∧ θ - 2 * Real.pi < φ h :=
    (phiCont.eventually_lt continuousAt_const (by rwa [phi0])).and
      (continuousAt_const.eventually_lt phiCont (by rw [phi0]; linarith))
  obtain ⟨ε, εpos, near⟩ := Metric.mem_nhds_iff.mp (radiusNear.and angleNear)
  let h := min δ ε / 2
  have hp : 0 < h := half_pos (lt_min δpos εpos)
  have ht : h < δ := (half_lt_self (lt_min δpos εpos)).trans_le (min_le_left _ _)
  have he : h < ε := (half_lt_self (lt_min δpos εpos)).trans_le (min_le_right _ _)
  have nearP := near (show h ∈ Metric.ball 0 ε by
    rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hp])
  have nearM := near (show -h ∈ Metric.ball 0 ε by
    rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos hp])
  have w₀ : κ.symm a - κ.symm o ≠ 0 :=
    sub_ne_zero.mpr (fun eq ↦ R.away ⟨p, xp⟩ (κ.symm.injective eq))
  have displacement (t : ℝ) :
      κ.symm (g t) - κ.symm o = d * (1 + (t : ℂ) * Complex.I) := by
    simp only [g, κ.symm_apply_apply]
    ring
  have im (t : ℝ) : (1 + (t : ℂ) * Complex.I).im = t := by simp [Complex.mul_im]
  have unitNe (t : ℝ) : 1 + (t : ℂ) * Complex.I ≠ 0 := by
    intro eq
    have := congrArg Complex.re eq
    simpa [Complex.mul_re] using this
  have argD : d.arg = rayAngle o a :=
    Complex.arg_real_mul _ (half_pos hu.1)
  have angles (t : ℝ) :
      (φ t : Real.Angle) = (rayAngle o (g t) : Real.Angle) - (rayAngle o a : Real.Angle) := by
    have n : d ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr (half_pos hu.1).ne') w₀
    have eq := Complex.arg_mul_coe_angle n (unitNe t)
    change (((d * (1 + (t : ℂ) * Complex.I)).arg : ℝ) : Real.Angle) =
      (d.arg : Real.Angle) + (φ t : Real.Angle) at eq
    change (φ t : Real.Angle) =
      (((κ.symm (g t) - κ.symm o).arg : ℝ) : Real.Angle) - (rayAngle o a : Real.Angle)
    rw [displacement, eq, argD]
    abel
  have radiusPos (t : ℝ) : 0 < rayRadius o (g t) := by
    have n : d ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr (half_pos hu.1).ne') w₀
    change 0 < ‖κ.symm (g t) - κ.symm o‖
    rw [displacement]
    exact norm_pos_iff.mpr (mul_ne_zero n (unitNe t))
  have phiP : 0 < φ h := by
    have nn : 0 ≤ φ h := Complex.arg_nonneg_iff.mpr (by rw [im]; exact hp.le)
    refine lt_of_le_of_ne nn fun eq ↦ ?_
    exact hp.ne' ((im h).symm.trans ((Complex.arg_eq_zero_iff.mp eq.symm).2))
  have phiM : φ (-h) < 0 := Complex.arg_neg_iff.mpr (by rw [im]; linarith)
  have eqP := ccwDistance_rayAngle_eq_of_angle o a (g h)
    ⟨phiP.le, nearP.2.1.trans θlt⟩ (angles h)
  have eqM := ccwDistance_rayAngle_eq_of_angle o a (g (-h))
    (θ := φ (-h) + 2 * Real.pi) ⟨by linarith [nearM.2.2], by linarith⟩ (by
      rw [Real.Angle.coe_add, show ((2 * Real.pi : ℝ) : Real.Angle) = 0 from
        AddCircle.coe_period (2 * Real.pi), add_zero]
      exact angles (-h))
  obtain ⟨offP, offM, diff⟩ := crossing h hp ht
  refine ⟨z h, z (-h), offP, offM, ?_, ?_, diff⟩
  · change _ ∈ raySector o a r 0 θ
    rw [show R.chart.homeo (z h) = g h from R.chart.homeo.apply_symm_apply _]
    exact ⟨⟨radiusPos _, nearP.1⟩, by rw [eqP]; exact ⟨phiP, nearP.2.1⟩⟩
  · change _ ∈ raySector o a r θ (2 * Real.pi)
    rw [show R.chart.homeo (z (-h)) = g (-h) from R.chart.homeo.apply_symm_apply _]
    exact ⟨⟨radiusPos _, nearM.1⟩, by rw [eqM]; exact ⟨by linarith [nearM.2.2], by linarith⟩⟩

/-- The local chart can be shrunk at a corner while still meeting both
complementary sides in every open neighborhood of the charted corner. -/
theorem chart_corner_meets_both_sides (S : OpenTriangleSides (E.triangleTrace xp xq pq))
    (R : LocalCurveRays E x) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (center : R.chart.homeo (E.point x) ∈ U) :
    (U ∩ (R.chart.homeo '' S.inner)).Nonempty ∧
    (U ∩ (R.chart.homeo '' S.outer)).Nonempty := by
  have hx : E.point x ∈ E.triangleTrace xp xq pq :=
    (E.point_mem_triangleTrace xp xq pq).mpr (Or.inl rfl)
  obtain ⟨hi, ho⟩ := E.triangleTrace_frontiers xp xq pq S
  have meets (A : Set (ℝ × ℝ)) (hA : frontier A = E.triangleTrace xp xq pq) :
      (U ∩ (R.chart.homeo '' A)).Nonempty := by
    have cl : E.point x ∈ closure A := frontier_subset_closure (hA.symm ▸ hx)
    obtain ⟨z, hzU, hzA⟩ := mem_closure_iff.mp cl (R.chart.homeo ⁻¹' U)
      (hU.preimage R.chart.homeo.continuous) center
    exact ⟨R.chart.homeo z, hzU, ⟨z, hzA, rfl⟩⟩
  exact ⟨meets S.inner hi, meets S.outer ho⟩

/-- At a corner, the two angular sectors of a sufficiently small disk
belong to different Jordan sides. The order is a disjunction at this corner. -/
theorem chart_corner_sector_assignment (S : OpenTriangleSides (E.triangleTrace xp xq pq))
    (R : LocalCurveRays E x) :
    let o := R.chart.homeo (E.point x)
    let a := R.tip ⟨p, xp⟩
    let b := R.tip ⟨q, xq⟩
    let d := ccwDistance (rayAngle o a) (rayAngle o b)
    ∃ r > 0,
      (raySector o a r 0 d ⊆ R.chart.homeo '' S.inner ∧
        raySector o a r d (2 * Real.pi) ⊆ R.chart.homeo '' S.outer) ∨
      (raySector o a r 0 d ⊆ R.chart.homeo '' S.outer ∧
        raySector o a r d (2 * Real.pi) ⊆ R.chart.homeo '' S.inner) := by
  intro o a b d
  let f := R.chart.homeo
  let I := f '' S.inner
  let O := f '' S.outer
  let T := f '' E.triangleTrace xp xq pq
  obtain ⟨U, openU, baseU, trace⟩ := E.triangleTrace_chart_near_corner xp xq pq R
  obtain ⟨δ, δpos, ball⟩ := Metric.mem_nhds_iff.mp (openU.mem_nhds baseU)
  let r := min δ (min (rayRadius o a) (rayRadius o b))
  have apos : 0 < rayRadius o a :=
    lt_of_le_of_ne (norm_nonneg _) (fun h ↦ R.away ⟨p, xp⟩ (rayRadius_eq_zero.mp h.symm))
  have bpos : 0 < rayRadius o b :=
    lt_of_le_of_ne (norm_nonneg _) (fun h ↦ R.away ⟨q, xq⟩ (rayRadius_eq_zero.mp h.symm))
  have rpos : 0 < r := lt_min δpos (lt_min apos bpos)
  have small {z : ℝ × ℝ} (hz : rayRadius o z < r) : z ∈ U :=
    ball (Metric.mem_ball.mpr ((dist_le_rayRadius o z).trans_lt (hz.trans_le (min_le_left _ _))))
  have different : rayAngle o a ≠ rayAngle o b :=
    fun h ↦ pq.ne (congrArg Subtype.val (R.distinct h))
  have dRange := ccwDistance_rayAngle_range o a b
  have dpos : 0 < d := lt_of_le_of_ne dRange.1
    (fun h ↦ different (ccwDistance_rayAngle_eq_zero.mp h.symm))
  have disj : Disjoint I O := S.disjoint.image f.injective.injOn subset_union_left subset_union_right
  have compl : I ∪ O = Tᶜ := by
    change f '' S.inner ∪ f '' S.outer = (f '' E.triangleTrace xp xq pq)ᶜ
    rw [← image_union, S.complement, image_compl_eq f.bijective]
  have trace_mem {z : ℝ × ℝ} (hz : z ∈ U) :
      z ∈ T ↔ z ∈ linePoint o a '' Icc 0 1 ∪ linePoint o b '' Icc 0 1 := by
    constructor
    · intro h
      exact (show z ∈ U ∩ _ from trace ▸ (show z ∈ U ∩ T from ⟨hz, h⟩)).2
    · intro h
      exact (show z ∈ U ∩ T from trace.symm ▸ (show z ∈ U ∩ _ from ⟨hz, h⟩)).2
  let P := raySector o a r 0 d
  let Q := raySector o a r d (2 * Real.pi)
  have avoids {z : ℝ × ℝ} (rad : rayRadius o z ∈ Ioo 0 r)
      (na : ccwDistance (rayAngle o a) (rayAngle o z) ≠ 0)
      (nb : ccwDistance (rayAngle o a) (rayAngle o z) ≠ d) : z ∉ T := by
    intro hz
    have exclude {c : ℝ × ℝ} (h : z ∈ linePoint o c '' Icc 0 1) :
        rayAngle o z = rayAngle o c := by
      obtain ⟨t, ht, rfl⟩ := h
      have tpos : 0 < t := lt_of_le_of_ne ht.1 fun eq ↦ by
        have : linePoint o c t = o := by simp [← eq, linePoint]
        exact rad.1.ne' (by simp [this])
      exact rayAngle_linePoint o c tpos
    rcases (trace_mem (small rad.2)).mp hz with ha | hb
    · exact na (ccwDistance_rayAngle_eq_zero.mpr (exclude ha).symm)
    · exact nb (congrArg (ccwDistance (rayAngle o a)) (exclude hb))
  have partition {z : ℝ × ℝ} (rad : rayRadius o z < r) (off : z ∉ T) : z ∈ P ∪ Q := by
    have centerTrace : o ∈ T := mem_image_of_mem f
      ((E.point_mem_triangleTrace xp xq pq).mpr (Or.inl rfl))
    have positive : 0 < rayRadius o z := lt_of_le_of_ne (norm_nonneg _) fun h ↦
      off ((rayRadius_eq_zero.mp h.symm).symm ▸ centerTrace)
    let θ := ccwDistance (rayAngle o a) (rayAngle o z)
    have θRange : θ ∈ Ico 0 (2 * Real.pi) := ccwDistance_rayAngle_range o a z
    have θpos : 0 < θ := lt_of_le_of_ne θRange.1 fun eq ↦
      off ((trace_mem (small rad)).mpr (Or.inl
        (mem_lineSegment_of_rayAngle (R.away ⟨p, xp⟩)
          (ccwDistance_rayAngle_eq_zero.mp eq.symm).symm
          (rad.le.trans ((min_le_right _ _).trans (min_le_left _ _))))))
    rcases lt_trichotomy θ d with lt | eq | lt
    · exact Or.inl ⟨⟨positive, rad⟩, ⟨θpos, lt⟩⟩
    · exact (off ((trace_mem (small rad)).mpr (Or.inr
        (mem_lineSegment_of_rayAngle (R.away ⟨q, xq⟩) (ccwDistance_rayAngle_injective o a eq)
          (rad.le.trans ((min_le_right _ _).trans (min_le_right _ _))))))).elim
    · exact Or.inr ⟨⟨positive, rad⟩, ⟨lt, θRange.2⟩⟩
  have pSub : P ⊆ I ∪ O := fun _ ⟨hr, ha⟩ ↦
    compl.symm ▸ (show _ ∈ Tᶜ from avoids hr ha.1.ne' ha.2.ne)
  have qSub : Q ⊆ I ∪ O := fun _ ⟨hr, ha⟩ ↦
    compl.symm ▸ (show _ ∈ Tᶜ from avoids hr (dpos.trans ha.1).ne' ha.1.ne')
  have iOpen : IsOpen I := f.isOpenMap _ S.innerOpen
  have oOpen : IsOpen O := f.isOpenMap _ S.outerOpen
  have pConn : IsPreconnected P := isPreconnected_raySector o a le_rfl dRange.2.le
  have qConn : IsPreconnected Q := isPreconnected_raySector o a dpos.le le_rfl
  have pSide := pConn.subset_or_subset iOpen oOpen disj pSub
  have qSide := qConn.subset_or_subset iOpen oOpen disj qSub
  let disk := {z | rayRadius o z < r}
  obtain ⟨⟨i, ir, hi⟩, ⟨j, jr, hj⟩⟩ := E.chart_corner_meets_both_sides xp xq pq S R
    (U := disk) (isOpen_lt (continuous_rayRadius o) continuous_const) (by
      change rayRadius o o < r
      simpa using rpos)
  have iOff : i ∉ T := fun h ↦ (show i ∈ Tᶜ from compl ▸ (show i ∈ I ∪ O from Or.inl hi)) h
  have jOff : j ∉ T := fun h ↦ (show j ∈ Tᶜ from compl ▸ (show j ∈ I ∪ O from Or.inr hj)) h
  refine ⟨r, rpos, ?_⟩
  rcases pSide with hp | hp <;> rcases qSide with hq | hq
  · exact (Set.disjoint_left.mp disj ((partition jr jOff).elim (@hp j) (@hq j)) hj).elim
  · exact Or.inl ⟨hp, hq⟩
  · exact Or.inr ⟨hp, hq⟩
  · exact (Set.disjoint_left.mp disj hi ((partition ir iOff).elim (@hp i) (@hq i))).elim

/-- The global difference of the inner and outer winding angles determines
which of the two sectors at this corner is the inner side. -/
theorem chart_corner_sector_of_winding (S : OpenTriangleSides (E.triangleTrace xp xq pq))
    (R : LocalCurveRays E x) {i o : ℝ × ℝ}
    (hi : i ∈ S.inner) (ho : o ∈ S.outer)
    (hi' : i ∉ range (E.triangleCircle xp xq pq))
    (ho' : o ∉ range (E.triangleCircle xp xq pq)) :
    let center := R.chart.homeo (E.point x)
    let a := R.tip ⟨p, xp⟩
    let b := R.tip ⟨q, xq⟩
    let θ := ccwDistance (rayAngle center a) (rayAngle center b)
    let Δ := E.triangleWindingAngle xp xq pq i hi' - E.triangleWindingAngle xp xq pq o ho'
    ∃ r > 0,
      (Δ = 2 * Real.pi ∧ raySector center a r 0 θ ⊆ R.chart.homeo '' S.inner ∧
        raySector center a r θ (2 * Real.pi) ⊆ R.chart.homeo '' S.outer) ∨
      (Δ = -(2 * Real.pi) ∧ raySector center a r 0 θ ⊆ R.chart.homeo '' S.outer ∧
        raySector center a r θ (2 * Real.pi) ⊆ R.chart.homeo '' S.inner) := by
  intro center a b θ Δ
  obtain ⟨r, hr, sectors⟩ := E.chart_corner_sector_assignment xp xq pq S R
  obtain ⟨z, w, hz, hw, zp, wp, jump⟩ :=
    E.triangleWindingAngle_sector_crossing xp xq pq R hr
  have pull {A : Set (ℝ × ℝ)} {y : ℝ × ℝ} (mem : R.chart.homeo y ∈ R.chart.homeo '' A) :
      y ∈ A := by
    obtain ⟨x, hx, eq⟩ := mem
    exact R.chart.homeo.injective eq ▸ hx
  rcases sectors with ⟨first, second⟩ | ⟨first, second⟩
  · have zi := E.triangleWindingAngle_eq_on_side xp xq pq S hz hi'
      (Or.inl ⟨pull (first zp), hi⟩)
    have wo := E.triangleWindingAngle_eq_on_side xp xq pq S hw ho'
      (Or.inr ⟨pull (second wp), ho⟩)
    exact ⟨r, hr, Or.inl ⟨by simpa only [Δ, zi, wo] using jump, first, second⟩⟩
  · have zo := E.triangleWindingAngle_eq_on_side xp xq pq S hz ho'
      (Or.inr ⟨pull (first zp), ho⟩)
    have wi := E.triangleWindingAngle_eq_on_side xp xq pq S hw hi'
      (Or.inl ⟨pull (second wp), hi⟩)
    have eq : Δ = -(2 * Real.pi) := by dsimp [Δ]; linarith
    exact ⟨r, hr, Or.inr ⟨eq, first, second⟩⟩

/-- Jordan separation and the proved cut give two induced pieces whose
intersection is exactly the triangle and which together contain every edge. -/
theorem triangle_cut_of_jordan :
    ∃ S : OpenTriangleSides (E.triangleTrace xp xq pq),
      (∀ w, w ∈ E.outerVertices xp xq pq S ∧ w ∈ E.innerVertices xp xq pq S ↔
        w = x ∨ w = p ∨ w = q) ∧
      (∀ w, w ∈ E.outerVertices xp xq pq S ∨ w ∈ E.innerVertices xp xq pq S) ∧
      (∀ ⦃u v⦄, G.Adj u v →
        (u ∈ E.outerVertices xp xq pq S ∧ v ∈ E.outerVertices xp xq pq S) ∨
        (u ∈ E.innerVertices xp xq pq S ∧ v ∈ E.innerVertices xp xq pq S)) := by
  obtain ⟨S⟩ := E.triangle_openSides_of_jordan xp xq pq
  exact ⟨S, E.split_boundary xp xq pq S, E.split_cover xp xq pq S,
    fun {_ _} e ↦ E.split_edges xp xq pq S e⟩

/-- One Jordan side of a triangle has no graph vertices if a corner is cubic
and deleting the other two corners leaves the graph connected. -/
theorem triangle_empty_side_of_cubic_corner [Fintype (G.neighborSet p)]
    (degree : G.degree p = 3) (connected : (G.induce ({x, q}ᶜ : Set V)).Connected) :
    ∃ S : OpenTriangleSides (E.triangleTrace xp xq pq),
      E.outerVertices xp xq pq S = ({x, p, q} : Set V) ∨
      E.innerVertices xp xq pq S = ({x, p, q} : Set V) := by
  classical
  obtain ⟨S, boundary, _, edges⟩ := E.triangle_cut_of_jordan xp xq pq
  let O := E.outerVertices xp xq pq S
  let I := E.innerVertices xp xq pq S
  let side (w : V) : Bool := decide (w ∈ O)
  have not_both {w : V} (off : OffTriangle x p q w) (ho : w ∈ O) (hi : w ∈ I) : False := by
    rcases (boundary w).mp ⟨ho, hi⟩ with h | h | h
    · exact off.1 h
    · exact off.2.1 h
    · exact off.2.2 h
  have same {u v : V} (hu : OffTriangle x p q u) (hv : OffTriangle x p q v)
      (edge : G.Adj u v) : side u = side v := by
    have endpoints : (u ∈ O ∧ v ∈ O) ∨ (u ∈ I ∧ v ∈ I) := edges edge
    rcases endpoints with ⟨ho, ho'⟩ | ⟨hi, hi'⟩
    · simp [side, ho, ho']
    · have no : u ∉ O := fun ho ↦ not_both hu ho hi
      have no' : v ∉ O := fun ho ↦ not_both hv ho hi'
      simp [side, no, no']
  obtain ⟨label, all⟩ := exists_common_triangle_side xp xq pq side @same degree connected
  have on_triangle (w : V) : w ∈ ({x, p, q} : Set V) ↔ w ∈ O ∧ w ∈ I := by
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using (boundary w).symm
  have off_triangle {w : V} (h : w ∉ ({x, p, q} : Set V)) : OffTriangle x p q w := by
    simpa only [OffTriangle, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] using h
  refine ⟨S, ?_⟩
  cases label with
  | false =>
    left
    ext w
    change w ∈ O ↔ w ∈ ({x, p, q} : Set V)
    refine ⟨fun ho ↦ ?_, fun hw ↦ ((on_triangle w).mp hw).1⟩
    by_contra hw
    simpa [side, ho] using all w (off_triangle hw)
  | true =>
    right
    ext w
    change w ∈ I ↔ w ∈ ({x, p, q} : Set V)
    refine ⟨fun hi ↦ ?_, fun hw ↦ ((on_triangle w).mp hw).2⟩
    by_contra hw
    have off := off_triangle hw
    have ho : w ∈ O := by simpa [side] using all w off
    exact not_both off ho hi

/-- One open Jordan side is disjoint from all drawn vertices under the
degree and deletion-connectivity hypotheses. -/
theorem triangle_vertex_free_side_of_cubic_corner [Fintype (G.neighborSet p)]
    (degree : G.degree p = 3) (connected : (G.induce ({x, q}ᶜ : Set V)).Connected) :
    ∃ (S : OpenTriangleSides (E.triangleTrace xp xq pq)) (A : Set (ℝ × ℝ)),
      (A = S.inner ∨ A = S.outer) ∧ ∀ w, E.point w ∉ A := by
  obtain ⟨S, empty⟩ := E.triangle_empty_side_of_cubic_corner xp xq pq degree connected
  have avoid (A : Set (ℝ × ℝ)) (side : A ⊆ S.inner ∪ S.outer)
      (onTriangle : ∀ w, E.point w ∈ A → w ∈ ({x, p, q} : Set V)) :
      ∀ w, E.point w ∉ A := by
    intro w hw
    have htrace := (E.point_mem_triangleTrace xp xq pq).mpr
      (by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using onTriangle w hw)
    exact (show E.point w ∈ (E.triangleTrace xp xq pq)ᶜ from
      S.complement ▸ side hw) htrace
  rcases empty with ho | hi
  · exact ⟨S, S.outer, Or.inr rfl, avoid _ subset_union_right
      (fun w hw ↦ ho ▸ (show w ∈ E.outerVertices xp xq pq S from Or.inr hw))⟩
  · exact ⟨S, S.inner, Or.inl rfl, avoid _ subset_union_left
      (fun w hw ↦ hi ▸ (show w ∈ E.innerVertices xp xq pq S from Or.inr hw))⟩

end CurveEmbedding

namespace ChartedCurveEmbedding

private theorem transfer_side {s t A : Set (ℝ × ℝ)} (h : s = t) (P : OpenTriangleSides s)
    (hs : A = P.inner ∨ A = P.outer) :
    A = (h ▸ P : OpenTriangleSides t).inner ∨ A = (h ▸ P : OpenTriangleSides t).outer := by
  cases h
  exact hs

/-- At an individual charted corner, a vertex-free Jordan side forces one
of the two immediate turns. This statement does not choose a traversal
direction for the whole triangle. -/
private theorem turn_of_empty_chart_sector {V : Type*} {G : SimpleGraph V}
    [∀ v, Fintype (G.neighborSet v)] (D : ChartedCurveEmbedding G) {x p q : V}
    (xp : G.Adj x p) (xq : G.Adj x q) (pq : G.Adj p q)
    (S : OpenTriangleSides (D.toCurveEmbedding.triangleTrace xp xq pq))
    (A : Set (ℝ × ℝ)) (side : A = S.inner ∨ A = S.outer)
    (emptySide : ∀ w, D.point w ∉ A) (r : ℝ) (hr : 0 < r) (forward : Bool) :
    let R := D.rays x
    let o := R.chart.homeo (D.point x)
    let a := R.tip ⟨p, xp⟩
    let b := R.tip ⟨q, xq⟩
    let d := ccwDistance (rayAngle o a) (rayAngle o b)
    (if forward then raySector o a r 0 d ⊆ R.chart.homeo '' A
      else raySector o a r d (2 * Real.pi) ⊆ R.chart.homeo '' A) →
    if forward then D.rotation x ⟨p, xp⟩ = ⟨q, xq⟩
    else D.rotation x ⟨q, xq⟩ = ⟨p, xp⟩ := by
  intro R o a b d
  let E := D.toCurveEmbedding
  have meets {lo hi : ℝ} (sub : raySector o a r lo hi ⊆ R.chart.homeo '' A)
      (c : G.neighborSet x) (angle : ccwDistance (rayAngle o a) (rayAngle o (R.tip c)) ∈ Ioo lo hi) :
      (linePoint o (R.tip c) '' Ioc 0 1 ∩ (R.chart.homeo '' A)).Nonempty := by
    let length := rayRadius o (R.tip c)
    have positive : 0 < length := lt_of_le_of_ne (norm_nonneg _) fun h ↦
      R.away c (rayRadius_eq_zero.mp h.symm)
    let t := min (1 / 2) (r / (2 * length))
    have tpos : 0 < t := lt_min (by norm_num) (div_pos hr (by positivity))
    have bound : t * length ≤ r / 2 := by
      have ht := min_le_right (1 / 2 : ℝ) (r / (2 * length))
      have ht' := (le_div_iff₀ (show 0 < 2 * length by positivity)).mp ht
      linarith
    refine ⟨linePoint o (R.tip c) t, ⟨t, ⟨tpos, (min_le_left _ _).trans (by norm_num)⟩, rfl⟩,
      sub ⟨?_, ?_⟩⟩
    · rw [rayRadius_linePoint o (R.tip c) tpos.le]
      exact ⟨mul_pos tpos positive, bound.trans_lt (by linarith)⟩
    · rwa [rayAngle_linePoint o (R.tip c) tpos]
  cases forward with
  | true =>
    intro first
    exact CurveEmbedding.rotation_eq_of_empty_sector
      D xp xq pq S A side emptySide (fun c lo hi ↦ meets first c ⟨lo, hi⟩)
  | false =>
    intro second
    have h := E.triangleTrace_swap xp xq pq
    let S' : OpenTriangleSides (E.triangleTrace xq xp pq.symm) := h.symm ▸ S
    refine CurveEmbedding.rotation_eq_of_empty_sector
      D xq xp pq.symm S' A (transfer_side h.symm S side) emptySide ?_
    intro c lo hi
    exact meets second c ⟨ccwDistance_rayAngle_swap lo hi, (ccwDistance_rayAngle_range o a _).2⟩

/-- At an individual charted corner, a vertex-free Jordan side forces one
of the two immediate turns. -/
theorem triangle_consecutive_of_vertex_free_side {V : Type*} {G : SimpleGraph V}
    [∀ v, Fintype (G.neighborSet v)] (D : ChartedCurveEmbedding G) {x p q : V}
    (xp : G.Adj x p) (xq : G.Adj x q) (pq : G.Adj p q)
    (S : OpenTriangleSides (D.toCurveEmbedding.triangleTrace xp xq pq))
    (A : Set (ℝ × ℝ)) (side : A = S.inner ∨ A = S.outer)
    (emptySide : ∀ w, D.point w ∉ A) :
    D.rotation x ⟨p, xp⟩ = ⟨q, xq⟩ ∨ D.rotation x ⟨q, xq⟩ = ⟨p, xp⟩ := by
  obtain ⟨r, hr, sectors⟩ := D.toCurveEmbedding.chart_corner_sector_assignment xp xq pq S (D.rays x)
  have forward := turn_of_empty_chart_sector D xp xq pq S A side emptySide r hr true
  have reverse := turn_of_empty_chart_sector D xp xq pq S A side emptySide r hr false
  rcases sectors with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rcases side with h | h
  · exact Or.inl (forward (h.symm ▸ h₁))
  · exact Or.inr (reverse (h.symm ▸ h₂))
  · exact Or.inr (reverse (h.symm ▸ h₂))
  · exact Or.inl (forward (h.symm ▸ h₁))

/-- Under the cubic-corner and deletion-connectivity conditions, the triangle
edges are consecutive at all three vertices of the charted embedding. -/
theorem triangle_corners_consecutive_of_cubic_corner {V : Type*} {G : SimpleGraph V}
    [∀ v, Fintype (G.neighborSet v)] (D : ChartedCurveEmbedding G) {x p q : V}
    (xp : G.Adj x p) (xq : G.Adj x q) (pq : G.Adj p q)
    (degree : G.degree p = 3) (connected : (G.induce ({x, q}ᶜ : Set V)).Connected) :
    (D.rotation x ⟨p, xp⟩ = ⟨q, xq⟩ ∨ D.rotation x ⟨q, xq⟩ = ⟨p, xp⟩) ∧
    (D.rotation p ⟨q, pq⟩ = ⟨x, xp.symm⟩ ∨ D.rotation p ⟨x, xp.symm⟩ = ⟨q, pq⟩) ∧
    (D.rotation q ⟨x, xq.symm⟩ = ⟨p, pq.symm⟩ ∨ D.rotation q ⟨p, pq.symm⟩ = ⟨x, xq.symm⟩) := by
  let E := D.toCurveEmbedding
  obtain ⟨S, A, side, empty⟩ := E.triangle_vertex_free_side_of_cubic_corner xp xq pq degree connected
  have rotated {v u w : V} (vu : G.Adj v u) (vw : G.Adj v w) (uw : G.Adj u w)
      (h : E.triangleTrace vu vw uw = E.triangleTrace xp xq pq) :
      D.rotation v ⟨u, vu⟩ = ⟨w, vw⟩ ∨ D.rotation v ⟨w, vw⟩ = ⟨u, vu⟩ := by
    let S' : OpenTriangleSides (E.triangleTrace vu vw uw) := h.symm ▸ S
    exact D.triangle_consecutive_of_vertex_free_side vu vw uw S' A (transfer_side h.symm S side) empty
  have cycleP := E.triangleTrace_cycle xp xq pq
  have cycleQ := E.triangleTrace_cycle pq xp.symm xq.symm
  exact ⟨D.triangle_consecutive_of_vertex_free_side xp xq pq S A side empty,
    rotated pq xp.symm xq.symm cycleP, rotated xq.symm pq.symm xp (cycleQ.trans cycleP)⟩

/-- A vertex-free Jordan side traces a face in the charted rotation. All
three turns use the orientation determined by the same winding difference. -/
theorem facial_triangle_of_vertex_free_side {V : Type*} {G : SimpleGraph V}
    [∀ v, Fintype (G.neighborSet v)] (D : ChartedCurveEmbedding G) {x p q : V}
    (xp : G.Adj x p) (xq : G.Adj x q) (pq : G.Adj p q)
    (S : OpenTriangleSides (D.toCurveEmbedding.triangleTrace xp xq pq))
    (innerEmpty : Bool)
    (empty : ∀ w, D.point w ∉ (if innerEmpty then S.inner else S.outer)) :
    FacialTriangle D.rotation xp xq pq := by
  let E := D.toCurveEmbedding
  let T := E.triangleTrace xp xq pq
  obtain ⟨i, hi⟩ := S.innerConnected.nonempty
  obtain ⟨o, ho⟩ := S.outerConnected.nonempty
  have avoid {z : ℝ × ℝ} (mem : z ∈ S.inner ∪ S.outer) :
      z ∉ range (E.triangleCircle xp xq pq) := by
    rw [E.triangleCircle_range xp xq pq]
    change z ∈ Tᶜ
    exact S.complement ▸ mem
  let hi' := avoid (Or.inl hi)
  let ho' := avoid (Or.inr ho)
  let Δ := E.triangleWindingAngle xp xq pq i hi' - E.triangleWindingAngle xp xq pq o ho'
  let A := if innerEmpty then S.inner else S.outer
  let forward := innerEmpty == decide (0 < Δ)
  have cast_sides {s t : Set (ℝ × ℝ)} (h : s = t) (B : OpenTriangleSides s) :
      (h ▸ B : OpenTriangleSides t).inner = B.inner ∧
      (h ▸ B : OpenTriangleSides t).outer = B.outer := by
    cases h
    exact ⟨rfl, rfl⟩
  have corner {v u w : V} (vu : G.Adj v u) (vw : G.Adj v w) (uw : G.Adj u w)
      (traceEq : E.triangleTrace vu vw uw = T)
      (wind : ∀ (z : ℝ × ℝ)
        (hz : z ∉ range (E.triangleCircle xp xq pq)) (hz' : z ∉ range (E.triangleCircle vu vw uw)),
        E.triangleWindingAngle vu vw uw z hz' = E.triangleWindingAngle xp xq pq z hz) :
      if forward then D.rotation v ⟨u, vu⟩ = ⟨w, vw⟩
        else D.rotation v ⟨w, vw⟩ = ⟨u, vu⟩ := by
    let S' : OpenTriangleSides (E.triangleTrace vu vw uw) := traceEq.symm ▸ S
    obtain ⟨inEq, outEq⟩ := cast_sides traceEq.symm S
    have inMem : i ∈ S'.inner := inEq.symm ▸ hi
    have outMem : o ∈ S'.outer := outEq.symm ▸ ho
    have offI : i ∉ range (E.triangleCircle vu vw uw) := by
      rw [E.triangleCircle_range vu vw uw, traceEq]
      change i ∉ E.triangleTrace xp xq pq
      rw [← E.triangleCircle_range xp xq pq]
      exact hi'
    have offO : o ∉ range (E.triangleCircle vu vw uw) := by
      rw [E.triangleCircle_range vu vw uw, traceEq]
      change o ∉ E.triangleTrace xp xq pq
      rw [← E.triangleCircle_range xp xq pq]
      exact ho'
    obtain ⟨r, hr, sectors⟩ :=
      E.chart_corner_sector_of_winding vu vw uw S' (D.rays v) inMem outMem offI offO
    rw [wind i hi' offI, wind o ho' offO] at sectors
    have inside : innerEmpty = true → A = S'.inner := by
      intro h
      simpa [A, h] using inEq.symm
    have outside : innerEmpty = false → A = S'.outer := by
      intro h
      simpa [A, h] using outEq.symm
    have side : A = S'.inner ∨ A = S'.outer := by
      cases label : innerEmpty
      · exact Or.inr (outside label)
      · exact Or.inl (inside label)
    have turn := turn_of_empty_chart_sector D vu vw uw S' A side empty r hr
    rcases sectors with ⟨plus, first, second⟩ | ⟨minus, first, second⟩
    · have pos : 0 < Δ := by change 0 < _ - _; rw [plus]; positivity
      cases label : innerEmpty
      · have rev := turn false (by simpa using (outside label).symm ▸ second)
        simpa [forward, label, pos] using rev
      · have fwd := turn true (by simpa using (inside label).symm ▸ first)
        simpa [forward, label, pos] using fwd
    · have neg : ¬ 0 < Δ := by change ¬ 0 < _ - _; rw [minus]; linarith [Real.pi_pos]
      cases label : innerEmpty
      · have fwd := turn true (by simpa using (outside label).symm ▸ first)
        simpa [forward, label, neg] using fwd
      · have rev := turn false (by simpa using (inside label).symm ▸ second)
        simpa [forward, label, neg] using rev
  have cycleP := E.triangleTrace_cycle xp xq pq
  have cycleQ := E.triangleTrace_cycle pq xp.symm xq.symm
  have atX := corner xp xq pq rfl (fun _ _ _ ↦ rfl)
  have atP := corner pq xp.symm xq.symm cycleP (E.triangleWindingAngle_cycle xp xq pq)
  have atQ := corner xq.symm pq.symm xp (cycleQ.trans cycleP) (by
    intro z hz hz'
    have offP : z ∉ range (E.triangleCircle pq xp.symm xq.symm) := by
      rw [E.triangleCircle_range pq xp.symm xq.symm, cycleP, ← E.triangleCircle_range xp xq pq]
      exact hz
    exact (E.triangleWindingAngle_cycle pq xp.symm xq.symm z offP hz').trans
      (E.triangleWindingAngle_cycle xp xq pq z hz offP))
  cases chosen : forward
  · exact Or.inl ⟨by simpa [chosen] using atX, by simpa [chosen] using atP,
      by simpa [chosen] using atQ⟩
  · exact Or.inr ⟨by simpa [chosen] using atX, by simpa [chosen] using atQ,
      by simpa [chosen] using atP⟩

/-- A cubic corner with connectivity after deleting the other two corners
forces a facial triangle for the original charted curve embedding. -/
theorem facial_triangle_of_cubic_corner {V : Type*} {G : SimpleGraph V}
    [∀ v, Fintype (G.neighborSet v)] (D : ChartedCurveEmbedding G) {x p q : V}
    (xp : G.Adj x p) (xq : G.Adj x q) (pq : G.Adj p q)
    (degree : G.degree p = 3) (connected : (G.induce ({x, q}ᶜ : Set V)).Connected) :
    FacialTriangle D.rotation xp xq pq := by
  obtain ⟨S, A, side, empty⟩ :=
    D.toCurveEmbedding.triangle_vertex_free_side_of_cubic_corner xp xq pq degree connected
  rcases side with h | h
  · exact D.facial_triangle_of_vertex_free_side xp xq pq S true (by simpa [h] using empty)
  · exact D.facial_triangle_of_vertex_free_side xp xq pq S false (by simpa [h] using empty)

end ChartedCurveEmbedding

end Erdos64.PlanarSixHub
