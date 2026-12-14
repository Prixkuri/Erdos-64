import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Piecewise
import Mathlib.Topology.TietzeExtension

namespace Erdos64.PlanarSixHub

open Set Topology
open scoped unitInterval

private theorem addCircle_coe_covering (p : ℝ) [Fact (0 < p)] :
    IsCoveringMap ((↑) : ℝ → AddCircle p) := by
  intro x
  let a : ℝ := (AddCircle.equivIco p 0 x : ℝ) - p / 2
  let e := AddCircle.openPartialHomeomorphCoe p a
  have xMem : x ∈ e.target := by
    let b : ℝ := AddCircle.equivIco p 0 x
    have hb : (b : AddCircle p) = x := (AddCircle.equivIco p 0).symm_apply_apply _
    have pos := (Fact.out : 0 < p)
    exact hb ▸ e.map_source (show b ∈ Ioo a (a + p) from ⟨by dsimp [a, b]; linarith,
      by dsimp [a, b]; linarith⟩)
  let U := e.target
  let F := AddSubgroup.zmultiples p
  let lift (y : U) : ℝ := e.symm y.val
  have lift_cont : Continuous lift :=
    continuousOn_iff_continuous_restrict.mp e.continuousOn_invFun
  have lift_coe (y : U) : (lift y : AddCircle p) = y :=
    e.right_inv y.property
  have zero_iff (z : ℝ) : (z : AddCircle p) = 0 ↔ z ∈ F := by
    rw [AddCircle.coe_eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
  let forward (u : (((↑) : ℝ → AddCircle p) ⁻¹' U : Set ℝ)) : U × F :=
    let y : U := ⟨(u.val : AddCircle p), u.property⟩
    (y, ⟨u.val - lift y, (zero_iff _).mp (by rw [AddCircle.coe_sub, lift_coe, sub_self])⟩)
  let backward (v : U × F) : (((↑) : ℝ → AddCircle p) ⁻¹' U : Set ℝ) :=
    ⟨lift v.1 + v.2.val, by
      change ((lift v.1 + v.2.val : ℝ) : AddCircle p) ∈ U
      rw [AddCircle.coe_add, lift_coe, (zero_iff _).mpr v.2.property, add_zero]
      exact v.1.property⟩
  have coord : Continuous
      (fun u : (((↑) : ℝ → AddCircle p) ⁻¹' U : Set ℝ) ↦
        (⟨(u.val : AddCircle p), u.property⟩ : U)) :=
    ((AddCircle.continuous_mk' p).comp continuous_subtype_val).subtype_mk _
  have cover : IsEvenlyCovered ((↑) : ℝ → AddCircle p) x F := by
    refine ⟨inferInstance, U, xMem, e.open_target, e.open_target.preimage
      (AddCircle.continuous_mk' p), ?_, ?_⟩
    · exact
        { toFun := forward
          invFun := backward
          left_inv := by
            intro u
            apply Subtype.ext
            change lift (forward u).1 + (u.val - lift (forward u).1) = u.val
            abel
          right_inv := by
            intro ⟨y, n⟩
            have base : (forward (backward (y, n))).1 = y := by
              apply Subtype.ext
              change ((lift y + n.val : ℝ) : AddCircle p) = y.val
              rw [AddCircle.coe_add, lift_coe, (zero_iff _).mpr n.property, add_zero]
            refine Prod.ext base (Subtype.ext ?_)
            change lift y + n.val - lift (forward (backward (y, n))).1 = n.val
            rw [base]
            abel
          continuous_toFun := coord.prodMk
            ((continuous_subtype_val.sub (lift_cont.comp coord)).subtype_mk _)
          continuous_invFun := ((lift_cont.comp continuous_fst).add
            (continuous_subtype_val.comp continuous_snd)).subtype_mk _ }
    · intro u
      rfl
  exact cover.to_isEvenlyCovered_preimage

private noncomputable def angleLift {p : ℝ} [Fact (0 < p)]
    (γ : C(I, AddCircle p)) : C(I, ℝ) :=
  let a := AddCircle.equivIco p 0 (γ 0)
  (addCircle_coe_covering p).liftPath γ a
    ((AddCircle.equivIco p 0).symm_apply_apply _).symm

/-- The real increase of a continuously lifted angle. For a closed path it
is an integral multiple of the period. -/
noncomputable def angleChange {p : ℝ} [Fact (0 < p)] (γ : C(I, AddCircle p)) : ℝ :=
  angleLift γ 1 - angleLift γ 0

private theorem angleLift_coe {p : ℝ} [Fact (0 < p)] (γ : C(I, AddCircle p)) (t : I) :
    (angleLift γ t : AddCircle p) = γ t :=
  congr_fun ((addCircle_coe_covering p).liftPath_lifts γ _
    ((AddCircle.equivIco p 0).symm_apply_apply (γ 0)).symm) t

/-- Any continuous real lift computes the same net change. -/
theorem angleChange_eq_sub_of_lift {p : ℝ} [Fact (0 < p)]
    (γ : C(I, AddCircle p)) (l : C(I, ℝ))
    (hl : ∀ t, (l t : AddCircle p) = γ t) :
    angleChange γ = l 1 - l 0 := by
  let d (t : I) : AddSubgroup.zmultiples p :=
    ⟨l t - angleLift γ t, AddSubgroup.mem_zmultiples_iff.mpr
      ((AddCircle.coe_eq_zero_iff p).mp (by rw [AddCircle.coe_sub, hl, angleLift_coe, sub_self]))⟩
  have cont : Continuous d := (l.continuous.sub (angleLift γ).continuous).subtype_mk _
  have same := congrArg Subtype.val
    (PreconnectedSpace.constant inferInstance cont (x := 0) (y := 1))
  change l 0 - angleLift γ 0 = l 1 - angleLift γ 1 at same
  unfold angleChange
  linarith

/-- Net angle change varies continuously in a continuous family of paths.
The paths may have different endpoints and need not be closed. -/
theorem continuous_angleChange_family {p : ℝ} [Fact (0 < p)]
    {Y : Type*} [TopologicalSpace Y] (H : C(I × Y, AddCircle p)) :
    Continuous (fun y ↦ angleChange
      ⟨fun t ↦ H (t, y), H.continuous.comp (continuous_id.prodMk continuous_const)⟩) := by
  rw [continuous_iff_continuousAt]
  intro y
  let start : Y → AddCircle p := fun z ↦ H (0, z)
  have startCont : Continuous start := H.continuous.comp (continuous_const.prodMk continuous_id)
  let a : ℝ := (AddCircle.equivIco p 0 (start y) : ℝ) - p / 2
  let e := AddCircle.openPartialHomeomorphCoe p a
  let U := start ⁻¹' e.target
  have yU : y ∈ U := by
    let b : ℝ := AddCircle.equivIco p 0 (start y)
    have hb : (b : AddCircle p) = start y := (AddCircle.equivIco p 0).symm_apply_apply _
    have pos := (Fact.out : 0 < p)
    change start y ∈ e.target
    exact hb ▸ e.map_source (show b ∈ Ioo a (a + p) from ⟨by dsimp [a, b]; linarith,
      by dsimp [a, b]; linarith⟩)
  let f : C(U, ℝ) :=
    ⟨fun z ↦ e.symm (start z),
      (continuousOn_iff_continuous_restrict.mp e.continuousOn_invFun).comp
        ((startCont.comp continuous_subtype_val).subtype_mk (fun z : U ↦ z.property))⟩
  let H' : C(I × U, AddCircle p) :=
    ⟨fun t ↦ H (t.1, t.2), H.continuous.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))⟩
  let cov := addCircle_coe_covering p
  have base (z : U) : H' (0, z) = (f z : AddCircle p) :=
    (e.right_inv z.property).symm
  let L := cov.liftHomotopy H' f base
  have liftEq (t : I) (z : U) : (L (t, z) : AddCircle p) = H (t, z) :=
    congr_fun (cov.liftHomotopy_lifts H' f base) (t, z)
  have cont : Continuous (fun z : U ↦ L (1, z) - L (0, z)) :=
    (L.continuous.comp (continuous_const.prodMk continuous_id)).sub
      (L.continuous.comp (continuous_const.prodMk continuous_id))
  have onU : ContinuousOn (fun z ↦ angleChange
      ⟨fun t ↦ H (t, z), H.continuous.comp (continuous_id.prodMk continuous_const)⟩) U := by
    apply continuousOn_iff_continuous_restrict.mpr
    refine cont.congr fun z ↦ ?_
    let l : C(I, ℝ) := ⟨fun t ↦ L (t, z), L.continuous.comp (continuous_id.prodMk continuous_const)⟩
    exact (angleChange_eq_sub_of_lift _ l (fun t ↦ liftEq t z)).symm
  exact onU.continuousAt ((e.open_target.preimage startCont).mem_nhds yU)

/-- The affine path from `a` to `b` in the unit interval. -/
def intervalSlice (a b : I) : C(I, I) where
  toFun t := ⟨(1 - (t : ℝ)) * (a : ℝ) + (t : ℝ) * (b : ℝ), by
    have ht : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.property.2
    exact ⟨add_nonneg (mul_nonneg ht a.property.1) (mul_nonneg t.property.1 b.property.1),
      calc
        _ ≤ (1 - (t : ℝ)) * 1 + (t : ℝ) * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left a.property.2 ht)
            (mul_le_mul_of_nonneg_left b.property.2 t.property.1)
        _ = 1 := by ring⟩⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    fun_prop

@[simp] theorem intervalSlice_zero (a b : I) : intervalSlice a b 0 = a := by
  apply Subtype.ext
  simp [intervalSlice]

@[simp] theorem intervalSlice_one (a b : I) : intervalSlice a b 1 = b := by
  apply Subtype.ext
  simp [intervalSlice]

/-- Restrict a path to the interval from `a` to `b` using a linear parameter. -/
def pathSlice {X : Type*} [TopologicalSpace X] (f : C(I, X)) (a b : I) : C(I, X) :=
  f.comp (intervalSlice a b)

private theorem mem_pathSlice_ranges {X : Type*} [TopologicalSpace X]
    (f : C(I, X)) (c t : I) (c₀ : 0 < (c : ℝ)) (c₁ : (c : ℝ) < 1) :
    f t ∈ range (pathSlice f 0 c) ∪ range (pathSlice f c 1) := by
  by_cases le : (t : ℝ) ≤ (c : ℝ)
  · let s : I := ⟨(t : ℝ) / (c : ℝ),
      ⟨div_nonneg t.property.1 c₀.le, (div_le_one₀ c₀).mpr le⟩⟩
    have eq : intervalSlice 0 c s = t := by
      apply Subtype.ext
      change (1 - (s : ℝ)) * 0 + (s : ℝ) * (c : ℝ) = (t : ℝ)
      rw [mul_zero, zero_add]
      exact div_mul_cancel₀ _ c₀.ne'
    exact Or.inl ⟨s, congrArg f eq⟩
  · have pos : 0 < 1 - (c : ℝ) := sub_pos.mpr c₁
    let s : I := ⟨((t : ℝ) - (c : ℝ)) / (1 - (c : ℝ)), ⟨
      div_nonneg (sub_nonneg.mpr (le_of_not_ge le)) pos.le,
      (div_le_one₀ pos).mpr (sub_le_sub_right t.property.2 _)⟩⟩
    have eq : intervalSlice c 1 s = t := by
      apply Subtype.ext
      change (1 - (s : ℝ)) * (c : ℝ) + (s : ℝ) * 1 = (t : ℝ)
      have mulEq : (s : ℝ) * (1 - (c : ℝ)) = (t : ℝ) - (c : ℝ) :=
        div_mul_cancel₀ _ pos.ne'
      linarith
    exact Or.inr ⟨s, congrArg f eq⟩

private theorem angleChange_pathSlice {p : ℝ} [Fact (0 < p)]
    (γ : C(I, AddCircle p)) (a b : I) :
    angleChange (pathSlice γ a b) = angleLift γ b - angleLift γ a := by
  rw [angleChange_eq_sub_of_lift _ ((angleLift γ).comp (intervalSlice a b))
    (fun t ↦ angleLift_coe γ (intervalSlice a b t))]
  simp

/-- Splitting a path into a local crossing and its remainder adds their
angle changes without an extra choice of branch. -/
theorem angleChange_split {p : ℝ} [Fact (0 < p)] (γ : C(I, AddCircle p)) (a : I) :
    angleChange γ = angleChange (pathSlice γ 0 a) + angleChange (pathSlice γ a 1) := by
  rw [angleChange_pathSlice, angleChange_pathSlice]
  unfold angleChange
  abel

theorem angleChange_mem_zmultiples {p : ℝ} [Fact (0 < p)]
    (γ : C(I, AddCircle p)) (closed : γ 0 = γ 1) :
    angleChange γ ∈ AddSubgroup.zmultiples p := by
  apply AddSubgroup.mem_zmultiples_iff.mpr
  apply (AddCircle.coe_eq_zero_iff p).mp
  simp only [angleChange, AddCircle.coe_sub, angleLift_coe, closed, sub_self]

/-- Homotopy of closed paths preserves their angle increase, even if
the common endpoint moves during the homotopy. -/
theorem angleChange_eq_of_closed_homotopy {p : ℝ} [Fact (0 < p)]
    {γ₀ γ₁ : C(I, AddCircle p)} (H : γ₀.Homotopy γ₁)
    (closed : ∀ s, H (s, 0) = H (s, 1)) :
    angleChange γ₀ = angleChange γ₁ := by
  let cov := addCircle_coe_covering p
  let basePath : C(I, AddCircle p) :=
    ⟨fun s ↦ H (s, 0), H.continuous.comp (continuous_id.prodMk continuous_const)⟩
  let F : C(I × I, AddCircle p) := ⟨fun t ↦ H (t.2, t.1), H.continuous.comp continuous_swap⟩
  let L := cov.liftHomotopy F (angleLift basePath) (fun s ↦ (angleLift_coe basePath s).symm)
  have liftEq (t s : I) : (L (t, s) : AddCircle p) = H (s, t) :=
    congr_fun (cov.liftHomotopy_lifts F (angleLift basePath) _) (t, s)
  let Δ (s : I) : AddSubgroup.zmultiples p :=
    ⟨L (1, s) - L (0, s), AddSubgroup.mem_zmultiples_iff.mpr
      ((AddCircle.coe_eq_zero_iff p).mp (by rw [AddCircle.coe_sub, liftEq, liftEq, closed, sub_self]))⟩
  have cont : Continuous Δ :=
    ((L.continuous.comp (continuous_const.prodMk continuous_id)).sub
      (L.continuous.comp (continuous_const.prodMk continuous_id))).subtype_mk _
  have compare := congrArg Subtype.val
    (PreconnectedSpace.constant inferInstance cont (x := 0) (y := 1))
  let l₀ : C(I, ℝ) := ⟨fun t ↦ L (t, 0), L.continuous.comp (continuous_id.prodMk continuous_const)⟩
  let l₁ : C(I, ℝ) := ⟨fun t ↦ L (t, 1), L.continuous.comp (continuous_id.prodMk continuous_const)⟩
  rw [angleChange_eq_sub_of_lift γ₀ l₀ (fun t ↦ (liftEq t 0).trans (H.apply_zero t)),
    angleChange_eq_sub_of_lift γ₁ l₁ (fun t ↦ (liftEq t 1).trans (H.apply_one t))]
  exact compare

/-- A positive traversal of one period in the source circle. -/
noncomputable def circleTraversal (period : ℝ) : C(I, AddCircle period) :=
  ⟨fun t ↦ ((period * (t : ℝ) : ℝ) : AddCircle period),
    (AddCircle.continuous_mk' period).comp (continuous_const.mul continuous_subtype_val)⟩

theorem circleTraversal_closed (period : ℝ) :
    circleTraversal period 0 = circleTraversal period 1 := by
  change ((period * (0 : ℝ) : ℝ) : AddCircle period) = (↑(period * 1) : AddCircle period)
  simp only [mul_one, mul_zero]
  exact (AddCircle.coe_zero (p := period)).trans (AddCircle.coe_period period).symm

/-- The net angle increase of a circle map over one positive traversal. -/
noncomputable def loopAngleChange {T p : ℝ} [Fact (0 < p)] (f : C(AddCircle T, AddCircle p)) : ℝ :=
  angleChange (f.comp (circleTraversal T))

theorem loopAngleChange_eq_of_homotopic {T p : ℝ} [Fact (0 < p)]
    {f g : C(AddCircle T, AddCircle p)} (h : f.Homotopic g) :
    loopAngleChange f = loopAngleChange g := by
  obtain ⟨H⟩ := h
  let F : (f.comp (circleTraversal T)).Homotopy (g.comp (circleTraversal T)) :=
    { toFun := fun st ↦ H (st.1, circleTraversal T st.2)
      continuous_toFun := H.continuous.comp
        (continuous_fst.prodMk ((circleTraversal T).continuous.comp continuous_snd))
      map_zero_left := fun t ↦ H.apply_zero (circleTraversal T t)
      map_one_left := fun t ↦ H.apply_one (circleTraversal T t) }
  apply angleChange_eq_of_closed_homotopy F
  intro s
  change H (s, circleTraversal T 0) = H (s, circleTraversal T 1)
  rw [circleTraversal_closed]

theorem loopAngleChange_mem_zmultiples {T p : ℝ} [Fact (0 < p)]
    (f : C(AddCircle T, AddCircle p)) : loopAngleChange f ∈ AddSubgroup.zmultiples p :=
  angleChange_mem_zmultiples _ (congrArg f (circleTraversal_closed T))

/-- The change of viewing direction from `b` to `a`. A continuous real lift
of this difference detects whether a closed obstacle separates the points. -/
noncomputable def directionDifference (a b z : ℂ) : Real.Angle :=
  (Complex.arg (z - a) : Real.Angle) - (Complex.arg (z - b) : Real.Angle)

private theorem no_global_angle_of_circle {a : ℂ} {r : ℝ} (hr : 0 < r)
    (φ : C(ℂ, Real.Angle))
    (onCircle : ∀ z ∈ Metric.sphere a r, φ z = (Complex.arg (z - a) : Real.Angle)) :
    False := by
  let T := 2 * Real.pi
  letI : Fact (0 < T) := ⟨by dsimp [T]; positivity⟩
  let e := AddCircle.homeomorphCircle'
  let place (t : Real.Angle) : ℂ := a + (r : ℂ) * (e t : ℂ)
  have he : Continuous (fun t : Real.Angle ↦ (e t : ℂ)) :=
    continuous_subtype_val.comp e.continuous
  have on (t : Real.Angle) : φ (place t) = t := by
    rw [onCircle (place t) ?_]
    · change (Complex.arg (a + (r : ℂ) * (e t : ℂ) - a) : Real.Angle) = t
      rw [add_sub_cancel_left, Complex.arg_real_mul _ hr]
      exact Real.Angle.arg_toCircle t
    · rw [Metric.mem_sphere, dist_eq_norm]
      change ‖a + (r : ℂ) * (e t : ℂ) - a‖ = r
      rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr, Circle.norm_coe, mul_one]
  let idCircle : C(AddCircle T, AddCircle T) := ⟨id, continuous_id⟩
  let constant : C(AddCircle T, AddCircle T) := ⟨fun _ ↦ φ a, continuous_const⟩
  have h : idCircle.Homotopic constant := by
    let H (st : I × AddCircle T) :=
      φ (a + ((r * (1 - st.1.val) : ℝ) : ℂ) * (e st.2 : ℂ))
    have hc : Continuous H := by
      unfold H
      apply φ.continuous.comp
      exact continuous_const.add
        ((Complex.continuous_ofReal.comp (continuous_const.mul
          (continuous_const.sub (continuous_subtype_val.comp continuous_fst)))).mul
          (he.comp continuous_snd))
    refine ⟨⟨⟨H, hc⟩, fun t ↦ ?_, fun t ↦ ?_⟩⟩
    · simpa [H, idCircle, place] using on t
    · simp [H, constant]
  have val : loopAngleChange idCircle = T := by
    let lift : C(I, ℝ) := ⟨fun t ↦ T * t.val, continuous_const.mul continuous_subtype_val⟩
    rw [loopAngleChange, angleChange_eq_sub_of_lift _ lift (fun _ ↦ rfl)]
    simp [lift]
  have constVal : loopAngleChange constant = 0 := by
    let s := AddCircle.equivIco T 0 (φ a)
    let lift : C(I, ℝ) := ⟨fun _ ↦ s.val, continuous_const⟩
    have lifts (t : I) : (lift t : AddCircle T) = (constant.comp (circleTraversal T)) t :=
      (AddCircle.equivIco T 0).symm_apply_apply (φ a)
    rw [loopAngleChange, angleChange_eq_sub_of_lift _ lift lifts]
    exact sub_self _
  exact (Fact.out : 0 < T).ne' (val.symm.trans ((loopAngleChange_eq_of_homotopic h).trans constVal))

/-- Borsuk's direction-lift criterion, in the bounded-component case. This
uses the angular lift rather than a complex logarithm of the Borsuk map.
The piecewise extension argument follows Tau Ceti's `PlaneSeparation.Basic`. -/
theorem mem_component_of_direction_lift {K : Set ℂ} (closed : IsClosed K) {a b : ℂ}
    (ha : a ∉ K) (hb : b ∉ K)
    (bounded : Bornology.IsBounded (connectedComponentIn Kᶜ a))
    (lift : ℂ → ℝ) (cont : ContinuousOn lift K)
    (eq : ∀ z ∈ K, (lift z : Real.Angle) = directionDifference a b z) :
    b ∈ connectedComponentIn Kᶜ a := by
  classical
  by_contra separated
  let V := connectedComponentIn Kᶜ a
  have openV : IsOpen V := closed.isOpen_compl.connectedComponentIn
  have aV : a ∈ V := mem_connectedComponentIn ha
  have fr : frontier V ⊆ K := by
    intro z hz
    by_contra outside
    let S := connectedComponentIn Kᶜ z
    have openS : IsOpen S := closed.isOpen_compl.connectedComponentIn
    obtain ⟨y, hyS, hyV⟩ := mem_closure_iff.mp (frontier_subset_closure hz) S openS
      (mem_connectedComponentIn outside)
    have same : V = S := (connectedComponentIn_eq hyV).trans (connectedComponentIn_eq hyS).symm
    exact hz.2 (openV.interior_eq.symm ▸ (same.symm ▸ mem_connectedComponentIn outside))
  have bOff : b ∉ closure V := by
    rw [closure_eq_self_union_frontier]
    exact fun hz ↦ hz.elim separated (fun hf ↦ hb (fr hf))
  obtain ⟨L, hL⟩ := ContinuousMap.exists_extension' closed.isClosedEmbedding_subtypeVal
    (⟨fun z : K ↦ lift z.val, continuousOn_iff_continuous_restrict.mp cont⟩ : C(K, ℝ))
  have agrees (z : ℂ) (hz : z ∈ K) : L z = lift z :=
    congrFun hL (⟨z, hz⟩ : K)
  let F (z : ℂ) : Real.Angle := (L z : Real.Angle) + (Complex.arg (z - b) : Real.Angle)
  let G (z : ℂ) : Real.Angle := (Complex.arg (z - a) : Real.Angle)
  have continuousArg {S : Set ℂ} {w : ℂ} (off : w ∉ S) :
      ContinuousOn (fun z : ℂ ↦ (Complex.arg (z - w) : Real.Angle)) S := by
    intro z hz
    have nz : z - w ≠ 0 := sub_ne_zero.mpr (fun e ↦ off (e ▸ hz))
    exact ((Complex.continuousAt_arg_coe_angle nz).comp (f := fun z : ℂ ↦ z - w)
      (continuous_id.sub continuous_const).continuousAt).continuousWithinAt
  have agree (z : ℂ) (hz : z ∈ frontier (closure V)) : F z = G z := by
    have hk := fr (frontier_closure_subset hz)
    simp [F, G, agrees z hk, eq z hk, directionDifference]
  have aOff : a ∉ closure (closure V)ᶜ := by
    rw [closure_compl, notMem_compl_iff]
    exact interior_maximal subset_closure openV aV
  let φ : C(ℂ, Real.Angle) := ⟨(closure V).piecewise F G,
    continuous_piecewise agree
      (((AddCircle.continuous_mk' (2 * Real.pi)).comp L.continuous).continuousOn.add
        (continuousArg (by simpa only [closure_closure] using bOff)))
      (continuousArg aOff)⟩
  obtain ⟨R, hR, cover⟩ := bounded.closure.subset_ball_lt 0 a
  apply no_global_angle_of_circle hR φ
  intro z hz
  change (closure V).piecewise F G z = G z
  exact piecewise_eq_of_notMem _ _ _ (fun hmem =>
    (Metric.mem_ball.mp (cover hmem)).ne (Metric.mem_sphere.mp hz))

/-- Moving the viewpoint inside one open complementary component gives a
real lift of the difference of its endpoint directions on the obstacle. -/
theorem exists_direction_lift_of_mem_component {K : Set ℂ} (closed : IsClosed K) {a b : ℂ}
    (same : b ∈ connectedComponentIn Kᶜ a) :
    ∃ lift : ℂ → ℝ, ContinuousOn lift K ∧
      ∀ z ∈ K, (lift z : Real.Angle) = directionDifference a b z := by
  classical
  let V := connectedComponentIn Kᶜ a
  have ha : a ∉ K := connectedComponentIn_nonempty_iff.mp ⟨b, same⟩
  have openV : IsOpen V := closed.isOpen_compl.connectedComponentIn
  obtain ⟨p, hp⟩ := (openV.isConnected_iff_isPathConnected.mp
    (isConnected_connectedComponentIn_iff.mpr ha)).joinedIn b same a (mem_connectedComponentIn ha)
  have avoid (t : I) (z : K) : z.val - p t ≠ 0 :=
    sub_ne_zero.mpr fun eq ↦ connectedComponentIn_subset _ _ (hp t) (eq ▸ z.property)
  have bOff (z : K) : z.val - b ≠ 0 := by
    simpa only [Path.source] using avoid 0 z
  let H : C(I × K, Real.Angle) :=
    ⟨fun tz ↦ directionDifference (p tz.1) b tz.2.val, by
      apply Continuous.sub
      · apply continuous_iff_continuousAt.mpr
        intro tz
        exact (Complex.continuousAt_arg_coe_angle (avoid tz.1 tz.2)).comp
          (f := fun u : I × K ↦ u.2.val - p u.1)
          ((continuous_subtype_val.comp continuous_snd).sub
            (p.continuous.comp continuous_fst)).continuousAt
      · apply continuous_iff_continuousAt.mpr
        intro tz
        exact (Complex.continuousAt_arg_coe_angle (bOff tz.2)).comp
          (f := fun u : I × K ↦ u.2.val - b)
          ((continuous_subtype_val.comp continuous_snd).sub continuous_const).continuousAt⟩
  let base : C(K, ℝ) := ⟨fun _ ↦ 0, continuous_const⟩
  have atZero (z : K) : H (0, z) = (base z : Real.Angle) := by simp [H, base, directionDifference]
  letI : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let cov := addCircle_coe_covering (2 * Real.pi)
  let L := cov.liftHomotopy H base atZero
  let lift (z : ℂ) := if hz : z ∈ K then L (1, ⟨z, hz⟩) else 0
  have on (z : K) : lift z.val = L (1, z) := by simp [lift, z.property]
  refine ⟨lift, continuousOn_iff_continuous_restrict.mpr ?_, fun z hz ↦ ?_⟩
  · exact (L.continuous.comp (continuous_const.prodMk continuous_id)).congr
      (fun z ↦ (on z).symm)
  · rw [on ⟨z, hz⟩]
    have key := congr_fun (cov.liftHomotopy_lifts H base atZero) (1, ⟨z, hz⟩)
    change (L (1, ⟨z, hz⟩) : Real.Angle) = directionDifference (p 1) b z at key
    rwa [p.target] at key

/-- Janiszewski's gluing step for a bounded component of the combined obstacle. -/
theorem mem_component_of_nonseparating_union {S K : Set ℂ} (closedS : IsClosed S)
    (closedK : IsClosed K) (overlap : IsPreconnected (S ∩ K)) {a b : ℂ}
    (sameS : b ∈ connectedComponentIn Sᶜ a) (sameK : b ∈ connectedComponentIn Kᶜ a)
    (bounded : Bornology.IsBounded (connectedComponentIn (S ∪ K)ᶜ a)) :
    b ∈ connectedComponentIn (S ∪ K)ᶜ a := by
  classical
  obtain ⟨f, fc, fe⟩ := exists_direction_lift_of_mem_component closedS sameS
  obtain ⟨g, gc, ge⟩ := exists_direction_lift_of_mem_component closedK sameK
  let p := 2 * Real.pi
  letI : Fact (0 < p) := ⟨by dsimp [p]; positivity⟩
  let diff (z : (↑(S ∩ K) : Type)) : AddSubgroup.zmultiples p :=
    ⟨f z.val - g z.val, AddSubgroup.mem_zmultiples_iff.mpr
      ((AddCircle.coe_eq_zero_iff p).mp (by
        rw [AddCircle.coe_sub]
        change (f z.val : Real.Angle) - (g z.val : Real.Angle) = 0
        rw [fe _ z.property.1, ge _ z.property.2, sub_self]))⟩
  have diffCont : Continuous diff := ((fc.mono inter_subset_left).sub
    (gc.mono inter_subset_right) |>.restrict).subtype_mk _
  haveI : PreconnectedSpace (↑(S ∩ K) : Type) := isPreconnected_iff_preconnectedSpace.mp overlap
  have adjust : ∃ d : AddSubgroup.zmultiples p, ∀ z ∈ S ∩ K, f z = g z + d.val := by
    by_cases h : (S ∩ K).Nonempty
    · obtain ⟨z, hz⟩ := h
      refine ⟨diff ⟨z, hz⟩, fun w hw ↦ ?_⟩
      have e := congrArg Subtype.val
        (PreconnectedSpace.constant inferInstance diffCont (x := ⟨w, hw⟩) (y := ⟨z, hz⟩))
      change f w - g w = _ at e
      linarith
    · exact ⟨0, fun z hz ↦ (h ⟨z, hz⟩).elim⟩
  obtain ⟨d, hd⟩ := adjust
  have dZero : (d.val : AddCircle p) = 0 := (AddCircle.coe_eq_zero_iff p).mpr
    (AddSubgroup.mem_zmultiples_iff.mp d.property)
  let L := S.piecewise f (fun z ↦ g z + d.val)
  have onS : EqOn L f S := fun z hz ↦ piecewise_eq_of_mem _ _ _ hz
  have onK : EqOn L (fun z ↦ g z + d.val) K := by
    intro z hz
    by_cases h : z ∈ S
    · rw [onS h, hd z ⟨h, hz⟩]
    · exact piecewise_eq_of_notMem _ _ _ h
  have aS := connectedComponentIn_nonempty_iff.mp ⟨b, sameS⟩
  have aK := connectedComponentIn_nonempty_iff.mp ⟨b, sameK⟩
  apply mem_component_of_direction_lift (closedS.union closedK)
    (fun h ↦ h.elim aS aK)
    (fun h ↦ h.elim (connectedComponentIn_subset _ _ sameS) (connectedComponentIn_subset _ _ sameK))
    bounded L ((fc.congr onS).union_of_isClosed ((gc.add continuousOn_const).congr onK) closedS closedK)
  intro z hz
  rcases hz with hz | hz
  · rw [onS hz, fe _ hz]
  · rw [onK hz]
    change ((g z + d.val : ℝ) : AddCircle p) = _
    rw [AddCircle.coe_add, dZero, add_zero]
    exact ge _ hz

private noncomputable def horizontalDisplacement (h : ℝ) : C(I, ℂ) where
  toFun t := (2 * (t : ℝ) - 1 : ℝ) - (h : ℂ) * Complex.I
  continuous_toFun := by fun_prop

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

private theorem horizontalDisplacement_im (h : ℝ) (t : I) :
    (horizontalDisplacement h t).im = -h := by
  simp [horizontalDisplacement, Complex.mul_im, Complex.sub_im]

private theorem horizontalDisplacement_continuousArg {h : ℝ} (ne : h ≠ 0) :
    Continuous (fun t ↦ (horizontalDisplacement h t).arg) := by
  rw [continuous_iff_continuousAt]
  intro t
  have slit : horizontalDisplacement h t ∈ Complex.slitPlane := by
    right
    rw [horizontalDisplacement_im]
    exact neg_ne_zero.mpr ne
  exact (Complex.continuousAt_arg slit).comp' (horizontalDisplacement h).continuous.continuousAt

/-- The angular path of the directed segment `[-1,1]` viewed from `h i`. -/
noncomputable def horizontalDirections (h : ℝ) (ne : h ≠ 0) : C(I, Real.Angle) :=
  ⟨fun t ↦ ((horizontalDisplacement h t).arg : Real.Angle),
    (AddCircle.continuous_mk' (2 * Real.pi)).comp (horizontalDisplacement_continuousArg ne)⟩

/-- Both one-sided segment calculations have the same endpoint correction,
which is continuous through the crossing and vanishes there. -/
noncomputable def horizontalAngleCorrection (h : ℝ) : ℝ :=
  (1 - (h : ℂ) * Complex.I).arg - (1 + (h : ℂ) * Complex.I).arg

theorem horizontalAngleCorrection_continuous : Continuous horizontalAngleCorrection := by
  have slit (h : ℝ) :
      1 - (h : ℂ) * Complex.I ∈ Complex.slitPlane ∧
      1 + (h : ℂ) * Complex.I ∈ Complex.slitPlane := by
    constructor <;> left <;> simp [Complex.mul_re]
  rw [continuous_iff_continuousAt]
  intro h
  exact ((Complex.continuousAt_arg (slit h).1).comp' (f := fun u : ℝ ↦ 1 - (u : ℂ) * Complex.I)
    ((by fun_prop : Continuous (fun u : ℝ ↦ 1 - (u : ℂ) * Complex.I)).continuousAt (x := h))).sub
    ((Complex.continuousAt_arg (slit h).2).comp' (f := fun u : ℝ ↦ 1 + (u : ℂ) * Complex.I)
      ((by fun_prop : Continuous (fun u : ℝ ↦ 1 + (u : ℂ) * Complex.I)).continuousAt (x := h)))

@[simp] theorem horizontalAngleCorrection_zero : horizontalAngleCorrection 0 = 0 := by
  simp [horizontalAngleCorrection]

/-- A left-to-right segment contributes a positive half-turn in the limit
from above, and a negative half-turn in the limit from below. The formula
is exact at every off-segment point on the perpendicular bisector. -/
theorem angleChange_horizontalDirections (h : ℝ) (ne : h ≠ 0) :
    angleChange (horizontalDirections h ne) =
      horizontalAngleCorrection h + if 0 < h then Real.pi else -Real.pi := by
  rw [angleChange_eq_sub_of_lift _ ⟨_, horizontalDisplacement_continuousArg ne⟩ (fun _ ↦ rfl)]
  have end₀ : horizontalDisplacement h 0 = -(1 + (h : ℂ) * Complex.I) := by
    simp [horizontalDisplacement]; ring
  have end₁ : horizontalDisplacement h 1 = 1 - (h : ℂ) * Complex.I := by
    norm_num [horizontalDisplacement]
  change (horizontalDisplacement h 1).arg - (horizontalDisplacement h 0).arg = _
  rw [end₀, end₁]
  have im : (1 + (h : ℂ) * Complex.I).im = h := by simp [Complex.mul_im]
  unfold horizontalAngleCorrection
  rcases ne.lt_or_gt with hm | hp
  · have negative : (1 + (h : ℂ) * Complex.I).im < 0 := by rwa [im]
    rw [if_neg hm.not_gt, Complex.arg_neg_eq_arg_add_pi_of_im_neg negative]
    ring
  · have positive : 0 < (1 + (h : ℂ) * Complex.I).im := by rwa [im]
    rw [if_pos hp, Complex.arg_neg_eq_arg_sub_pi_of_im_pos positive]
    ring

/-- For a closed loop decomposed into the local left-to-right segment and a
remaining contribution continuous through the crossing, moving the viewpoint
from below to above adds exactly one positive turn. -/
theorem horizontal_crossing_jump {W remainder : ℝ → ℝ}
    {radius : ℝ} (radiusPos : 0 < radius)
    (continuousRemainder : ContinuousAt remainder 0)
    (decompose : ∀ h, |h| < radius → ∀ ne : h ≠ 0,
      W h = remainder h + angleChange (horizontalDirections h ne))
    (closed : ∀ h, |h| < radius → h ≠ 0 → W h ∈ AddSubgroup.zmultiples (2 * Real.pi)) :
    ∃ δ > 0, δ ≤ radius ∧ ∀ h, 0 < h → h < δ → W h - W (-h) = 2 * Real.pi := by
  let G := fun h ↦ remainder h + horizontalAngleCorrection h
  have cont : ContinuousAt G 0 := continuousRemainder.add horizontalAngleCorrection_continuous.continuousAt
  obtain ⟨δ, pos, near⟩ := Metric.continuousAt_iff.mp cont (Real.pi / 2) (by positivity)
  refine ⟨min δ radius, lt_min pos radiusPos, min_le_right _ _, fun h hp small ↦ ?_⟩
  have smallδ := small.trans_le (min_le_left δ radius)
  have smallR : |h| < radius := by rw [abs_of_pos hp]; exact small.trans_le (min_le_right δ radius)
  have smallR' : |-h| < radius := by rwa [abs_neg]
  have wp : W h = G h + Real.pi := by
    rw [decompose h smallR hp.ne', angleChange_horizontalDirections, if_pos hp]
    dsimp [G]
    ring
  have wm : W (-h) = G (-h) - Real.pi := by
    have neg : -h < 0 := neg_lt_zero.mpr hp
    rw [decompose (-h) smallR' neg.ne, angleChange_horizontalDirections, if_neg neg.not_gt]
    dsimp [G]
    ring
  have d₁ := near (x := h) (by simpa [Real.dist_eq, abs_of_pos hp] using smallδ)
  have d₂ := near (x := -h) (by simpa [Real.dist_eq, abs_of_pos hp] using smallδ)
  rw [Real.dist_eq, abs_lt] at d₁ d₂
  obtain ⟨n, turn⟩ := AddSubgroup.mem_zmultiples_iff.mp
    ((AddSubgroup.zmultiples (2 * Real.pi)).sub_mem (closed h smallR hp.ne')
      (closed (-h) smallR' (neg_ne_zero.mpr hp.ne')))
  rw [zsmul_eq_mul] at turn
  have nPositive : 0 < n := by
    by_contra! bad
    have nonpositive : (n : ℝ) * (2 * Real.pi) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast bad) (by positivity)
    linarith [d₁.1, d₂.2, Real.pi_pos]
  have nLess : n < 2 := by
    by_contra! bad
    have lower : (2 : ℝ) * (2 * Real.pi) ≤ (n : ℝ) * (2 * Real.pi) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast bad) (by positivity)
    linarith [d₁.2, d₂.1, Real.pi_pos]
  have one : n = 1 := by omega
  simpa [one] using turn.symm

/-- Circle-valued argument of a continuous map whose values avoid zero. -/
noncomputable def directionPath {X : Type*} [TopologicalSpace X]
    (f : C(X, ℂ)) (avoid : ∀ t, f t ≠ 0) : C(X, Real.Angle) where
  toFun t := ((f t).arg : Real.Angle)
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    exact fun t ↦ (Complex.continuousAt_arg_coe_angle (avoid t)).comp' f.continuous.continuousAt

/-- Complex multiplication by a fixed nonzero number changes the initial
angle but preserves the net angular increase. -/
theorem angleChange_direction_mul (f : C(I, ℂ)) (avoid : ∀ t, f t ≠ 0)
    (k : ℂ) (hk : k ≠ 0) :
    angleChange (directionPath
      ⟨fun t ↦ k * f t, continuous_const.mul f.continuous⟩
      (fun t ↦ mul_ne_zero hk (avoid t))) = angleChange (directionPath f avoid) := by
  let a := angleLift (directionPath f avoid)
  let l : C(I, ℝ) := ⟨fun t ↦ k.arg + a t, continuous_const.add a.continuous⟩
  rw [angleChange_eq_sub_of_lift _ l]
  · change k.arg + a 1 - (k.arg + a 0) = a 1 - a 0
    ring
  · intro t
    change ((k.arg + a t : ℝ) : Real.Angle) = ((k * f t).arg : Real.Angle)
    rw [Real.Angle.coe_add, show (a t : Real.Angle) = ((f t).arg : Real.Angle) from
      angleLift_coe (directionPath f avoid) t, Complex.arg_mul_coe_angle hk (avoid t)]

/-- Displacement from the viewpoint `h i` to the points of a complex path. -/
noncomputable def viewedFrom (f : C(I, ℂ)) (h : ℝ) : C(I, ℂ) :=
  ⟨fun t ↦ f t - (h : ℂ) * Complex.I, f.continuous.sub continuous_const⟩

/-- A loop starting along the real axis from `-1` to `1`, with a complementary
path avoiding the origin, gains one positive turn when the reference point
crosses from below to above. The initial path need not have constant speed. -/
theorem horizontal_crossing_of_loop (γ : C(I, ℂ)) (closed : γ 0 = γ 1)
    (c : I) (c₀ : 0 < (c : ℝ)) (c₁ : (c : ℝ) < 1)
    (realSegment : ∀ t, (pathSlice γ 0 c t).im = 0)
    (start : γ 0 = -1) (finish : γ c = 1)
    (off : (0 : ℂ) ∉ range (pathSlice γ c 1)) :
    ∃ (δ : ℝ), 0 < δ ∧ ∀ (h : ℝ), 0 < h → h < δ →
      ∃ (hp : ∀ t, γ t - (h : ℂ) * Complex.I ≠ 0)
        (hm : ∀ t, γ t - ((-h : ℝ) : ℂ) * Complex.I ≠ 0),
        angleChange (directionPath (viewedFrom γ h) hp) -
          angleChange (directionPath (viewedFrom γ (-h)) hm) = 2 * Real.pi := by
  let tail := pathSlice γ c 1
  have offOpen : IsOpen (range tail)ᶜ := (isCompact_range tail.continuous).isClosed.isOpen_compl
  obtain ⟨r, rpos, ball⟩ := Metric.mem_nhds_iff.mp (offOpen.mem_nhds (show (0 : ℂ) ∈
    (range tail)ᶜ from off))
  have tailOff {h : ℝ} (small : |h| < r) (t : I) : viewedFrom tail h t ≠ 0 := by
    intro eq
    have mem : (h : ℂ) * Complex.I ∈ range tail := ⟨t, sub_eq_zero.mp eq⟩
    exact ball (by simpa [Metric.mem_ball, Complex.dist_eq] using small) mem
  have wholeOff {h : ℝ} (small : |h| < r) (ne : h ≠ 0) (t : I) :
      viewedFrom γ h t ≠ 0 := by
    intro eq
    have atBase : γ t = (h : ℂ) * Complex.I := sub_eq_zero.mp eq
    rcases mem_pathSlice_ranges γ c t c₀ c₁ with ⟨s, hs⟩ | ⟨s, hs⟩
    · have coeff := congrArg Complex.im (hs.trans atBase)
      exact ne (by simpa [realSegment s, Complex.mul_im] using coeff.symm)
    · exact tailOff small s (sub_eq_zero.mpr (hs.trans atBase))
  let Y := {h : ℝ | |h| < r}
  let V : C(I × Y, ℂ) :=
    ⟨fun p ↦ viewedFrom tail p.2.val p.1, by
      change Continuous (fun p : I × Y ↦ tail p.1 - (p.2.val : ℂ) * Complex.I)
      fun_prop⟩
  let H := directionPath V (fun p ↦ tailOff p.2.property p.1)
  let R (h : ℝ) : ℝ :=
    if hs : h ∈ Y then angleChange (directionPath (viewedFrom tail h) (tailOff hs)) else 0
  have Rcont : ContinuousAt R 0 := by
    have onY : ContinuousOn R Y := by
      apply continuousOn_iff_continuous_restrict.mpr
      refine (continuous_angleChange_family H).congr ?_
      intro y
      change _ = R y.val
      rw [show R y.val = angleChange (directionPath (viewedFrom tail y.val) (tailOff y.property))
        from dif_pos y.property]
      rfl
    have openY : IsOpen Y := isOpen_lt continuous_abs continuous_const
    exact onY.continuousAt (openY.mem_nhds (by simpa [Y] using rpos))
  let W (h : ℝ) : ℝ :=
    if hs : |h| < r ∧ h ≠ 0 then
      angleChange (directionPath (viewedFrom γ h) (wholeOff hs.1 hs.2)) else 0
  have Wvalue {h : ℝ} (small : |h| < r) (ne : h ≠ 0) :
      W h = angleChange (directionPath (viewedFrom γ h) (wholeOff small ne)) :=
    dif_pos ⟨small, ne⟩
  have decompose (h : ℝ) (small : |h| < r) (ne : h ≠ 0) :
      W h = R h + angleChange (horizontalDirections h ne) := by
    let γ' := directionPath (viewedFrom γ h) (wholeOff small ne)
    have first : angleChange (pathSlice γ' 0 c) = angleChange (horizontalDirections h ne) := by
      let f := viewedFrom (pathSlice γ 0 c) h
      have cont : Continuous (fun t ↦ (f t).arg) := by
        rw [continuous_iff_continuousAt]
        intro t
        have slit : f t ∈ Complex.slitPlane := by
          right
          simpa [f, viewedFrom, realSegment t, Complex.sub_im, Complex.mul_im] using
            neg_ne_zero.mpr ne
        exact (Complex.continuousAt_arg slit).comp' f.continuous.continuousAt
      rw [angleChange_eq_sub_of_lift _ ⟨_, cont⟩ (fun _ ↦ rfl),
        angleChange_eq_sub_of_lift _ ⟨_, horizontalDisplacement_continuousArg ne⟩ (fun _ ↦ rfl)]
      change (f 1).arg - (f 0).arg =
        (horizontalDisplacement h 1).arg - (horizontalDisplacement h 0).arg
      norm_num [f, viewedFrom, pathSlice, horizontalDisplacement, start, finish]
    have second : pathSlice γ' c 1 = directionPath (viewedFrom tail h) (tailOff small) := by
      ext t
      rfl
    rw [Wvalue small ne, show R h =
      angleChange (directionPath (viewedFrom tail h) (tailOff small)) from dif_pos small]
    change angleChange γ' = _
    rw [angleChange_split γ' c, first, second, add_comm]
  have integral (h : ℝ) (small : |h| < r) (ne : h ≠ 0) :
      W h ∈ AddSubgroup.zmultiples (2 * Real.pi) := by
    rw [Wvalue small ne]
    apply angleChange_mem_zmultiples
    change (((γ 0 - (h : ℂ) * Complex.I).arg : ℝ) : Real.Angle) =
      (((γ 1 - (h : ℂ) * Complex.I).arg : ℝ) : Real.Angle)
    rw [closed]
  obtain ⟨δ, δpos, bound, jump⟩ := horizontal_crossing_jump rpos Rcont decompose integral
  refine ⟨δ, δpos, fun h pos small ↦ ?_⟩
  have hr : |h| < r := by rw [abs_of_pos pos]; exact small.trans_le bound
  have hr' : |-h| < r := by rwa [abs_neg]
  refine ⟨wholeOff hr pos.ne', wholeOff hr' (neg_ne_zero.mpr pos.ne'), ?_⟩
  rw [← Wvalue hr pos.ne', ← Wvalue hr' (neg_ne_zero.mpr pos.ne')]
  exact jump h pos small

end Erdos64.PlanarSixHub
