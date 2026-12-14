import Erdos64.CurveTriangleJordan
import Erdos64.PathArc
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.TietzeExtension

namespace Erdos64.PlanarSixHub

open Set

private theorem linePoint_eq_add_smul (o y : ℝ × ℝ) (t : ℝ) :
    linePoint o y t = o + t • (y - o) := by
  ext <;> simp [linePoint] <;> ring

private theorem dist_linePoint_left (o y : ℝ × ℝ) (t : ℝ) :
    dist (linePoint o y t) o = |t| * dist y o := by
  rw [linePoint_eq_add_smul, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    ← dist_eq_norm]

private theorem linePoint_injective_right {o y : ℝ × ℝ} (hne : y ≠ o) :
    Function.Injective (linePoint o y) := by
  intro s t h
  have hs : s • (y - o) = t • (y - o) := by
    simpa only [linePoint_eq_add_smul, add_right_inj] using h
  have hz : (s - t) • (y - o) = 0 := by rw [sub_smul, hs, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hne))

variable {V : Type*} {G : SimpleGraph V} {E : CurveEmbedding G}

/-- Consecutive paths in shrinking neighborhoods can be joined into one
continuous path starting at their limit. All positive times stay in `F`. -/
theorem exists_path_of_shrinking_joins {X : Type*} [MetricSpace X] (F : Set X) (p : X)
    (a : ℕ → X) (pieces : ∀ n, Path (a n) (a (n + 1)))
    (inside : ∀ n t, pieces n t ∈ F)
    (shrinks : ∀ n t, dist (pieces n t) p ≤ ((n : ℝ) + 1)⁻¹) :
    ∃ path : ℝ → X, ContinuousOn path (Icc 0 1) ∧ path 0 = p ∧ path '' Ioc 0 1 ⊆ F := by
  let intervals (n : ℕ) := Icc (n : ℝ) ((n : ℝ) + 1)
  let run (s : ℝ) := (pieces ⌊s⌋₊).extend (s - (⌊s⌋₊ : ℕ))
  have covers : ⋃ n, intervals n = Ici 0 := by
    ext s
    simp only [mem_iUnion, intervals, mem_Icc, mem_Ici]
    constructor
    · rintro ⟨n, low, _⟩
      exact (Nat.cast_nonneg n).trans low
    · intro hs
      exact ⟨⌊s⌋₊, Nat.floor_le hs, (Nat.lt_floor_add_one s).le⟩
  have localFinite : LocallyFinite intervals := by
    intro s
    refine ⟨Iio (s + 1), Iio_mem_nhds (lt_add_one s), ?_⟩
    refine (finite_lt_nat (⌊max 0 (s + 1)⌋₊ + 1)).subset ?_
    rintro n ⟨u, hu, near⟩
    have le : n ≤ ⌊max 0 (s + 1)⌋₊ :=
      Nat.le_floor ((hu.1.trans near.le).trans (le_max_right _ _))
    -- Allow the upper endpoint of the finite range.
    exact Nat.lt_succ_of_le le
  have eqOn (n : ℕ) : EqOn run (fun s ↦ (pieces n).extend (s - n)) (intervals n) := by
    intro s hs
    rcases lt_or_eq_of_le hs.2 with lt | eq
    · have floor : ⌊s⌋₊ = n := Nat.floor_eq_iff (by exact (Nat.cast_nonneg n).trans hs.1)
        |>.mpr ⟨hs.1, lt⟩
      change (pieces ⌊s⌋₊).extend (s - (⌊s⌋₊ : ℝ)) = _
      rw [floor]
    · have floor : ⌊s⌋₊ = n + 1 := by rw [eq, ← Nat.cast_add_one, Nat.floor_natCast]
      change (pieces ⌊s⌋₊).extend (s - (⌊s⌋₊ : ℝ)) = _
      rw [floor, eq, Nat.cast_add_one]
      have endpoint : (n : ℝ) + 1 - n = 1 := by ring
      simp [endpoint]
  have contRun : ContinuousOn run (Ici 0) := by
    rw [← covers]
    exact localFinite.continuousOn_iUnion (fun _ ↦ isClosed_Icc)
      (fun n ↦ ((pieces n).continuous_extend.comp
        (continuous_id.sub continuous_const)).continuousOn.congr (eqOn n))
  let path (t : ℝ) := if t = 0 then p else run (t⁻¹ - 1)
  have rescale {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) : 0 ≤ t⁻¹ - 1 := by
    rw [sub_nonneg]
    exact (one_le_inv₀ ht.1).mpr ht.2
  have sample {s : ℝ} (hs : 0 ≤ s) :
      run s ∈ F ∧ dist (run s) p ≤ ((⌊s⌋₊ : ℝ) + 1)⁻¹ := by
    have param : s - (⌊s⌋₊ : ℝ) ∈ Icc (0 : ℝ) 1 := by
      have low := Nat.floor_le hs
      have high := Nat.lt_floor_add_one s
      exact ⟨by linarith, by linarith⟩
    unfold run
    rw [Path.extend_extends _ param]
    exact ⟨inside _ _, shrinks _ _⟩
  refine ⟨path, ?_, by simp [path], ?_⟩
  · intro t ht
    by_cases zero : t = 0
    · subst t
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      refine ⟨min (1 / 2) (ε / 2), lt_min (by norm_num) (by positivity), ?_⟩
      intro s hs ds
      by_cases sz : s = 0
      · simp [sz, hε]
      · have pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm sz)
        have small : s < ε / 2 := by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1] at ds
          exact ds.trans_le (min_le_right _ _)
        have hs' := rescale ⟨pos, hs.2⟩
        have floor : s⁻¹ < (⌊s⁻¹ - 1⌋₊ : ℝ) + 2 := by
          linarith [Nat.lt_floor_add_one (s⁻¹ - 1)]
        have large : 1 / ε < (⌊s⁻¹ - 1⌋₊ : ℝ) + 1 := by
          have h : 2 / ε < s⁻¹ := by
            apply (lt_inv_comm₀ (by positivity) pos).2
            rwa [inv_div]
          have sf : s < 1 / 2 := by
            rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1] at ds
            exact ds.trans_le (min_le_left _ _)
          have two : 2 < s⁻¹ := (lt_inv_comm₀ (by norm_num) pos).2 (by norm_num; exact sf)
          have twice : 2 / ε = 2 * (1 / ε) := by ring
          linarith
        have bound := (sample hs').2
        have lt : ((⌊s⁻¹ - 1⌋₊ : ℝ) + 1)⁻¹ < ε :=
          (inv_lt_comm₀ (by positivity) hε).2 (by simpa only [one_div] using large)
        simpa only [path, if_neg sz, if_pos rfl] using bound.trans_lt lt
    · have pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm zero)
      have scaleCont : ContinuousWithinAt (fun s : ℝ ↦ s⁻¹ - 1) (Ioc 0 1) t :=
        ((continuousAt_inv₀ zero).sub continuousAt_const).continuousWithinAt
      have composed := ContinuousWithinAt.comp (f := fun s : ℝ ↦ s⁻¹ - 1)
        (contRun.continuousWithinAt (rescale ⟨pos, ht.2⟩)) scaleCont
        (fun _ h ↦ rescale h)
      have eq : path =ᶠ[nhdsWithin t (Icc 0 1)] fun s ↦ run (s⁻¹ - 1) := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds zero)] with s hs
        simp [path, hs]
      have same : nhdsWithin t (Ioc 0 1) = nhdsWithin t (Icc 0 1) := by
        have h : Ioi (0 : ℝ) ∩ Icc 0 1 = Ioc 0 1 := by
          ext s
          exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, h.1.le, h.2⟩⟩
        rw [← h, nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (Ioi_mem_nhds pos))]
      have c' : ContinuousWithinAt (fun s : ℝ ↦ run (s⁻¹ - 1)) (Icc 0 1) t := by
        simpa only [ContinuousWithinAt, same, Function.comp_apply] using composed
      exact c'.congr_of_eventuallyEq eq (if_neg zero)
  · rintro _ ⟨t, ht, rfl⟩
    simpa only [path, if_neg ht.1.ne'] using (sample (rescale ht)).1

/-- A nested sequence of nonempty components of a face cut by shrinking balls
gives a continuous approach to the center from within that face. -/
theorem exists_path_of_nested_face_components {F : Set (ℝ × ℝ)} (openF : IsOpen F)
    (p : ℝ × ℝ) (a : ℕ → ℝ × ℝ)
    (inside : ∀ n : ℕ, a n ∈ F ∩ Metric.ball p ((n : ℝ) + 1)⁻¹)
    (nested : ∀ n : ℕ, a (n + 1) ∈
      connectedComponentIn (F ∩ Metric.ball p ((n : ℝ) + 1)⁻¹) (a n)) :
    ∃ path : ℝ → ℝ × ℝ, ContinuousOn path (Icc 0 1) ∧ path 0 = p ∧
      path '' Ioc 0 1 ⊆ F := by
  have joins (n : ℕ) : JoinedIn (F ∩ Metric.ball p ((n : ℝ) + 1)⁻¹) (a n) (a (n + 1)) := by
    let U := F ∩ Metric.ball p ((n : ℝ) + 1)⁻¹
    have openU : IsOpen U := openF.inter Metric.isOpen_ball
    have openComponent : IsOpen (connectedComponentIn U (a n)) := openU.connectedComponentIn
    have pathConnected := openComponent.isConnected_iff_isPathConnected.mp
      (isConnected_connectedComponentIn_iff.mpr (inside n))
    exact (pathConnected.joinedIn _ (mem_connectedComponentIn (inside n)) _ (nested n)).mono
      (connectedComponentIn_subset U (a n))
  exact exists_path_of_shrinking_joins F p a (fun n ↦ (joins n).somePath)
    (fun n t ↦ ((joins n).somePath_mem t).1)
    (fun n t ↦ (Metric.mem_ball.mp ((joins n).somePath_mem t).2).le)

/-- The component condition for continuous access is also necessary: sufficiently
short positive-time initial intervals map to connected subsets of the cut face. -/
theorem face_path_iff_nested_components {F : Set (ℝ × ℝ)} (openF : IsOpen F) (p : ℝ × ℝ) :
    (∃ path : ℝ → ℝ × ℝ, ContinuousOn path (Icc 0 1) ∧ path 0 = p ∧
      path '' Ioc 0 1 ⊆ F) ↔
    ∃ a : ℕ → ℝ × ℝ, (∀ n : ℕ, a n ∈ F ∩ Metric.ball p ((n : ℝ) + 1)⁻¹) ∧
      ∀ n : ℕ, a (n + 1) ∈
        connectedComponentIn (F ∩ Metric.ball p ((n : ℝ) + 1)⁻¹) (a n) := by
  refine ⟨?_, fun ⟨a, inside, nested⟩ ↦ exists_path_of_nested_face_components openF p a inside nested⟩
  rintro ⟨path, cont, start, inFace⟩
  have small (n : ℕ) : ∃ δ > 0, ∀ t ∈ Icc (0 : ℝ) 1, t < δ →
      path t ∈ Metric.ball p ((n : ℝ) + 1)⁻¹ := by
    have radius : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
    obtain ⟨δ, hδ, near⟩ := Metric.continuousWithinAt_iff.mp
      (cont 0 ⟨le_rfl, zero_le_one⟩) _ radius
    refine ⟨δ, hδ, fun t ht hlt ↦ ?_⟩
    rw [Metric.mem_ball, ← start]
    apply near ht
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg ht.1] using hlt
  choose δ positive near using small
  let time : ℕ → ℝ := Nat.rec (min 1 (δ 0 / 2)) (fun n t ↦ min t (δ (n + 1) / 2))
  have bounds (n : ℕ) : 0 < time n ∧ time n ≤ 1 ∧ time n < δ n := by
    induction n with
    | zero =>
      exact ⟨lt_min zero_lt_one (half_pos (positive 0)), min_le_left _ _,
        (min_le_right _ _).trans_lt (by linarith [positive 0])⟩
    | succ n ih =>
      exact ⟨lt_min ih.1 (half_pos (positive (n + 1))), (min_le_left _ _).trans ih.2.1,
        (min_le_right _ _).trans_lt (by linarith [positive (n + 1)])⟩
  have cut (n : ℕ) : path '' Ioc 0 (time n) ⊆ F ∩ Metric.ball p ((n : ℝ) + 1)⁻¹ := by
    rintro _ ⟨t, ht, rfl⟩
    have le := ht.2.trans (bounds n).2.1
    exact ⟨inFace ⟨t, ⟨ht.1, le⟩, rfl⟩, near n t ⟨ht.1.le, le⟩
      (ht.2.trans_lt (bounds n).2.2)⟩
  have endpoint (n : ℕ) : path (time n) ∈ path '' Ioc 0 (time n) :=
    ⟨time n, ⟨(bounds n).1, le_rfl⟩, rfl⟩
  refine ⟨path ∘ time, fun n ↦ cut n (endpoint n), fun n ↦ ?_⟩
  have conn := isPreconnected_Ioc.image path
    (cont.mono fun _ ht ↦ ⟨ht.1.le, ht.2.trans (bounds n).2.1⟩)
  exact (conn.subset_connectedComponentIn (endpoint n) (cut n))
    ⟨time (n + 1), ⟨(bounds (n + 1)).1, min_le_left _ _⟩, rfl⟩

/-- For each cut of the open face, it suffices that a smaller ball meets only
finitely many of its components. Components accumulating at the center can then
be selected compatibly, even if the entire cut has infinitely many components. -/
theorem exists_face_path_of_finite_near_components {F : Set (ℝ × ℝ)} (openF : IsOpen F)
    {p : ℝ × ℝ} (front : p ∈ closure F)
    (finiteNear : ∀ n : ℕ, ∃ δ > 0,
      ({C | ∃ y ∈ F ∩ Metric.ball p δ,
        C = connectedComponentIn (F ∩ Metric.ball p ((n : ℝ) + 1)⁻¹) y} :
        Set (Set (ℝ × ℝ))).Finite) :
    ∃ path : ℝ → ℝ × ℝ, ContinuousOn path (Icc 0 1) ∧ path 0 = p ∧
      path '' Ioc 0 1 ⊆ F := by
  classical
  let U (n : ℕ) := F ∩ Metric.ball p ((n : ℝ) + 1)⁻¹
  have radius (n : ℕ) : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
  have component (n : ℕ) {S : Set (ℝ × ℝ)} (sub : S ⊆ F) (close : p ∈ closure S) :
      ∃ y ∈ S ∩ U n, p ∈ closure (connectedComponentIn (U n) y) := by
    obtain ⟨δ, hδ, finite⟩ := finiteNear n
    let A := {C | ∃ y ∈ S ∩ Metric.ball p (min δ ((n : ℝ) + 1)⁻¹),
      C = connectedComponentIn (U n) y}
    have finiteA : A.Finite := finite.subset fun _ ⟨y, hy, eq⟩ ↦
      ⟨y, ⟨sub hy.1, Metric.mem_ball.mpr
        ((Metric.mem_ball.mp hy.2).trans_le (min_le_left _ _))⟩, eq⟩
    have unionClose : p ∈ closure (⋃₀ A) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      have pos : 0 < min δ ((n : ℝ) + 1)⁻¹ := lt_min hδ (radius n)
      obtain ⟨y, hy, near⟩ := Metric.mem_closure_iff.mp close _ (lt_min hε pos)
      have dy := dist_comm p y ▸ near
      have yU : y ∈ U n := ⟨sub hy, Metric.mem_ball.mpr
        ((dy.trans_le (min_le_right _ _)).trans_le (min_le_right _ _))⟩
      refine ⟨y, mem_sUnion_of_mem (mem_connectedComponentIn yU) ?_,
        near.trans_le (min_le_left _ _)⟩
      exact ⟨y, ⟨hy, Metric.mem_ball.mpr (dy.trans_le (min_le_right _ _))⟩, rfl⟩
    rw [finiteA.closure_sUnion] at unionClose
    obtain ⟨C, hC, limit⟩ := mem_iUnion₂.mp unionClose
    obtain ⟨y, hy, rfl⟩ := hC
    exact ⟨y, ⟨hy.1, sub hy.1, Metric.mem_ball.mpr
      ((Metric.mem_ball.mp hy.2).trans_le (min_le_right _ _))⟩, limit⟩
  let Good (n : ℕ) := {y : ℝ × ℝ // y ∈ U n ∧
    p ∈ closure (connectedComponentIn (U n) y)}
  obtain ⟨y, hy, close⟩ := component 0 Subset.rfl front
  have step (n : ℕ) (y : Good n) :
      ∃ w : Good (n + 1), w.val ∈ connectedComponentIn (U n) y.val := by
    obtain ⟨w, hw, close⟩ := component (n + 1)
      ((connectedComponentIn_subset (U n) y.val).trans inter_subset_left) y.property.2
    exact ⟨⟨w, hw.2, close⟩, hw.1⟩
  let chain : ∀ n : ℕ, Good n :=
    Nat.rec (⟨y, hy.2, close⟩ : Good 0) (fun n y ↦ (step n y).choose)
  apply (face_path_iff_nested_components openF p).2
  exact ⟨fun n ↦ (chain n).val, fun n ↦ (chain n).property.1,
    fun n ↦ (step n (chain n)).choose_spec⟩

/-- The segment from a nearest point of a closed obstacle to a point of its
complement lies in the same complementary component, except at its start. -/
theorem nearest_point_face_access {K : Set (ℝ × ℝ)} {z y p : ℝ × ℝ}
    (hy : y ∈ connectedComponentIn Kᶜ z) (hp : p ∈ K)
    (nearest : ∀ q ∈ K, dist y p ≤ dist y q) :
    Function.Injective (linePoint p y) ∧
      linePoint p y '' Ioc 0 1 ⊆ connectedComponentIn Kᶜ z := by
  have ne : y ≠ p := fun eq ↦ (connectedComponentIn_subset Kᶜ z hy) (eq.symm ▸ hp)
  have avoids : linePoint p y '' Ioc 0 1 ⊆ Kᶜ := by
    rintro _ ⟨t, ht, rfl⟩ hit
    have reverse : linePoint p y t = linePoint y p (1 - t) := by
      ext <;> simp [linePoint] <;> ring
    have near := nearest _ hit
    rw [dist_comm y (linePoint p y t), reverse, dist_linePoint_left,
      abs_of_nonneg (sub_nonneg.mpr ht.2),
      dist_comm p y] at near
    exact (mul_lt_of_lt_one_left (dist_pos.mpr ne) (by linarith [ht.1])).not_ge near
  have cont : Continuous (linePoint p y) := by unfold linePoint; fun_prop
  have sub := (isPreconnected_Ioc.image _ cont.continuousOn).subset_connectedComponentIn
    (show y ∈ linePoint p y '' Ioc 0 1 from
      ⟨1, ⟨zero_lt_one, le_rfl⟩, by simp [linePoint]⟩) avoids
  exact ⟨linePoint_injective_right ne, by simpa only [connectedComponentIn_eq hy] using sub⟩

/-- Every neighborhood of a trace point on the specified face contains a trace
point that can be reached by a straight segment from that same face. Both the
point and the entire segment can be chosen in the neighborhood. -/
theorem CurveEmbedding.exists_nearby_segment_access [Finite V] (E : CurveEmbedding G)
    {p z : ℝ × ℝ} (hp : p ∈ E.trace)
    (boundary : p ∈ closure (connectedComponentIn E.traceᶜ z))
    {U : Set (ℝ × ℝ)} (openU : IsOpen U) (atPoint : p ∈ U) :
    ∃ q ∈ E.trace ∩ U, ∃ y : ℝ × ℝ,
      Function.Injective (linePoint q y) ∧ linePoint q y '' Icc 0 1 ⊆ U ∧
      linePoint q y '' Ioc 0 1 ⊆ connectedComponentIn E.traceᶜ z := by
  obtain ⟨r, hr, ball⟩ := Metric.mem_nhds_iff.mp (openU.mem_nhds atPoint)
  obtain ⟨y, hy, yp⟩ := Metric.mem_closure_iff.mp boundary (r / 2) (by positivity)
  obtain ⟨q, hq, minEq⟩ := E.trace_compact.exists_infDist_eq_dist ⟨p, hp⟩ y
  have nearest (w : ℝ × ℝ) (hw : w ∈ E.trace) : dist y q ≤ dist y w := by
    rw [← minEq]
    exact Metric.infDist_le_dist_of_mem hw
  have dy : dist y p < r / 2 := by simpa only [dist_comm] using yp
  have dq : dist q p < r :=
    (dist_triangle q y p).trans_lt (by
      rw [dist_comm q y]
      linarith [nearest p hp])
  obtain ⟨inj, face⟩ := nearest_point_face_access hy hq nearest
  refine ⟨q, ⟨hq, ball dq⟩, y, inj, ?_, face⟩
  rintro _ ⟨t, ht, rfl⟩
  apply ball
  change dist (linePoint q y t) p < r
  have dyq : dist y q < r / 2 := (nearest p hp).trans_lt dy
  -- Center the estimate at the interior point, so the small radius is used twice.
  have reverse : linePoint q y t = linePoint y q (1 - t) := by
    ext <;> simp [linePoint] <;> ring
  rw [dist_comm y q] at dyq
  have close := dist_triangle (linePoint q y t) y p
  rw [reverse, dist_linePoint_left, abs_of_nonneg (sub_nonneg.mpr ht.2)] at close
  have yt : (1 - t) * dist q y ≤ dist q y :=
    mul_le_of_le_one_left dist_nonneg (by linarith [ht.1])
  rw [reverse]
  linarith

private def edgePath (E : CurveEmbedding G) {u v : V} (e : G.Adj u v) :
    Path (E.point u) (E.point v) :=
  ⟨⟨E.arc e ∘ Subtype.val, (E.continuousOn e).restrict⟩, E.start e, E.finish e⟩

private theorem edgePath_range (E : CurveEmbedding G) {u v : V} (e : G.Adj u v) :
    range (edgePath E e) = E.arc e '' Icc 0 1 := by
  ext q
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t.val, t.property, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨⟨t, ht⟩, rfl⟩

/-- In a finite arbitrary curve drawing the trace near a two-valent vertex is
exactly one embedded arc, with the vertex at the midpoint of its parameter. -/
theorem CurveEmbedding.exists_bivalent_trace_arc [Fintype V] [DecidableRel G.Adj]
    (E : CurveEmbedding G) {x : V} (degree : G.degree x = 2) :
    ∃ (p : ℝ → ℝ × ℝ) (U : Set (ℝ × ℝ)),
      Continuous p ∧ InjOn p (Icc 0 1) ∧ p (1 / 2) = E.point x ∧
      IsOpen U ∧ E.point x ∈ U ∧ U ∩ E.trace = U ∩ (p '' Icc 0 1) := by
  classical
  have card : (G.neighborFinset x).card = 2 := degree
  obtain ⟨a, b, ab, neighbors⟩ := Finset.card_eq_two.mp card
  have neighbor (w : V) : G.Adj x w ↔ w = a ∨ w = b := by
    rw [← SimpleGraph.mem_neighborFinset, neighbors]
    simp
  have xa := (neighbor a).mpr (Or.inl rfl)
  have xb := (neighbor b).mpr (Or.inr rfl)
  let P := (edgePath E xa.symm).trans (edgePath E xb)
  let p : ℝ → ℝ × ℝ := P.extend
  have intA : E.arc xa.symm '' Icc 0 1 ∩ E.arc xb '' Icc 0 1 ⊆ {E.point x} := by
    intro y hy
    have different : DistinctEdges a x x b :=
      ⟨fun h ↦ xa.ne h.1.symm, fun h ↦ ab h.1⟩
    rcases (E.mem_closedArc xa.symm).mp hy.1 with h | h | h
    · rcases (E.mem_closedArc xb).mp hy.2 with eq | eq | interior
      · exact eq
      · exact (ab (E.injective (h.symm.trans eq))).elim
      · exact (E.avoidsVertex xb a (h ▸ interior)).elim
    · exact h
    · exact (disjoint_left.mp (E.interior_disjoint_closedArc xa.symm xb different) h hy.2).elim
  have first {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (h : t ≤ 1 / 2) :
      p t = E.arc xa.symm (2 * t) := by
    change P.extend t = _
    rw [Path.extend_trans_of_le_half _ _ h,
      Path.extend_extends _ (show 2 * t ∈ Icc (0 : ℝ) 1 from
        ⟨by linarith [ht.1], by linarith⟩)]
    rfl
  have second {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (h : 1 / 2 ≤ t) :
      p t = E.arc xb (2 * t - 1) := by
    change P.extend t = _
    rw [Path.extend_trans_of_half_le _ _ h,
      Path.extend_extends _ (show 2 * t - 1 ∈ Icc (0 : ℝ) 1 from
        ⟨by linarith, by linarith [ht.2]⟩)]
    rfl
  have mid : p (1 / 2) = E.point x := by
    rw [first (by norm_num) le_rfl, show (2 : ℝ) * (1 / 2) = 1 by norm_num, E.finish]
  have mixed {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
      (hs' : s ≤ 1 / 2) (ht' : 1 / 2 ≤ t) (eq : p s = p t) : s = t := by
    have left : 2 * s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith⟩
    have right : 2 * t - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [ht.2]⟩
    have center : p s = E.point x :=
      intA ⟨⟨2 * s, left, (first hs hs').symm⟩, ⟨2 * t - 1, right, (second ht ht').symm.trans eq.symm⟩⟩
    have l := E.injOn xa.symm left (right_mem_Icc.mpr zero_le_one)
      ((first hs hs').symm.trans (center.trans (E.finish xa.symm).symm))
    have r := E.injOn xb right (left_mem_Icc.mpr zero_le_one)
      ((second ht ht').symm.trans (eq.symm.trans (center.trans (E.start xb).symm)))
    linarith
  have inj : InjOn p (Icc 0 1) := by
    intro s hs t ht eq
    rcases le_total s (1 / 2) with hlo | hhi <;> rcases le_total t (1 / 2) with hlt | hgt
    · rw [first hs hlo, first ht hlt] at eq
      have h := E.injOn xa.symm (show 2 * s ∈ Icc (0 : ℝ) 1 from ⟨by linarith [hs.1],
        by linarith⟩) (show 2 * t ∈ Icc (0 : ℝ) 1 from ⟨by linarith [ht.1], by linarith⟩) eq
      linarith
    · exact mixed hs ht hlo hgt eq
    · exact (mixed ht hs hlt hhi eq.symm).symm
    · rw [second hs hhi, second ht hgt] at eq
      have h := E.injOn xb (show 2 * s - 1 ∈ Icc (0 : ℝ) 1 from ⟨by linarith,
        by linarith [hs.2]⟩) (show 2 * t - 1 ∈ Icc (0 : ℝ) 1 from
          ⟨by linarith, by linarith [ht.2]⟩) eq
      linarith
  have image : p '' Icc 0 1 = E.arc xa.symm '' Icc 0 1 ∪ E.arc xb '' Icc 0 1 := by
    change P.extend '' Icc 0 1 = _
    rw [Path.image_extend_of_subset _ subset_rfl, Path.trans_range, edgePath_range, edgePath_range]
  let bad := E.point '' ({x}ᶜ : Set V) ∪
    ⋃ e : {uv : V × V // G.Adj uv.1 uv.2 ∧ uv.1 ≠ x ∧ uv.2 ≠ x},
      E.arc e.property.1 '' Icc 0 1
  have closed : IsClosed bad := (((Set.toFinite _).image E.point).isCompact.union
    (isCompact_iUnion fun e ↦ isCompact_Icc.image_of_continuousOn
      (E.continuousOn e.property.1))).isClosed
  have off : E.point x ∉ bad := by
    rintro (⟨y, hy, eq⟩ | h)
    · exact hy (E.injective eq)
    · obtain ⟨e, he⟩ := mem_iUnion.mp h
      rcases (E.mem_closedArc e.property.1).mp he with eq | eq | h
      · exact e.property.2.1 (E.injective eq).symm
      · exact e.property.2.2 (E.injective eq).symm
      · exact E.avoidsVertex e.property.1 x h
  refine ⟨p, badᶜ, P.continuous_extend, inj, mid, closed.isOpen_compl, off, ?_⟩
  rw [image]
  ext y
  constructor
  · rintro ⟨hy, ⟨v, rfl⟩ | h⟩
    · have same : v = x := by
        by_contra ne
        exact hy (Or.inl ⟨v, ne, rfl⟩)
      subst v
      exact ⟨hy, Or.inr ⟨0, ⟨le_rfl, zero_le_one⟩, E.start xb⟩⟩
    · obtain ⟨⟨⟨u, v⟩, e⟩, he⟩ := mem_iUnion.mp h
      have incident {w : V} (edge : G.Adj x w) (arc : y ∈ E.arc edge '' Icc 0 1) :
          y ∈ E.arc xa.symm '' Icc 0 1 ∪ E.arc xb '' Icc 0 1 := by
        rcases (neighbor w).mp edge with rfl | rfl
        · exact Or.inl ((E.reverse_arc_image xa).symm ▸ arc)
        · exact Or.inr arc
      by_cases hu : u = x
      · subst u
        exact ⟨hy, incident e he⟩
      by_cases hv : v = x
      · subst v
        exact ⟨hy, incident e.symm ((E.reverse_arc_image e).symm ▸ he)⟩
      exact (hy (Or.inr (mem_iUnion.mpr ⟨⟨(u, v), e, hu, hv⟩, he⟩))).elim
  · rintro ⟨hy, h | h⟩
    · exact ⟨hy, Or.inr (mem_iUnion.mpr ⟨⟨(a, x), xa.symm⟩, h⟩)⟩
    · exact ⟨hy, Or.inr (mem_iUnion.mpr ⟨⟨(x, b), xb⟩, h⟩)⟩

/-- Cut an embedded interval at its last and first sphere hits around an
interior parameter. The resulting crosscut is wholly inside the ball except
at its endpoints and agrees with the original arc on a smaller neighborhood. -/
theorem exists_arc_crosscut {X : Type*} [MetricSpace X] {a : ℝ → X} (cont : Continuous a)
    (inj : InjOn a (Icc 0 1)) {m r : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1) (hr : 0 < r)
    (left : r ≤ dist (a 0) (a m)) (right : r ≤ dist (a 1) (a m)) :
    ∃ l u : ℝ, 0 ≤ l ∧ l < m ∧ m < u ∧ u ≤ 1 ∧
      a l ∈ Metric.sphere (a m) r ∧ a u ∈ Metric.sphere (a m) r ∧
      a '' Ioo l u ⊆ Metric.ball (a m) r ∧
      ∃ W : Set X, IsOpen W ∧ a m ∈ W ∧ W ⊆ Metric.ball (a m) r ∧
        W ∩ (a '' Icc 0 1) = W ∩ (a '' Icc l u) := by
  let d : ℝ → ℝ := fun t ↦ dist (a t) (a m)
  have hd : Continuous d := cont.dist continuous_const
  have zero : d m = 0 := dist_self _
  have small : d m ≤ r := by rw [zero]; exact hr.le
  let L := Icc 0 m ∩ d ⁻¹' {r}
  let R := Icc m 1 ∩ d ⁻¹' {r}
  have closed : IsClosed (d ⁻¹' {r}) := isClosed_singleton.preimage hd
  have lHit : L.Nonempty := by
    obtain ⟨t, ht, eq⟩ := intermediate_value_Icc' hm.1.le hd.continuousOn
      (show r ∈ Icc (d m) (d 0) from ⟨small, left⟩)
    exact ⟨t, ht, eq⟩
  have rHit : R.Nonempty := by
    obtain ⟨t, ht, eq⟩ := intermediate_value_Icc hm.2.le hd.continuousOn
      (show r ∈ Icc (d m) (d 1) from ⟨small, right⟩)
    exact ⟨t, ht, eq⟩
  obtain ⟨l, hl, maxL⟩ := (isCompact_Icc.inter_right closed).exists_isGreatest lHit
  obtain ⟨u, hu, minR⟩ := (isCompact_Icc.inter_right closed).exists_isLeast rHit
  have dl : d l = r := hl.2
  have du : d u = r := hu.2
  have lm : l < m := lt_of_le_of_ne hl.1.2
    (fun eq ↦ hr.ne' (dl.symm.trans (eq.symm ▸ zero)))
  have mu : m < u := lt_of_le_of_ne hu.1.1
    (fun eq ↦ hr.ne' (du.symm.trans (eq ▸ zero)))
  have inside : a '' Ioo l u ⊆ Metric.ball (a m) r := by
    rintro _ ⟨t, ht, rfl⟩
    change d t < r
    by_contra! far
    rcases le_total t m with tm | mt
    · obtain ⟨v, hv, eq⟩ := intermediate_value_Icc' tm hd.continuousOn
        (show r ∈ Icc (d m) (d t) from ⟨small, far⟩)
      exact ht.1.not_ge (hv.1.trans (maxL ⟨⟨hl.1.1.trans (ht.1.le.trans hv.1), hv.2⟩, eq⟩))
    · obtain ⟨v, hv, eq⟩ := intermediate_value_Icc mt hd.continuousOn
        (show r ∈ Icc (d m) (d t) from ⟨small, far⟩)
      exact ht.2.not_ge ((minR ⟨⟨hv.1, hv.2.trans (ht.2.le.trans hu.1.2)⟩, eq⟩).trans hv.2)
  let tails := a '' (Icc 0 1 \ Ioo l u)
  have tailsClosed : IsClosed tails := ((isCompact_Icc.diff isOpen_Ioo).image cont).isClosed
  let W := Metric.ball (a m) r \ tails
  have mW : a m ∈ W := by
    refine ⟨Metric.mem_ball_self hr, ?_⟩
    rintro ⟨t, ht, eq⟩
    exact ht.2 (inj ht.1 ⟨hm.1.le, hm.2.le⟩ eq ▸ ⟨lm, mu⟩)
  refine ⟨l, u, hl.1.1, lm, mu, hu.1.2, dl, du, inside, W,
    Metric.isOpen_ball.sdiff tailsClosed, mW, diff_subset, ?_⟩
  apply Subset.antisymm
  · rintro y ⟨hy, t, ht, rfl⟩
    have inner : t ∈ Ioo l u := by
      by_contra outside
      exact hy.2 ⟨t, ⟨ht, outside⟩, rfl⟩
    exact ⟨hy, ⟨t, ⟨inner.1.le, inner.2.le⟩, rfl⟩⟩
  · exact inter_subset_inter_right _ (image_mono (Icc_subset_Icc hl.1.1 hu.1.2))

/-- Distinct points on a circle can be joined by an injective path in the circle. -/
private theorem exists_injective_circle_path {x y : Circle} (ne : x ≠ y) :
    ∃ p : Path x y, Function.Injective p := by
  let h := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
  let t := AddCircle.equivIco (1 : ℝ) 0 (h.symm y - h.symm x)
  have ht := (AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply (h.symm y - h.symm x)
  change (t.val : AddCircle (1 : ℝ)) = _ at ht
  have nonzero : t.val ≠ 0 := by
    intro zero
    rw [zero, AddCircle.coe_zero] at ht
    exact ne (h.symm.injective (sub_eq_zero.mp ht.symm).symm)
  let f : unitInterval → AddCircle (1 : ℝ) :=
    fun s ↦ h.symm x + ((t.val * s.val : ℝ) : AddCircle (1 : ℝ))
  have fcont : Continuous f := continuous_const.add
    ((AddCircle.continuous_mk' 1).comp (continuous_const.mul continuous_subtype_val))
  refine ⟨⟨⟨h ∘ f, h.continuous.comp fcont⟩, ?_, ?_⟩, ?_⟩
  · simp [f]
  · change h (h.symm x + ((t.val * 1 : ℝ) : AddCircle (1 : ℝ))) = y
    rw [mul_one, ht, add_sub_cancel]
    exact h.apply_symm_apply y
  · intro s u eq
    have eq' := add_left_cancel (h.injective eq)
    have bound (v : unitInterval) : t.val * v.val ∈ Ico (0 : ℝ) (0 + 1) :=
      ⟨mul_nonneg t.property.1 v.property.1,
        (mul_le_of_le_one_right t.property.1 v.property.2).trans_lt t.property.2⟩
    exact Subtype.ext (mul_left_cancel₀ nonzero
      ((AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0) (bound s) (bound u)).mp eq'))

/-- Two injective paths with opposite endpoints and disjoint interiors form an
embedded circle. -/
private theorem exists_circle_of_two_paths {X : Type*} [TopologicalSpace X] [T2Space X]
    {x y : X} (p : Path x y) (q : Path y x) (hp : Function.Injective p)
    (hq : Function.Injective q) (meet : range p ∩ range q ⊆ {x, y}) :
    ∃ f : Circle → X, Topology.IsEmbedding f ∧ range f = range p ∪ range q := by
  let w := p.trans q
  let g := w.extend
  have start : g 0 = g 1 := by simp [g, w]
  have left {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (le : t ≤ 1 / 2) :
      g t = p ⟨2 * t, ⟨by linarith [ht.1], by linarith⟩⟩ := by
    change w.extend t = _
    rw [Path.extend_extends _ ht, Path.trans_apply]
    exact dif_pos le
  have right {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (lt : 1 / 2 < t) :
      g t = q ⟨2 * t - 1, ⟨by linarith, by linarith [ht.2]⟩⟩ := by
    change w.extend t = _
    rw [Path.extend_extends _ ht, Path.trans_apply]
    exact dif_neg lt.not_ge
  have unique : InjOn g (Ico (0 : ℝ) 1) := by
    intro s hs t ht eq
    rcases le_or_gt s (1 / 2) with sl | sr <;> rcases le_or_gt t (1 / 2) with tl | tr
    · rw [left (Ico_subset_Icc_self hs) sl, left (Ico_subset_Icc_self ht) tl] at eq
      have same := congrArg Subtype.val (hp eq)
      change 2 * s = 2 * t at same
      linarith
    · rw [left (Ico_subset_Icc_self hs) sl, right (Ico_subset_Icc_self ht) tr] at eq
      have ends := meet ⟨mem_range_self _, ⟨_, eq.symm⟩⟩
      rcases ends with hx | hy
      · have same := congrArg Subtype.val (hq (eq.symm.trans (hx.trans q.target.symm)))
        change 2 * t - 1 = 1 at same
        linarith [ht.2]
      · have same := congrArg Subtype.val (hq (eq.symm.trans (hy.trans q.source.symm)))
        change 2 * t - 1 = 0 at same
        linarith
    · rw [right (Ico_subset_Icc_self hs) sr, left (Ico_subset_Icc_self ht) tl] at eq
      have ends := meet ⟨mem_range_self _, ⟨_, eq⟩⟩
      rcases ends with hx | hy
      · have same := congrArg Subtype.val (hq (eq.trans (hx.trans q.target.symm)))
        change 2 * s - 1 = 1 at same
        linarith [hs.2]
      · have same := congrArg Subtype.val (hq (eq.trans (hy.trans q.source.symm)))
        change 2 * s - 1 = 0 at same
        linarith
    · rw [right (Ico_subset_Icc_self hs) sr, right (Ico_subset_Icc_self ht) tr] at eq
      have same := congrArg Subtype.val (hq eq)
      change 2 * s - 1 = 2 * t - 1 at same
      linarith
  let c : AddCircle (1 : ℝ) → X := AddCircle.liftIco 1 0 g
  let rep := AddCircle.equivIco (1 : ℝ) 0
  have repMem (u : AddCircle (1 : ℝ)) : (rep u).val ∈ Ico (0 : ℝ) 1 := by
    simpa only [zero_add] using (rep u).property
  have eval (t : AddCircle (1 : ℝ)) : c t = g (rep t).val := rfl
  have ci : Function.Injective c := by
    intro u v eq
    exact rep.injective (Subtype.ext (unique (repMem u) (repMem v)
      ((eval u).symm.trans (eq.trans (eval v)))))
  let h := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
  have cc : Continuous c := AddCircle.liftIco_zero_continuous start w.continuous_extend.continuousOn
  refine ⟨c ∘ h.symm, ((cc.comp h.symm.continuous).isClosedEmbedding
    (ci.comp h.symm.injective)).isEmbedding, ?_⟩
  rw [h.symm.surjective.range_comp]
  have im : range c = g '' Icc 0 1 := by
    ext z
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨_, Ico_subset_Icc_self (repMem t), (eval t).symm⟩
    · rintro ⟨t, ht, rfl⟩
      rcases lt_or_eq_of_le ht.2 with lt | rfl
      · exact ⟨(t : AddCircle (1 : ℝ)), AddCircle.liftIco_zero_coe_apply ⟨ht.1, lt⟩⟩
      · exact ⟨(0 : AddCircle (1 : ℝ)),
          (AddCircle.liftIco_zero_coe_apply (by norm_num : (0 : ℝ) ∈ Ico 0 1)).trans start⟩
  rw [im, w.image_extend_of_subset Subset.rfl]
  exact p.trans_range q

private theorem local_jordan_and_finite_components {a : ℝ → ℂ} (cont : Continuous a)
    (inj : InjOn a (Icc 0 1)) {m : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1)
    {U : Set ℂ} (openU : IsOpen U) (atU : a m ∈ U) :
    ∃ (f : Circle → ℂ) (W : Set ℂ), Topology.IsEmbedding f ∧ range f ⊆ U ∧
      IsOpen W ∧ a m ∈ W ∧ W ⊆ U ∧ W ∩ (a '' Icc 0 1) = W ∩ range f ∧
        (range (connectedComponentIn (W \ (a '' Icc 0 1)))).Finite := by
  obtain ⟨ε, hε, ball⟩ := Metric.mem_nhds_iff.mp (openU.mem_nhds atU)
  have left : 0 < dist (a 0) (a m) :=
    dist_pos.mpr fun eq ↦ hm.1.ne' (inj (show (0 : ℝ) ∈ Icc 0 1 by simp)
      (show m ∈ Icc 0 1 from ⟨hm.1.le, hm.2.le⟩) eq).symm
  have right : 0 < dist (a 1) (a m) :=
    dist_pos.mpr fun eq ↦ hm.2.ne (inj (by simp) ⟨hm.1.le, hm.2.le⟩ eq).symm
  let r := min (ε / 2) (min (dist (a 0) (a m)) (dist (a 1) (a m)))
  have hr : 0 < r := lt_min (half_pos hε) (lt_min left right)
  obtain ⟨l, u, l0, lm, mu, u1, ls, us, inner, _⟩ :=
    exists_arc_crosscut cont inj hm hr ((min_le_right _ _).trans (min_le_left _ _))
      ((min_le_right _ _).trans (min_le_right _ _))
  have lu := lm.trans mu
  let param (t : ℝ) := l + (u - l) * t
  have paramCover : param '' Icc 0 1 = Icc l u := by
    ext t
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨by dsimp [param]; nlinarith [hs.1], by dsimp [param]; nlinarith [hs.2]⟩
    · intro ht
      have pos := sub_pos.mpr lu
      refine ⟨(t - l) / (u - l), ⟨div_nonneg (sub_nonneg.mpr ht.1) pos.le, ?_⟩, ?_⟩
      · rw [div_le_one pos]
        exact sub_le_sub_right ht.2 _
      · dsimp [param]
        field_simp
        ring
  let p : Path (a l) (a u) :=
    ⟨⟨fun t ↦ a (param t.val), cont.comp (by unfold param; fun_prop)⟩,
      by simp [param], by simp [param]⟩
  have pRange : range p = a '' Icc l u := by
    rw [← paramCover, image_image]
    ext z
    exact ⟨fun ⟨t, ht⟩ ↦ ⟨t.val, t.property, ht⟩,
      fun ⟨t, ht, eq⟩ ↦ ⟨⟨t, ht⟩, eq⟩⟩
  have pInj : Function.Injective p := by
    intro s t eq
    have good (v : unitInterval) : param v.val ∈ Icc (0 : ℝ) 1 :=
      Icc_subset_Icc l0 u1 (paramCover ▸ mem_image_of_mem param v.property)
    have e := inj (good s) (good t) eq
    exact Subtype.ext (mul_left_cancel₀ (sub_ne_zero.mpr lu.ne') (add_left_cancel e))
  let unit (z : Metric.sphere (a m) r) : Circle :=
    ⟨(z.val - a m) / r, by
      change (z.val - a m) / (r : ℂ) ∈ Metric.sphere 0 1
      rw [Metric.mem_sphere, dist_zero_right, norm_div, ← dist_eq_norm,
        Metric.mem_sphere.mp z.property, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hr, div_self hr.ne']⟩
  let place (z : Circle) := a m + (r : ℂ) * z.val
  have placeUnit (z : Metric.sphere (a m) r) : place (unit z) = z.val := by
    have nr : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    change a m + (r : ℂ) * ((z.val - a m) / r) = z.val
    field_simp
    ring
  have placeSphere (z : Circle) : place z ∈ Metric.sphere (a m) r := by
    rw [Metric.mem_sphere, dist_eq_norm]
    change ‖a m + (r : ℂ) * z.val - a m‖ = r
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
      z.norm_coe, mul_one]
  have ne : unit ⟨a u, us⟩ ≠ unit ⟨a l, ls⟩ := by
    intro eq
    have e := congrArg place eq
    rw [placeUnit, placeUnit] at e
    exact lu.ne (inj ⟨l0, (lu.le.trans u1)⟩ ⟨l0.trans lu.le, u1⟩ e.symm)
  obtain ⟨q₀, qInj⟩ := exists_injective_circle_path ne
  let q : Path (a u) (a l) :=
    ⟨⟨place ∘ q₀, (by unfold place; fun_prop : Continuous place).comp q₀.continuous⟩,
      by simp only [Function.comp_apply, Path.source, placeUnit],
      by simp only [Function.comp_apply, Path.target, placeUnit]⟩
  have meet : range p ∩ range q ⊆ {a l, a u} := by
    rintro z ⟨hz, ⟨s, rfl⟩⟩
    rw [pRange] at hz
    obtain ⟨t, ht, eq⟩ := hz
    rcases eq_or_lt_of_le ht.1 with e | e
    · exact Or.inl (eq.symm.trans (congrArg a e.symm))
    rcases lt_or_eq_of_le ht.2 with lt | e'
    · have h := inner ⟨t, ⟨e, lt⟩, eq⟩
      exact ((Metric.mem_ball.mp h).ne (Metric.mem_sphere.mp (placeSphere (q₀ s)))).elim
    · exact Or.inr (eq.symm.trans (congrArg a e'))
  have qi : Function.Injective q := by
    intro s t eq
    apply qInj
    apply Subtype.ext
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne') (add_left_cancel eq)
  obtain ⟨f, emb, ran⟩ := exists_circle_of_two_paths p q pInj qi meet
  have rε : r < ε := (min_le_left _ _).trans_lt (by linarith)
  have jordanSub : range f ⊆ U := by
    rw [ran, union_subset_iff, pRange]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨t, ht, rfl⟩
      apply ball
      rcases eq_or_lt_of_le ht.1 with e | e
      · rw [← e]
        exact (Metric.mem_sphere.mp ls).trans_lt rε
      rcases lt_or_eq_of_le ht.2 with lt | e'
      · exact (Metric.mem_ball.mp (inner ⟨t, ⟨e, lt⟩, rfl⟩)).trans rε
      · rw [e']
        exact (Metric.mem_sphere.mp us).trans_lt rε
    · rintro _ ⟨s, rfl⟩
      exact ball ((Metric.mem_sphere.mp (placeSphere (q₀ s))).trans_lt rε)
  let tails := a '' (Icc 0 1 \ Ioo l u)
  let shell := Metric.closedBall (a m) (r + 1) \ Metric.ball (a m) r
  -- The shell keeps the component at the port inside the disk. The tails
  -- remove all encounters with the original arc outside the chosen crosscut.
  let K := tails ∪ shell
  let N := connectedComponentIn Kᶜ (a m)
  let J := range f
  have tailsClosed : IsClosed tails := ((isCompact_Icc.diff isOpen_Ioo).image cont).isClosed
  have closedK : IsClosed K := tailsClosed.union
    (Metric.isClosed_closedBall.inter Metric.isOpen_ball.isClosed_compl)
  have centerOff : a m ∉ K := by
    rintro (⟨t, ht, e⟩ | ⟨_, off⟩)
    · exact ht.2 (inj ht.1 ⟨hm.1.le, hm.2.le⟩ e ▸ ⟨lm, mu⟩)
    · exact off (Metric.mem_ball_self hr)
  have centerN : a m ∈ N := mem_connectedComponentIn centerOff
  have openN : IsOpen N := closedK.isOpen_compl.connectedComponentIn
  have nBall : N ⊆ Metric.ball (a m) r := by
    have split : N ⊆ Metric.ball (a m) r ∪ (Metric.closedBall (a m) (r + 1))ᶜ := by
      intro z hz
      by_cases h : z ∈ Metric.ball (a m) r
      · exact Or.inl h
      · exact Or.inr fun h' ↦ connectedComponentIn_subset _ _ hz (Or.inr ⟨h', h⟩)
    have disj : Disjoint (Metric.ball (a m) r) (Metric.closedBall (a m) (r + 1))ᶜ :=
      disjoint_compl_right_iff_subset.mpr (Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (by linarith)))
    rcases isPreconnected_connectedComponentIn.subset_or_subset Metric.isOpen_ball
      Metric.isClosed_closedBall.isOpen_compl disj split with h | h
    · exact h
    · exact False.elim (h centerN (Metric.mem_closedBall_self (by linarith)))
  have eqTrace : N ∩ (a '' Icc 0 1) = N ∩ J := by
    change N ∩ (a '' Icc 0 1) = N ∩ range f
    rw [ran, pRange]
    ext z
    constructor
    · rintro ⟨hz, t, ht, rfl⟩
      have it : t ∈ Ioo l u := by
        by_contra far
        exact connectedComponentIn_subset _ _ hz (Or.inl ⟨t, ⟨ht, far⟩, rfl⟩)
      exact ⟨hz, Or.inl ⟨t, ⟨it.1.le, it.2.le⟩, rfl⟩⟩
    · rintro ⟨hz, hit | ⟨s, rfl⟩⟩
      · exact ⟨hz, image_mono (Icc_subset_Icc l0 u1) hit⟩
      · exact ((Metric.mem_ball.mp (nBall hz)).ne (Metric.mem_sphere.mp (placeSphere (q₀ s)))).elim
  refine ⟨f, N, emb, jordanSub, openN, centerN,
    nBall.trans ((Metric.ball_subset_ball rε.le).trans ball), eqTrace, ?_⟩
  have overlap : J ∩ K = range q := by
    change range f ∩ K = _
    rw [ran, pRange]
    ext z
    constructor
    · rintro ⟨⟨t, ht, rfl⟩ | h, hk⟩
      · rcases eq_or_lt_of_le ht.1 with e | e
        · exact ⟨1, q.target.trans (congrArg a e)⟩
        rcases lt_or_eq_of_le ht.2 with lt | e'
        · rcases hk with ⟨s, hs, eq⟩ | ⟨_, off⟩
          · exact (hs.2 (inj hs.1 (Icc_subset_Icc l0 u1 ht) eq ▸ ⟨e, lt⟩)).elim
          · exact (off (inner ⟨t, ⟨e, lt⟩, rfl⟩)).elim
        · exact ⟨0, q.source.trans (congrArg a e'.symm)⟩
      · exact h
    · rintro ⟨s, rfl⟩
      have sphere := Metric.mem_sphere.mp (placeSphere (q₀ s))
      exact ⟨Or.inr ⟨s, rfl⟩, Or.inr ⟨Metric.mem_closedBall.mpr
        (sphere.le.trans (le_add_of_nonneg_right zero_le_one)),
        fun hit ↦ (Metric.mem_ball.mp hit).ne sphere⟩⟩
  have closedJ : IsClosed J := (isCompact_range emb.continuous).isClosed
  let D := N \ J
  have eqD : N \ (a '' Icc 0 1) = D := by
    ext z
    constructor <;> intro hz <;> refine ⟨hz.1, fun h ↦ hz.2 ?_⟩
    · exact (show z ∈ N ∩ (a '' Icc 0 1) by rw [eqTrace]; exact ⟨hz.1, h⟩).2
    · exact (show z ∈ N ∩ J by rw [← eqTrace]; exact ⟨hz.1, h⟩).2
  have cmp {x : ℂ} (hx : x ∈ D) :
      connectedComponentIn D x = connectedComponentIn (J ∪ K)ᶜ x := by
    have sub : D ⊆ (J ∪ K)ᶜ :=
      fun _ hz h ↦ h.elim hz.2 (connectedComponentIn_subset _ _ hz.1)
    refine (connectedComponentIn_mono x sub).antisymm ?_
    have into := connectedComponentIn_mono x
      (compl_subset_compl.mpr (subset_union_right : K ⊆ J ∪ K))
    rw [← connectedComponentIn_eq hx.1] at into
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn (sub hx))
      (fun z hz ↦ ⟨into hz, fun hit ↦ connectedComponentIn_subset _ _ hz (Or.inl hit)⟩)
  let e := Complex.equivRealProdCLM.toHomeomorph
  obtain ⟨A, B, _, _, conA, conB, _, cover⟩ :=
    jordanPlaneSeparation (e ∘ f) (e.isEmbedding.comp emb)
  have sameSide {P : Set (ℝ × ℝ)} (con : IsConnected P)
      (off : P ⊆ (range (e ∘ f))ᶜ) {x y : ℂ} (hx : x ∈ D) (hy : y ∈ D)
      (xP : e x ∈ P) (yP : e y ∈ P) :
      connectedComponentIn D x = connectedComponentIn D y := by
    have sameJ : y ∈ connectedComponentIn Jᶜ x := by
      have offJ : e.symm '' P ⊆ Jᶜ := by
        rintro _ ⟨z, hz, rfl⟩ ⟨t, eq⟩
        exact off hz ⟨t, by change e (f t) = z; rw [eq, e.apply_symm_apply]⟩
      exact (con.isPreconnected.image _ e.symm.continuous.continuousOn).subset_connectedComponentIn
        ⟨e x, xP, e.symm_apply_apply x⟩ offJ ⟨e y, yP, e.symm_apply_apply y⟩
    have sameK : y ∈ connectedComponentIn Kᶜ x := connectedComponentIn_eq hx.1 ▸ hy.1
    have bounded : Bornology.IsBounded (connectedComponentIn (J ∪ K)ᶜ x) := by
      rw [← cmp hx]
      exact Metric.isBounded_ball.subset
        ((connectedComponentIn_subset D x).trans (diff_subset.trans nBall))
    have conQ : IsPreconnected (J ∩ K) := by
      rw [overlap, ← q.image_extend_of_subset Subset.rfl]
      exact isPreconnected_Icc.image _ q.continuous_extend.continuousOn
    rw [cmp hx, cmp hy]
    exact connectedComponentIn_eq
      (mem_component_of_nonseparating_union closedJ closedK conQ sameJ sameK bounded)
  let family (P : Set (ℝ × ℝ)) := connectedComponentIn D '' (D ∩ e ⁻¹' P)
  have finiteSide {P : Set (ℝ × ℝ)} (con : IsConnected P)
      (off : P ⊆ (range (e ∘ f))ᶜ) : (family P).Finite := by
    apply Set.Subsingleton.finite
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact sameSide con off hx.1 hy.1 hx.2 hy.2
  have finA := finiteSide conA (cover ▸ subset_union_left : A ⊆ _)
  have finB := finiteSide conB (cover ▸ subset_union_right : B ⊆ _)
  rw [eqD]
  refine ((finA.union finB).insert ∅).subset ?_
  rintro _ ⟨x, rfl⟩
  by_cases hx : x ∈ D
  · have ex : e x ∉ range (e ∘ f) := by
      rintro ⟨t, eq⟩
      exact hx.2 ⟨t, e.injective eq⟩
    rcases (show e x ∈ A ∪ B by rwa [cover]) with h | h
    · exact Or.inr (Or.inl ⟨x, ⟨hx, h⟩, rfl⟩)
    · exact Or.inr (Or.inr ⟨x, ⟨hx, h⟩, rfl⟩)
  · exact Or.inl (connectedComponentIn_eq_empty hx)

/-- Every interior point of an embedded plane arc has a neighborhood on which
the arc agrees with an embedded circle. The circle can be made arbitrarily small. -/
theorem exists_local_jordan_completion {a : ℝ → ℂ} (cont : Continuous a)
    (inj : InjOn a (Icc 0 1)) {m : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1)
    {U : Set ℂ} (openU : IsOpen U) (atU : a m ∈ U) :
    ∃ (f : Circle → ℂ) (W : Set ℂ), Topology.IsEmbedding f ∧ range f ⊆ U ∧
      IsOpen W ∧ a m ∈ W ∧ W ∩ (a '' Icc 0 1) = W ∩ range f := by
  obtain ⟨f, W, h, sub, op, atW, _, eq, _⟩ :=
    local_jordan_and_finite_components cont inj hm openU atU
  exact ⟨f, W, h, sub, op, atW, eq⟩

/-- An interior point of an embedded plane arc has arbitrarily small open
neighborhoods cut into finitely many components by the arc. -/
theorem exists_finite_arc_complement_neighborhood {a : ℝ → ℂ} (cont : Continuous a)
    (inj : InjOn a (Icc 0 1)) {m : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1)
    {U : Set ℂ} (openU : IsOpen U) (atU : a m ∈ U) :
    ∃ W ⊆ U, IsOpen W ∧ a m ∈ W ∧
      (range (connectedComponentIn (W \ (a '' Icc 0 1)))).Finite := by
  obtain ⟨_, W, _, _, op, atW, sub, _, h⟩ :=
    local_jordan_and_finite_components cont inj hm openU atU
  exact ⟨W, sub, op, atW, h⟩

/-- Finite component control for the complement of the incident arc transfers to
the specified face. The controlling neighborhood may depend on the scale and
need not be a ball. -/
theorem CurveEmbedding.exists_bivalent_face_path_of_arc_components
    [Fintype V] [DecidableRel G.Adj] (E : CurveEmbedding G) {x : V}
    (degree : G.degree x = 2) {z : ℝ × ℝ}
    (front : E.point x ∈ frontier (connectedComponentIn E.traceᶜ z))
    (arcFinite : ∀ a : ℝ → ℝ × ℝ, Continuous a → InjOn a (Icc 0 1) →
      ∀ W : Set (ℝ × ℝ), IsOpen W → a (1 / 2) ∈ W →
        ∃ N ⊆ W, IsOpen N ∧ a (1 / 2) ∈ N ∧
          (range (connectedComponentIn (N \ (a '' Icc 0 1)))).Finite) :
    ∃ path : ℝ → ℝ × ℝ, ContinuousOn path (Icc 0 1) ∧ path 0 = E.point x ∧
      path '' Ioc 0 1 ⊆ connectedComponentIn E.traceᶜ z := by
  obtain ⟨a, U, cont, inj, mid, openU, port, trace⟩ := E.exists_bivalent_trace_arc degree
  let F := connectedComponentIn E.traceᶜ z
  let p := E.point x
  have openF : IsOpen F := E.trace_compact.isClosed.isOpen_compl.connectedComponentIn
  apply exists_face_path_of_finite_near_components openF (frontier_subset_closure front)
  intro n
  let B := Metric.ball p ((n : ℝ) + 1)⁻¹
  have center : p ∈ B := Metric.mem_ball_self (by positivity)
  obtain ⟨N, sub, openN, atN, finite⟩ := arcFinite a cont inj (U ∩ B)
    (openU.inter Metric.isOpen_ball) (mid.symm ▸ ⟨port, center⟩)
  rw [mid] at atN
  obtain ⟨δ, hδ, near⟩ := Metric.mem_nhds_iff.mp (openN.mem_nhds atN)
  let A := N \ (a '' Icc 0 1)
  let cut := F ∩ B
  have avoids {y : ℝ × ℝ} (hy : y ∈ N) :
      y ∈ E.trace ↔ y ∈ a '' Icc 0 1 := by
    have hu := (sub hy).1
    exact ⟨fun h ↦ (show y ∈ U ∩ (a '' Icc 0 1) by rw [← trace]; exact ⟨hu, h⟩).2,
      fun h ↦ (show y ∈ U ∩ E.trace by rw [trace]; exact ⟨hu, h⟩).2⟩
  have subTrace : A ⊆ E.traceᶜ := fun y hy hit ↦ hy.2 ((avoids hy.1).mp hit)
  let enlarge (C : Set (ℝ × ℝ)) := ⋃ y ∈ C, connectedComponentIn cut y
  refine ⟨δ, hδ, (finite.image enlarge).subset ?_⟩
  rintro C ⟨y, hy, rfl⟩
  have yN := near hy.2
  have yA : y ∈ A := ⟨yN, fun h ↦ connectedComponentIn_subset E.traceᶜ z hy.1
    ((avoids yN).mpr h)⟩
  have compSub : connectedComponentIn A y ⊆ cut := by
    intro w hw
    have face := connectedComponentIn_mono y subTrace hw
    rw [← connectedComponentIn_eq hy.1] at face
    exact ⟨face, (sub (connectedComponentIn_subset A y hw).1).2⟩
  refine ⟨connectedComponentIn A y, mem_range_self y, ?_⟩
  have comp := isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn yA) compSub
  ext w
  simp only [enlarge, mem_iUnion]
  exact ⟨fun ⟨v, hv, hw⟩ ↦ (connectedComponentIn_eq (comp hv)).symm ▸ hw,
    fun hw ↦ ⟨y, mem_connectedComponentIn yA, hw⟩⟩

/-- In any finite curve drawing, a bivalent vertex on the specified face
has a continuous path into that face, with only its start on the trace. -/
theorem CurveEmbedding.exists_bivalent_face_path
    [Fintype V] [DecidableRel G.Adj] (E : CurveEmbedding G) {x : V}
    (degree : G.degree x = 2) {z : ℝ × ℝ}
    (front : E.point x ∈ frontier (connectedComponentIn E.traceᶜ z)) :
    ∃ path : ℝ → ℝ × ℝ, ContinuousOn path (Icc 0 1) ∧ path 0 = E.point x ∧
      path '' Ioc 0 1 ⊆ connectedComponentIn E.traceᶜ z := by
  apply E.exists_bivalent_face_path_of_arc_components degree front
  intro a cont inj U op atU
  let e := Complex.equivRealProdCLM.symm.toHomeomorph
  obtain ⟨W, sub, opW, atW, finite⟩ := exists_finite_arc_complement_neighborhood
    (e.continuous.comp cont) (e.injective.comp_injOn inj)
    (by norm_num : (1 / 2 : ℝ) ∈ Ioo 0 1) (e.isOpenMap _ op)
    (mem_image_of_mem _ atU)
  let Q := e ⁻¹' W \ (a '' Icc 0 1)
  refine ⟨e ⁻¹' W, fun x hx ↦ ?_, opW.preimage e.continuous, atW, ?_⟩
  · obtain ⟨y, hy, same⟩ := sub hx
    exact e.injective same ▸ hy
  have imageQ : e '' Q = W \ ((e ∘ a) '' Icc 0 1) := by
    change e '' (e ⁻¹' W \ (a '' Icc 0 1)) = _
    rw [image_diff e.injective, e.surjective.image_preimage, image_image]
    rfl
  refine (finite.image (fun C ↦ e.symm '' C)).subset ?_
  rintro _ ⟨x, rfl⟩
  refine ⟨connectedComponentIn (W \ ((e ∘ a) '' Icc 0 1)) (e x), mem_range_self _, ?_⟩
  change e.symm '' connectedComponentIn (W \ ((e ∘ a) '' Icc 0 1)) (e x) =
    connectedComponentIn Q x
  by_cases hx : x ∈ Q
  · rw [← imageQ, ← e.image_connectedComponentIn hx, image_image]
    simp only [e.symm_apply_apply, image_id']
  · have off : e x ∉ W \ ((e ∘ a) '' Icc 0 1) := by
      rw [← imageQ]
      rintro ⟨y, hy, same⟩
      exact hx (e.injective same ▸ hy)
    rw [connectedComponentIn_eq_empty off, connectedComponentIn_eq_empty hx, image_empty]

/-- A bivalent vertex on the boundary of a specified face admits a simple arc
whose only point outside that face is its start at the vertex. -/
theorem CurveEmbedding.exists_bivalent_face_access
    [Fintype V] [DecidableRel G.Adj] (E : CurveEmbedding G) {x : V}
    (degree : G.degree x = 2) {z : ℝ × ℝ}
    (front : E.point x ∈ frontier (connectedComponentIn E.traceᶜ z)) :
    ∃ arc : ℝ → ℝ × ℝ, ContinuousOn arc (Icc 0 1) ∧ InjOn arc (Icc 0 1) ∧
      arc 0 = E.point x ∧ arc '' Ioc 0 1 ⊆ connectedComponentIn E.traceᶜ z := by
  obtain ⟨path, cont, start, face⟩ := E.exists_bivalent_face_path degree front
  let p : Path (E.point x) (path 1) := Path.ofLine cont start rfl
  have endFace := face (show path 1 ∈ path '' Ioc 0 1 from ⟨1, ⟨zero_lt_one, le_rfl⟩, rfl⟩)
  have startTrace : E.point x ∈ E.trace := Or.inl (mem_range_self x)
  have ne : E.point x ≠ path 1 := fun h ↦
    connectedComponentIn_subset _ _ endFace (h ▸ startTrace)
  obtain ⟨arc, injective, sub⟩ := Erdos64.exists_injective_path_subset p ne
  refine ⟨arc.extend, arc.continuous_extend.continuousOn, ?_, arc.extend_zero, ?_⟩
  · intro s hs t ht eq
    rw [arc.extend_extends hs, arc.extend_extends ht] at eq
    exact congrArg Subtype.val (injective eq)
  · rintro _ ⟨t, ht, rfl⟩
    have ht' : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
    obtain ⟨s, eq⟩ := sub (show arc.extend t ∈ range arc from
      ⟨⟨t, ht'⟩, (arc.extend_extends ht').symm⟩)
    have sPos : 0 < s.val := by
      rcases s.property.1.eq_or_lt with zero | pos
      · have s0 : s = 0 := Subtype.ext zero.symm
        have atStart : arc ⟨t, ht'⟩ = arc 0 := by
          rw [← arc.extend_extends ht', ← eq, s0, p.source, arc.source]
        have t0 := congrArg Subtype.val (injective atStart)
        exact (ht.1.ne' t0).elim
      · exact pos
    exact face ⟨s.val, ⟨sPos, s.property.2⟩, eq⟩

/-- A continuous initial interval can be shortened to stay in any open
neighborhood of its starting point. -/
theorem exists_short_initial_interval {X : Type*} [TopologicalSpace X] {arc : ℝ → X}
    (cont : ContinuousOn arc (Icc 0 1)) {U : Set X} (openU : IsOpen U) (start : arc 0 ∈ U) :
    ∃ t ∈ Ioc (0 : ℝ) 1, MapsTo arc (Icc 0 t) U := by
  have near := (cont 0 ⟨le_rfl, zero_le_one⟩).preimage_mem_nhdsWithin (openU.mem_nhds start)
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at near
  obtain ⟨W, hood, sub⟩ := near
  obtain ⟨r, hr, ball⟩ := Metric.mem_nhds_iff.mp hood
  let t := min (r / 2) 1
  have ht : t ∈ Ioc (0 : ℝ) 1 := ⟨lt_min (half_pos hr) zero_lt_one, min_le_right _ _⟩
  refine ⟨t, ht, fun s hs ↦ sub ⟨ball (Metric.mem_ball.mpr ?_), hs.1, hs.2.trans ht.2⟩⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
  exact (hs.2.trans (min_le_left _ _)).trans_lt (by linarith)

/-- Distinct bivalent ports of an arbitrary finite curve drawing admit
pairwise disjoint simple access arcs into their common specified face. -/
theorem CurveEmbedding.exists_disjoint_bivalent_face_access
    [Fintype V] [DecidableRel G.Adj] (E : CurveEmbedding G) {ι : Type*} [Finite ι]
    (port : ι ↪ V) (degree : ∀ i, G.degree (port i) = 2) {z : ℝ × ℝ}
    (front : ∀ i, E.point (port i) ∈ frontier (connectedComponentIn E.traceᶜ z)) :
    ∃ arc : ι → ℝ → ℝ × ℝ,
      (∀ i, ContinuousOn (arc i) (Icc 0 1) ∧ InjOn (arc i) (Icc 0 1) ∧
        arc i 0 = E.point (port i) ∧ arc i '' Ioc 0 1 ⊆ connectedComponentIn E.traceᶜ z) ∧
      Pairwise (fun i j ↦ Disjoint (arc i '' Icc 0 1) (arc j '' Icc 0 1)) := by
  let c := E.point ∘ port
  obtain ⟨U, openU, disjoint⟩ := (finite_range c).t2_separation
  choose p hp using fun i ↦ E.exists_bivalent_face_access (degree i) (front i)
  have short (i : ι) : ∃ t ∈ Ioc (0 : ℝ) 1, MapsTo (p i) (Icc 0 t) (U (c i)) :=
    exists_short_initial_interval (hp i).1 (openU (c i)).2
      ((hp i).2.2.1.symm ▸ (openU (c i)).1)
  choose t ht keep using short
  let arc (i : ι) (s : ℝ) := p i (s * t i)
  have scale (i : ι) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : s * t i ∈ Icc 0 (t i) :=
    ⟨mul_nonneg hs.1 (ht i).1.le, mul_le_of_le_one_left (ht i).1.le hs.2⟩
  have unit (i : ι) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : s * t i ∈ Icc (0 : ℝ) 1 :=
    ⟨(scale i hs).1, (scale i hs).2.trans (ht i).2⟩
  refine ⟨arc, ?_, ?_⟩
  · intro i
    obtain ⟨cont, inj, start, face⟩ := hp i
    refine ⟨cont.comp (continuous_id.mul continuous_const).continuousOn (fun _ h ↦ unit i h),
      ?_, by simpa [arc] using start, ?_⟩
    · intro a ha b hb eq
      exact mul_right_cancel₀ (ht i).1.ne' (inj (unit i ha) (unit i hb) eq)
    · rintro _ ⟨s, hs, rfl⟩
      exact face ⟨s * t i, ⟨mul_pos hs.1 (ht i).1, (unit i ⟨hs.1.le, hs.2⟩).2⟩, rfl⟩
  · have inside (i : ι) : arc i '' Icc 0 1 ⊆ U (c i) := by
      rintro _ ⟨s, hs, rfl⟩
      exact keep i (scale i hs)
    intro i j ne
    have centers : c i ≠ c j := fun eq ↦ ne (port.injective (E.injective eq))
    exact (disjoint (mem_range_self i) (mem_range_self j) centers).mono (inside i) (inside j)

/-- On the actual incident arc at a bivalent port, accessible points of the
specified face occur arbitrarily close in parameter to the port. -/
theorem CurveEmbedding.exists_bivalent_arc_segment_approximants
    [Fintype V] [DecidableRel G.Adj] (E : CurveEmbedding G) {x : V}
    (degree : G.degree x = 2) {z : ℝ × ℝ}
    (front : E.point x ∈ frontier (connectedComponentIn E.traceᶜ z)) :
    ∃ p : ℝ → ℝ × ℝ, Continuous p ∧ InjOn p (Icc 0 1) ∧ p (1 / 2) = E.point x ∧
      ∀ ε > 0, ∃ t ∈ Icc (0 : ℝ) 1, |t - 1 / 2| < ε ∧ ∃ y : ℝ × ℝ,
        Function.Injective (linePoint (p t) y) ∧
        linePoint (p t) y '' Ioc 0 1 ⊆ connectedComponentIn E.traceᶜ z := by
  obtain ⟨p, U, cont, inj, mid, openU, atPort, trace⟩ := E.exists_bivalent_trace_arc degree
  refine ⟨p, cont, inj, mid, ?_⟩
  intro ε hε
  let A := Icc (0 : ℝ) 1 \ Metric.ball (1 / 2) ε
  have closed : IsClosed (p '' A) :=
    ((isCompact_Icc.diff Metric.isOpen_ball).image cont).isClosed
  have outside : E.point x ∉ p '' A := by
    rintro ⟨t, ht, eq⟩
    have same := inj ht.1 (by norm_num : (1 / 2 : ℝ) ∈ Icc 0 1) (eq.trans mid.symm)
    exact ht.2 (same ▸ Metric.mem_ball_self hε)
  obtain ⟨q, hq, y, injective, _, enters⟩ := E.exists_nearby_segment_access
    (Or.inl (mem_range_self x)) (frontier_subset_closure front)
    (openU.inter closed.isOpen_compl) ⟨atPort, outside⟩
  have htrace : q ∈ U ∩ E.trace := ⟨hq.2.1, hq.1⟩
  rw [trace] at htrace
  obtain ⟨t, ht, rfl⟩ := htrace.2
  have close : t ∈ Metric.ball (1 / 2 : ℝ) ε := by
    by_contra far
    exact hq.2.2 ⟨t, ⟨ht, far⟩, rfl⟩
  refine ⟨t, ht, ?_, y, injective, enters⟩
  simpa only [Metric.mem_ball, Real.dist_eq] using close

/-- A local straightening of the trace at a boundary point provides access to
the specified face. Only containment in the horizontal line is needed. -/
theorem CurveEmbedding.exists_face_access_of_straightening [Finite V] (E : CurveEmbedding G)
    {x : V} {z : ℝ × ℝ} (h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ))
    {U : Set (ℝ × ℝ)} (openU : IsOpen U) (atPort : E.point x ∈ U)
    (flat : ∀ p ∈ U ∩ E.trace, (h p).2 = (h (E.point x)).2)
    (front : E.point x ∈ frontier (connectedComponentIn E.traceᶜ z)) :
    ∃ arc : ℝ → ℝ × ℝ, Continuous arc ∧ Function.Injective arc ∧
      arc 0 = E.point x ∧ arc '' Icc 0 1 ⊆ U ∧
      arc '' Ioc 0 1 ⊆ connectedComponentIn E.traceᶜ z := by
  let o := h (E.point x)
  obtain ⟨r, hr, ball⟩ := Metric.mem_nhds_iff.mp
    ((openU.preimage h.symm.continuous).mem_nhds
      (show h.symm o ∈ U by simpa [o] using atPort))
  have hood : h ⁻¹' Metric.ball o r ∈ nhds (E.point x) :=
    (Metric.isOpen_ball.preimage h.continuous).mem_nhds (Metric.mem_ball_self hr)
  have openF : IsOpen (connectedComponentIn E.traceᶜ z) := by
    exact E.trace_compact.isClosed.isOpen_compl.connectedComponentIn
  obtain ⟨y₀, hy₀, hf₀⟩ := mem_closure_iff_nhds.mp (frontier_subset_closure front) _ hood
  have openBoth : IsOpen (h ⁻¹' Metric.ball o r ∩ connectedComponentIn E.traceᶜ z) :=
    (Metric.isOpen_ball.preimage h.continuous).inter openF
  have nonempty : (h '' (h ⁻¹' Metric.ball o r ∩ connectedComponentIn E.traceᶜ z)).Nonempty :=
    ⟨h y₀, ⟨y₀, ⟨hy₀, hf₀⟩, rfl⟩⟩
  have openImage := h.isOpenMap _ openBoth
  obtain ⟨b₀, hb₀⟩ := nonempty
  obtain ⟨δ, hδ, small⟩ := Metric.mem_nhds_iff.mp (openImage.mem_nhds hb₀)
  have chooseB : ∃ b ∈ h '' (h ⁻¹' Metric.ball o r ∩ connectedComponentIn E.traceᶜ z),
      b.2 ≠ o.2 := by
    by_cases eq : b₀.2 = o.2
    · refine ⟨(b₀.1, b₀.2 + δ / 2), small (Metric.mem_ball.mpr ?_), by linarith⟩
      simp only [Prod.dist_eq, dist_self, Real.dist_eq, add_sub_cancel_left, max_lt_iff]
      rw [abs_of_pos (by positivity : 0 < δ / 2)]
      exact ⟨hδ, by linarith⟩
    · exact ⟨b₀, hb₀, eq⟩
  obtain ⟨b, ⟨y, ⟨hy, hf⟩, rfl⟩, different⟩ := chooseB
  let arc := fun t : ℝ ↦ h.symm (linePoint o (h y) t)
  have cont : Continuous arc := h.symm.continuous.comp (by unfold linePoint; fun_prop)
  have kept {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : arc t ∈ U := by
    apply ball
    rw [Metric.mem_ball, dist_linePoint_left, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left dist_nonneg ht.2).trans_lt hy
  refine ⟨arc, cont, h.symm.injective.comp
    (linePoint_injective_right fun eq ↦ different (congrArg Prod.snd eq)),
    by simp [arc, linePoint, o], ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact kept ht
  · have avoids : arc '' Ioc 0 1 ⊆ E.traceᶜ := by
      rintro _ ⟨t, ht, rfl⟩ ht'
      have eq := flat _ ⟨kept ⟨ht.1.le, ht.2⟩, ht'⟩
      simp only [arc, Homeomorph.apply_symm_apply, linePoint] at eq
      exact different (by nlinarith [ht.1])
    have sub := (isPreconnected_Ioc.image _ cont.continuousOn).subset_connectedComponentIn
      (show y ∈ arc '' Ioc 0 1 from
        ⟨1, ⟨zero_lt_one, le_rfl⟩, by simp [arc, linePoint]⟩) avoids
    simpa only [connectedComponentIn_eq hf] using sub

/-- A compact piece of the plane whose horizontal projection is injective
can be straightened by a vertical shear of the whole plane. -/
theorem exists_straightening_of_injOn_fst {K : Set (ℝ × ℝ)} (compact : IsCompact K)
    (injective : InjOn Prod.fst K) :
    ∃ h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), ∀ p ∈ K, (h p).2 = 0 := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp compact
  let proj : K → ℝ := fun p ↦ p.val.1
  have embedding : Topology.IsClosedEmbedding proj :=
    (continuous_fst.comp continuous_subtype_val).isClosedEmbedding
      (fun a b eq ↦ Subtype.ext (injective a.property b.property eq))
  let height : C(K, ℝ) := ⟨fun p ↦ p.val.2, continuous_snd.comp continuous_subtype_val⟩
  obtain ⟨g, hg⟩ := height.exists_extension' embedding
  let shear : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
    { toFun := fun p ↦ (p.1, p.2 - g p.1)
      invFun := fun p ↦ (p.1, p.2 + g p.1)
      left_inv := fun _ ↦ by simp
      right_inv := fun _ ↦ by simp
      continuous_toFun := continuous_fst.prodMk
        (continuous_snd.sub (g.continuous.comp continuous_fst))
      continuous_invFun := continuous_fst.prodMk
        (continuous_snd.add (g.continuous.comp continuous_fst)) }
  refine ⟨shear, fun p hp ↦ ?_⟩
  have eq : g p.1 = p.2 := congrFun hg (⟨p, hp⟩ : K)
  change p.2 - g p.1 = 0
  rw [eq, sub_self]

/-- A boundary port can enter its specified face whenever the nearby trace
has injective horizontal projection. The trace can be curved. -/
theorem CurveEmbedding.exists_face_access_of_injOn_fst [Finite V] (E : CurveEmbedding G)
    {x : V} {z : ℝ × ℝ} {U : Set (ℝ × ℝ)} (openU : IsOpen U) (atPort : E.point x ∈ U)
    (injective : InjOn Prod.fst (U ∩ E.trace))
    (front : E.point x ∈ frontier (connectedComponentIn E.traceᶜ z)) :
    ∃ arc : ℝ → ℝ × ℝ, Continuous arc ∧ Function.Injective arc ∧
      arc 0 = E.point x ∧ arc '' Icc 0 1 ⊆ U ∧
      arc '' Ioc 0 1 ⊆ connectedComponentIn E.traceᶜ z := by
  obtain ⟨r, hr, ball⟩ := Metric.mem_nhds_iff.mp (openU.mem_nhds atPort)
  let B := Metric.closedBall (E.point x) (r / 2)
  have sub : B ⊆ U :=
    (Metric.closedBall_subset_ball (by linarith : r / 2 < r)).trans ball
  have center : E.point x ∈ E.trace := Or.inl (mem_range_self x)
  obtain ⟨h, flat⟩ := exists_straightening_of_injOn_fst
    (E.trace_compact.inter_left Metric.isClosed_closedBall)
    (injective.mono (inter_subset_inter_left _ sub))
  have pos : 0 < r / 2 := by positivity
  have bound := Metric.ball_subset_closedBall (x := E.point x) (ε := r / 2)
  have fl (p : ℝ × ℝ) (hp : p ∈ Metric.ball (E.point x) (r / 2) ∩ E.trace) :
      (h p).2 = (h (E.point x)).2 := by
    rw [flat p ⟨bound hp.1, hp.2⟩,
      flat (E.point x) ⟨bound (Metric.mem_ball_self pos), center⟩]
  obtain ⟨arc, cont, inj, start, within, enters⟩ :=
    E.exists_face_access_of_straightening h Metric.isOpen_ball (Metric.mem_ball_self pos) fl front
  exact ⟨arc, cont, inj, start, within.trans (bound.trans sub), enters⟩

/-- Reduce bivalent access in an arbitrary drawing to ambient straightening
of a single embedded interval in the plane. -/
theorem CurveEmbedding.exists_bivalent_face_access_of_arc_straightening
    [Fintype V] [DecidableRel G.Adj] (E : CurveEmbedding G) {x : V} (degree : G.degree x = 2)
    {z : ℝ × ℝ} (front : E.point x ∈ frontier (connectedComponentIn E.traceᶜ z))
    (straighten : ∀ p : ℝ → ℝ × ℝ, Continuous p → InjOn p (Icc 0 1) →
      ∃ h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), ∀ t ∈ Icc (0 : ℝ) 1, (h (p t)).2 = 0) :
    ∃ arc : ℝ → ℝ × ℝ, Continuous arc ∧ Function.Injective arc ∧
      arc 0 = E.point x ∧ arc '' Ioc 0 1 ⊆ connectedComponentIn E.traceᶜ z := by
  obtain ⟨p, U, cont, inj, mid, openU, atPort, trace⟩ := E.exists_bivalent_trace_arc degree
  obtain ⟨h, flat⟩ := straighten p cont inj
  have flatTrace (q : ℝ × ℝ) (hq : q ∈ U ∩ E.trace) : (h q).2 = (h (E.point x)).2 := by
    rw [trace] at hq
    obtain ⟨t, ht, rfl⟩ := hq.2
    rw [flat t ht, ← mid, flat (1 / 2) (by norm_num)]
  obtain ⟨arc, continuous, injective, start, _, enters⟩ :=
    E.exists_face_access_of_straightening h openU atPort flatTrace front
  exact ⟨arc, continuous, injective, start, enters⟩

/-- A charted vertex on a face boundary admits an embedded arc germ into that
specific face, contained in any prescribed open neighborhood of the vertex. -/
theorem LocalCurveRays.exists_face_access [Finite V] {x : V} (R : LocalCurveRays E x)
    {z : ℝ × ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hx : E.point x ∈ U)
    (front : E.point x ∈ frontier (connectedComponentIn E.traceᶜ z)) :
    ∃ arc : ℝ → ℝ × ℝ, Continuous arc ∧ Function.Injective arc ∧
      arc 0 = E.point x ∧ arc '' Icc 0 1 ⊆ U ∧
      arc '' Ioc 0 1 ⊆ connectedComponentIn E.traceᶜ z := by
  let f := R.chart.homeo
  let o := f (E.point x)
  obtain ⟨N, hN, hoN, near⟩ := R.trace_near_vertex
  have htips : IsClosed (range R.tip) := (Set.finite_range _).isClosed
  have hoNot : o ∉ range R.tip := by rintro ⟨a, ha⟩; exact R.away a ha
  let S := (N ∩ f.symm ⁻¹' U) \ range R.tip
  have hs : IsOpen S := (hN.inter (hU.preimage f.symm.continuous)).inter htips.isOpen_compl
  have hoS : o ∈ S := ⟨⟨hoN, by simpa [o] using hx⟩, hoNot⟩
  obtain ⟨r, hr, ball⟩ := Metric.mem_nhds_iff.mp (hs.mem_nhds hoS)
  have hood : f ⁻¹' Metric.ball o r ∈ nhds (E.point x) :=
    (Metric.isOpen_ball.preimage f.continuous).mem_nhds (Metric.mem_ball_self hr)
  obtain ⟨y, hyBall, hyFace⟩ := mem_closure_iff_nhds.mp (frontier_subset_closure front) _ hood
  let b := f y
  have hb : b ∈ Metric.ball o r := hyBall
  have off : b ∉ f '' E.trace := by
    rintro ⟨w, hw, eq⟩
    exact (connectedComponentIn_subset E.traceᶜ z hyFace) (f.injective eq ▸ hw)
  have bo : b ≠ o := fun eq ↦ off ⟨E.point x, Or.inl (mem_range_self x), eq.symm⟩
  let arc := fun t : ℝ ↦ f.symm (linePoint o b t)
  have cont : Continuous arc := f.symm.continuous.comp (by unfold linePoint; fun_prop)
  have start : arc 0 = E.point x := by simp [arc, linePoint, o]
  have inside {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : linePoint o b t ∈ Metric.ball o r := by
    rw [Metric.mem_ball, dist_linePoint_left, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left dist_nonneg ht.2).trans_lt hb
  refine ⟨arc, cont, f.symm.injective.comp (linePoint_injective_right bo), start, ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact (ball (inside ht)).1.2
  · have avoids : arc '' Ioc 0 1 ⊆ E.traceᶜ := by
      rintro _ ⟨t, ht, rfl⟩ htrace
      have ht' : 0 < t := ht.1
      have mem := ball (inside ⟨ht'.le, ht.2⟩)
      rcases near _ mem.1.1 ⟨arc t, htrace, f.apply_symm_apply _⟩ with h | ⟨a, s, hs', h⟩
      · change linePoint o b t = o at h
        exact ht'.ne' ((linePoint_injective_right (o := o) (y := b) bo)
          (h.trans (by simp [linePoint])))
      · have eq : b = linePoint o (R.tip a) (s / t) := by
          unfold linePoint at h ⊢
          have h₁ := congrArg Prod.fst h
          have h₂ := congrArg Prod.snd h
          dsimp at h₁ h₂
          ext <;> dsimp <;> field_simp <;> nlinarith
        have tipFar : r ≤ dist (R.tip a) o := by
          by_contra! close
          exact (ball (Metric.mem_ball.mpr close)).2 (mem_range_self a)
        have nonneg : 0 ≤ s / t := div_nonneg hs'.1 ht'.le
        have bound : s / t ≤ 1 := by
          have db : dist b o < r := hb
          rw [eq, dist_linePoint_left, abs_of_nonneg nonneg] at db
          by_contra! big
          nlinarith
        obtain ⟨v, hv, ray⟩ := R.initial a
        have onRay : b ∈ linePoint o (R.tip a) '' Icc (0 : ℝ) 1 :=
          ⟨s / t, ⟨nonneg, bound⟩, eq.symm⟩
        rw [← ray] at onRay
        obtain ⟨q, ⟨u, hu, rfl⟩, hq⟩ := onRay
        exact off ⟨_, Or.inr (mem_iUnion.mpr ⟨⟨(x, a.val), a.property⟩,
          ⟨u, ⟨hu.1, hu.2.trans hv.2⟩, rfl⟩⟩), hq⟩
    have conn : IsPreconnected (arc '' Ioc 0 1) :=
      isPreconnected_Ioc.image _ cont.continuousOn
    have atEnd : y ∈ arc '' Ioc 0 1 := ⟨1, ⟨zero_lt_one, le_rfl⟩, by simp [arc, linePoint, b]⟩
    have sub : arc '' Ioc 0 1 ⊆ connectedComponentIn E.traceᶜ y :=
      conn.subset_connectedComponentIn atEnd avoids
    simpa only [connectedComponentIn_eq hyFace] using sub

/-- Distinct charted ports incident with the same face admit pairwise disjoint
local access arcs into that face. The arcs may be confined to any prescribed
open neighborhood of each port. -/
theorem exists_disjoint_face_access [Finite V] {ι : Type*} [Finite ι] (port : ι ↪ V)
    (charts : ∀ i, LocalCurveRays E (port i)) {z : ℝ × ℝ}
    (front : ∀ i, E.point (port i) ∈ frontier (connectedComponentIn E.traceᶜ z))
    (U : ι → Set (ℝ × ℝ)) (hU : ∀ i, IsOpen (U i)) (hport : ∀ i, E.point (port i) ∈ U i) :
    ∃ arc : ι → ℝ → ℝ × ℝ,
      (∀ i, Continuous (arc i) ∧ Function.Injective (arc i) ∧
        arc i 0 = E.point (port i) ∧ arc i '' Icc 0 1 ⊆ U i ∧
        arc i '' Ioc 0 1 ⊆ connectedComponentIn E.traceᶜ z) ∧
      Pairwise (fun i j ↦ Disjoint (arc i '' Icc 0 1) (arc j '' Icc 0 1)) := by
  let c := E.point ∘ port
  have injective : Function.Injective c := E.injective.comp port.injective
  let R (i : ι) := ⋂ j : {j : ι // j ≠ i}, {q | dist q (c i) < dist q (c j.val)}
  have openR (i : ι) : IsOpen (R i) :=
    isOpen_iInter_of_finite fun _ ↦ isOpen_lt (continuous_id.dist continuous_const)
      (continuous_id.dist continuous_const)
  have atPort (i : ι) : c i ∈ R i := by
    apply mem_iInter.mpr
    intro j
    change dist (c i) (c i) < dist (c i) (c j.val)
    rw [dist_self, dist_pos]
    exact fun eq ↦ j.property (injective eq).symm
  have disjointR : Pairwise (fun i j ↦ Disjoint (R i) (R j)) := by
    intro i j ne
    refine disjoint_left.mpr fun {q} hi hj ↦ ?_
    have hij : dist q (c i) < dist q (c j) := mem_iInter.mp hi ⟨j, ne.symm⟩
    have hji : dist q (c j) < dist q (c i) := mem_iInter.mp hj ⟨i, ne⟩
    exact hij.asymm hji
  have access (i : ι) := (charts i).exists_face_access ((hU i).inter (openR i))
    ⟨hport i, atPort i⟩ (front i)
  choose arc h using access
  refine ⟨arc, fun i ↦ ?_, fun i j ne ↦ ?_⟩
  · obtain ⟨cont, inj, start, inside, face⟩ := h i
    exact ⟨cont, inj, start, inside.trans inter_subset_left, face⟩
  · exact (disjointR ne).mono ((h i).2.2.2.1.trans inter_subset_right)
      ((h j).2.2.2.1.trans inter_subset_right)

private theorem exists_first_level {f : ℝ → ℝ} (cont : Continuous f) {level : ℝ}
    (start : f 0 < level) (finish : level ≤ f 1) :
    ∃ t ∈ Ioc (0 : ℝ) 1, f t = level ∧ ∀ s ∈ Ico (0 : ℝ) t, f s < level := by
  let A := Icc (0 : ℝ) 1 ∩ f ⁻¹' Ici level
  have closed : IsClosed A := isClosed_Icc.inter (isClosed_Ici.preimage cont)
  have one : (1 : ℝ) ∈ A := ⟨⟨zero_le_one, le_rfl⟩, finish⟩
  have bounded : BddBelow A := ⟨0, fun _ h ↦ h.1.1⟩
  let t := sInf A
  have ht : t ∈ A := closed.csInf_mem ⟨1, one⟩ bounded
  have pos : 0 < t := lt_of_le_of_ne ht.1.1 fun eq ↦ start.not_ge (eq ▸ ht.2)
  have before (s : ℝ) (hs : s ∈ Ico (0 : ℝ) t) : f s < level := by
    by_contra! ge
    exact hs.2.not_ge (csInf_le bounded ⟨⟨hs.1, hs.2.le.trans ht.1.2⟩, ge⟩)
  obtain ⟨s, hs, eq⟩ := intermediate_value_Icc pos.le cont.continuousOn ⟨start.le, ht.2⟩
  have st : s = t := by
    by_contra ne
    exact (before s ⟨hs.1, lt_of_le_of_ne hs.2 ne⟩).ne eq
  exact ⟨t, ⟨pos, ht.1.2⟩, st ▸ eq, before⟩

/-- If the chosen face reaches the exterior of a circle enclosing the port,
the port can be joined to that circle by a path through the face. Here `radius`
may be squared Euclidean distance. No simplicity of the whole path is asserted. -/
theorem LocalCurveRays.exists_face_boundary_path [Finite V] {x : V} (R : LocalCurveRays E x)
    {z y : ℝ × ℝ} (front : E.point x ∈ frontier (connectedComponentIn E.traceᶜ z))
    (hy : y ∈ connectedComponentIn E.traceᶜ z)
    (radius : (ℝ × ℝ) → ℝ) (contRadius : Continuous radius) (level : ℝ)
    (inside : radius (E.point x) < level) (outside : level ≤ radius y) :
    ∃ p : ℝ → ℝ × ℝ, Continuous p ∧ p 0 = E.point x ∧ radius (p 1) = level ∧
      p '' Ioc 0 1 ⊆ connectedComponentIn E.traceᶜ z ∧
      ∀ t ∈ Ico (0 : ℝ) 1, radius (p t) < level := by
  let F := connectedComponentIn E.traceᶜ z
  have hF : IsOpen F := E.trace_compact.isClosed.isOpen_compl.connectedComponentIn
  have hpF : IsPathConnected F := hF.isConnected_iff_isPathConnected.mp
    (isConnected_connectedComponentIn_iff.mpr (connectedComponentIn_nonempty_iff.mp ⟨y, hy⟩))
  obtain ⟨arc, cont, _, start, _, face⟩ :=
    R.exists_face_access (U := univ) isOpen_univ (mem_univ _) front
  let p : Path (E.point x) (arc 1) :=
    ⟨⟨arc ∘ Subtype.val, cont.comp continuous_subtype_val⟩, start, rfl⟩
  have tip : arc 1 ∈ F := face ⟨1, ⟨zero_lt_one, le_rfl⟩, rfl⟩
  obtain ⟨q, hq⟩ := hpF.joinedIn _ tip _ hy
  let route := (p.trans q).extend
  have positive : route '' Ioc 0 1 ⊆ F := by
    rintro _ ⟨s, hs, rfl⟩
    by_cases half : s ≤ 1 / 2
    · change (p.trans q).extend s ∈ F
      rw [Path.extend_trans_of_le_half _ _ half,
        Path.extend_extends _ (show 2 * s ∈ Icc (0 : ℝ) 1 from ⟨by linarith [hs.1],
          by linarith⟩)]
      exact face ⟨2 * s, ⟨by linarith [hs.1], by linarith⟩, rfl⟩
    · change (p.trans q).extend s ∈ F
      rw [Path.extend_trans_of_half_le _ _ (le_of_not_ge half),
        Path.extend_extends _ (show 2 * s - 1 ∈ Icc (0 : ℝ) 1 from
          ⟨by linarith, by linarith [hs.2]⟩)]
      exact hq _
  have r0 : route 0 = E.point x := (p.trans q).extend_zero
  have r1 : route 1 = y := (p.trans q).extend_one
  obtain ⟨t, ht, eq, before⟩ := exists_first_level (contRadius.comp (p.trans q).continuous_extend)
    (show radius (route 0) < level by rwa [r0]) (show level ≤ radius (route 1) by rwa [r1])
  refine ⟨fun s ↦ route (s * t), (p.trans q).continuous_extend.comp
    (continuous_id.mul continuous_const), by simpa, by simpa using eq, ?_, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact positive ⟨s * t, ⟨mul_pos hs.1 ht.1,
      (mul_le_of_le_one_left ht.1.le hs.2).trans ht.2⟩, rfl⟩
  · intro s hs
    exact before _ ⟨mul_nonneg hs.1 ht.1.le, mul_lt_of_lt_one_left ht.1 hs.2⟩

/-- Trim disjoint access arcs at their first crossing of a common boundary.
For a Euclidean circle take `radius` to be squared Euclidean distance to its
center and `level` to be its squared radius. -/
theorem trim_disjoint_access {X ι : Type*} [TopologicalSpace X]
    (radius : X → ℝ) (cont : Continuous radius) (level : ℝ)
    (start : ι → X) (F : Set X) (arc : ι → ℝ → X)
    (access : ∀ i, Continuous (arc i) ∧ InjOn (arc i) (Icc 0 1) ∧ arc i 0 = start i ∧
      arc i '' Ioc 0 1 ⊆ F)
    (disjoint : Pairwise (fun i j ↦ Disjoint (arc i '' Icc 0 1) (arc j '' Icc 0 1)))
    (inside : ∀ i, radius (start i) < level) (reaches : ∀ i, level ≤ radius (arc i 1)) :
    ∃ out : ι → ℝ → X,
      (∀ i, Continuous (out i) ∧ InjOn (out i) (Icc 0 1) ∧ out i 0 = start i ∧
        out i '' Ioc 0 1 ⊆ F ∧ radius (out i 1) = level ∧
        (∀ t ∈ Ico (0 : ℝ) 1, radius (out i t) < level)) ∧
      Pairwise (fun i j ↦ Disjoint (out i '' Icc 0 1) (out j '' Icc 0 1)) := by
  have exit (i : ι) := exists_first_level (cont.comp (access i).1)
    (show radius (arc i 0) < level from (access i).2.2.1.symm ▸ inside i) (reaches i)
  choose t ht eq before using exit
  let out := fun i (s : ℝ) ↦ arc i (s * t i)
  have scale (i : ι) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : s * t i ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hs.1 (ht i).1.le, (mul_le_of_le_one_left (ht i).1.le hs.2).trans (ht i).2⟩
  refine ⟨out, ?_, ?_⟩
  · intro i
    obtain ⟨hcont, inj, atStart, face⟩ := access i
    refine ⟨hcont.comp (continuous_id.mul continuous_const), ?_, ?_, ?_, ?_, ?_⟩
    · intro a ha b hb h
      exact mul_right_cancel₀ (ht i).1.ne' (inj (scale i ha) (scale i hb) h)
    · simpa [out] using atStart
    · rintro _ ⟨s, hs, rfl⟩
      exact face ⟨s * t i, ⟨mul_pos hs.1 (ht i).1, (scale i ⟨hs.1.le, hs.2⟩).2⟩, rfl⟩
    · simpa [out] using eq i
    · intro s hs
      exact before i _ ⟨mul_nonneg hs.1 (ht i).1.le,
        mul_lt_of_lt_one_left (ht i).1 hs.2⟩
  · have sub (i : ι) : out i '' Icc 0 1 ⊆ arc i '' Icc 0 1 := by
      rintro _ ⟨s, hs, rfl⟩
      exact ⟨s * t i, scale i hs, rfl⟩
    exact fun _ _ ne ↦ (disjoint ne).mono (sub _) (sub _)

end Erdos64.PlanarSixHub
