import Mathlib.Topology.Path
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Order.Zorn

/-!
# Extracting an arc from a path

The minimal closed set of retained parameters follows the reduction argument
in Isabelle/HOL's `HOL-Analysis.Arcwise_Connected.path_contains_arc`.
The reparametrization uses a convergent weighted sum of distances to prefixes.
-/

namespace Erdos64

open Set

private def Retained {X : Type*} (f : ℝ → X) (K : Set ℝ) : Prop :=
  IsClosed K ∧ K ⊆ Icc 0 1 ∧ 0 ∈ K ∧ 1 ∈ K ∧
    ∀ ⦃s t⦄, s ∈ K → t ∈ K → Disjoint (Ioo s t) K → s ≤ t → f s = f t

private theorem retained_gap {X : Type*} {f : ℝ → X} {K : Set ℝ}
    (hK : Retained f K) {s t : ℝ} (hs : s ∈ K) (ht : t ∈ K)
    {w z : ℝ} (hw : s ≤ w) (hz : z ≤ t) (wz : w ≤ z)
    (off : Disjoint (Icc w z) K) :
    ∃ l ∈ K ∩ Icc s w, ∃ u ∈ K ∩ Icc z t, f l = f u := by
  obtain ⟨l, hl, maxL⟩ := (isCompact_Icc.inter_left hK.1).exists_isGreatest
    (show (K ∩ Icc s w).Nonempty from ⟨s, hs, le_rfl, hw⟩)
  obtain ⟨u, hu, minR⟩ := (isCompact_Icc.inter_left hK.1).exists_isLeast
    (show (K ∩ Icc z t).Nonempty from ⟨t, ht, hz, le_rfl⟩)
  refine ⟨l, hl, u, hu, hK.2.2.2.2 hl.1 hu.1 ?_ (hl.2.2.trans (wz.trans hu.2.1))⟩
  apply disjoint_left.mpr
  rintro x ⟨lx, xu⟩ hx
  by_cases xw : x ≤ w
  · exact lx.not_ge (maxL ⟨hx, hl.2.1.trans lx.le, xw⟩)
  by_cases zx : z ≤ x
  · exact xu.not_ge (minR ⟨hx, zx, xu.le.trans hu.2.2⟩)
  exact off.le_bot ⟨⟨le_of_not_ge xw, le_of_not_ge zx⟩, hx⟩

private theorem exists_minimal_retained {X : Type*} [MetricSpace X] {f : ℝ → X}
    (cont : ContinuousOn f (Icc 0 1)) : ∃ K, Minimal (Retained f) K := by
  classical
  apply zorn_superset {K | Retained f K}
  intro c hc chain
  rcases c.eq_empty_or_nonempty with rfl | ⟨K, hK⟩
  · refine ⟨Icc 0 1, ⟨isClosed_Icc, Subset.rfl, ⟨le_rfl, zero_le_one⟩,
      ⟨zero_le_one, le_rfl⟩, ?_⟩, by simp⟩
    intro s t hs ht off le
    rcases le.eq_or_lt with rfl | lt
    · rfl
    · obtain ⟨v, hv⟩ := nonempty_Ioo.mpr lt
      exact (off.le_bot ⟨hv, hs.1.trans hv.1.le, hv.2.le.trans ht.2⟩).elim
  letI : Nonempty c := ⟨⟨K, hK⟩⟩
  let T := ⋂ i : c, i.val
  have sub : T ⊆ Icc 0 1 := (iInter_subset _ ⟨K, hK⟩).trans (hc hK).2.1
  have lower (s : Set ℝ) (hs : s ∈ c) : T ⊆ s :=
    iInter_subset (fun i : c ↦ i.val) (⟨s, hs⟩ : c)
  refine ⟨T, ⟨isClosed_iInter (fun i ↦ (hc i.property).1), sub,
    mem_iInter.mpr (fun i ↦ (hc i.property).2.2.1),
    mem_iInter.mpr (fun i ↦ (hc i.property).2.2.2.1), ?_⟩,
    lower⟩
  intro s t hs ht gap le
  rcases le.eq_or_lt with rfl | lt
  · rfl
  by_contra diff
  have half : 0 < dist (f s) (f t) / 2 := half_pos (dist_pos.mpr diff)
  obtain ⟨δ, hδ, near⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous cont) _ half
  let d := min (δ / 2) ((t - s) / 3)
  have dp : 0 < d := lt_min (half_pos hδ) (by linarith)
  have dd : d < δ := (min_le_left _ _).trans_lt (by linarith)
  have order : s + d ≤ t - d := by
    have := min_le_right (δ / 2) ((t - s) / 3)
    linarith
  have misses : (Icc (s + d) (t - d) ∩ ⋂ i : c, i.val) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro v ⟨hv, hvT⟩
    exact gap.le_bot ⟨⟨by linarith [hv.1], by linarith [hv.2]⟩, hvT⟩
  have dir : Directed (· ⊇ ·) (fun i : c ↦ i.val) := by
    intro i j
    rcases chain.total i.property j.property with h | h
    · exact ⟨i, Subset.rfl, h⟩
    · exact ⟨j, h, Subset.rfl⟩
  obtain ⟨i, hi⟩ := isCompact_Icc.elim_directed_family_closed _ (fun i ↦ (hc i.property).1)
    misses dir
  obtain ⟨l, hl, u, hu, eq⟩ := retained_gap (hc i.property) (mem_iInter.mp hs i)
    (mem_iInter.mp ht i) (by linarith) (by linarith) order (disjoint_iff_inter_eq_empty.mpr hi)
  have ls : dist l s < δ := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hl.2.1)]
    linarith [hl.2.2]
  have ut : dist u t < δ := by
    rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.2.2)]
    linarith [hu.2.1]
  have el := near l ((hc i.property).2.1 hl.1) s (sub hs) ls
  have eu := near u ((hc i.property).2.1 hu.1) t (sub ht) ut
  rw [eq, dist_comm (f u) (f s)] at el
  linarith [dist_triangle (f s) (f u) (f t)]

private theorem same_on_retained_gap {X : Type*} {f : ℝ → X} {K : Set ℝ}
    (minimal : Minimal (Retained f) K) {l u : ℝ} (hl : l ∈ K) (hu : u ∈ K)
    (le : l ≤ u) (eq : f l = f u) : Disjoint (Ioo l u) K := by
  have hK := minimal.prop
  let T := K \ Ioo l u
  have rest : Retained f T := by
    refine ⟨hK.1.sdiff isOpen_Ioo, diff_subset.trans hK.2.1,
      ⟨hK.2.2.1, fun h ↦ h.1.not_ge (hK.2.1 hl).1⟩,
      ⟨hK.2.2.2.1, fun h ↦ h.2.not_ge (hK.2.1 hu).2⟩, ?_⟩
    intro s t hs ht gap st
    by_cases separate : Disjoint (Ioo s t) (Ioo l u)
    · apply hK.2.2.2.2 hs.1 ht.1 _ st
      exact disjoint_left.mpr fun x hx hKx ↦
        disjoint_left.mp gap hx ⟨hKx, fun h ↦ disjoint_left.mp separate hx h⟩
    · obtain ⟨v, ⟨sv, vt⟩, ⟨lv, vu⟩⟩ := not_disjoint_iff.mp separate
      have sl : s ≤ l := le_of_not_gt fun h ↦ hs.2 ⟨h, sv.trans vu⟩
      have ut : u ≤ t := le_of_not_gt fun h ↦ ht.2 ⟨lv.trans vt, h⟩
      have e₁ := hK.2.2.2.2 hs.1 hl (disjoint_left.mpr fun x hx hxK ↦
        disjoint_left.mp gap ⟨hx.1, hx.2.trans_le (le.trans ut)⟩
          ⟨hxK, fun h ↦ hx.2.not_ge h.1.le⟩) sl
      have e₂ := hK.2.2.2.2 hu ht.1 (disjoint_left.mpr fun x hx hxK ↦
        disjoint_left.mp gap ⟨(sl.trans le).trans_lt hx.1, hx.2⟩
          ⟨hxK, fun h ↦ hx.1.not_ge h.2.le⟩) ut
      exact e₁.trans (eq.trans e₂)
  have all : K ⊆ T := minimal.le_of_le rest diff_subset
  exact disjoint_left.mpr fun x h hx ↦ (all hx).2 h

/-- Collapse the loops of a path without adding any point to its image. In
the resulting path every point fibre is an interval. -/
theorem exists_path_with_interval_fibers {X : Type*} [MetricSpace X] {a b : X} (p : Path a b) :
    ∃ q : Path a b, range q ⊆ range p ∧
      ∀ ⦃s t u : unitInterval⦄, s ≤ t → t ≤ u → q s = q u → q t = q s := by
  classical
  let f := p.extend
  obtain ⟨K, minimal⟩ := exists_minimal_retained f.continuous.continuousOn
  have hK := minimal.prop
  have compact : IsCompact K := isCompact_Icc.of_isClosed_subset hK.1 hK.2.1
  have low (t : unitInterval) : ∃ l, IsGreatest (K ∩ Iic t.val) l :=
    (compact.inter_right isClosed_Iic).exists_isGreatest ⟨0, hK.2.2.1, t.property.1⟩
  have high (t : unitInterval) : ∃ u, IsLeast (K ∩ Ici t.val) u :=
    (compact.inter_right isClosed_Ici).exists_isLeast ⟨1, hK.2.2.2.1, t.property.2⟩
  let l (t : unitInterval) := (low t).choose
  let u (t : unitInterval) := (high t).choose
  have lK (t : unitInterval) : l t ∈ K := (low t).choose_spec.1.1
  have uK (t : unitInterval) : u t ∈ K := (high t).choose_spec.1.1
  have lt (t : unitInterval) : l t ≤ t.val := (low t).choose_spec.1.2
  have tu (t : unitInterval) : t.val ≤ u t := (high t).choose_spec.1.2
  have leftBound {t : unitInterval} {x : ℝ} (hx : x ∈ K) (h : x ≤ t.val) : x ≤ l t :=
    (low t).choose_spec.2 ⟨hx, h⟩
  have rightBound {t : unitInterval} {x : ℝ} (hx : x ∈ K) (h : t.val ≤ x) : u t ≤ x :=
    (high t).choose_spec.2 ⟨hx, h⟩
  let g (t : unitInterval) := f (l t)
  have value (t : unitInterval) : f (u t) = g t := by
    apply (hK.2.2.2.2 (lK t) (uK t) ?_ ((lt t).trans (tu t))).symm
    apply disjoint_left.mpr
    intro x hx hxK
    rcases le_total x t.val with h | h
    · exact hx.1.not_ge (leftBound hxK h)
    · exact hx.2.not_ge (rightBound hxK h)
  have lmono : Monotone l := fun _ t h ↦ leftBound (lK _) ((lt _).trans h)
  have bound (ε : ℝ) (hε : 0 < ε) : ∃ δ > 0, ∀ s t : unitInterval,
      s ≤ t → dist s t < δ → dist (g s) (g t) < ε := by
    obtain ⟨δ, δpos, near⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous f.continuous.continuousOn) ε hε
    refine ⟨δ, δpos, fun s t st close ↦ ?_⟩
    by_cases h : l t ≤ s.val
    · have same := (lmono st).antisymm (leftBound (lK t) h)
      simpa [g, same] using hε
    · have stl : s.val ≤ l t := (lt_of_not_ge h).le
      have inside : u s ≤ l t := rightBound (lK t) stl
      have d : dist (u s) (l t) ≤ dist s t := by
        change dist (u s) (l t) ≤ dist s.val t.val
        have st' : s.val ≤ t.val := st
        simp only [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr inside),
          abs_of_nonpos (sub_nonpos.mpr st')]
        linarith [tu s, lt t]
      rw [← value s]
      exact near (u s) (hK.2.1 (uK s)) (l t) (hK.2.1 (lK t)) (d.trans_lt close)
  have continuous : Continuous g := by
    apply UniformContinuous.continuous
    rw [Metric.uniformContinuous_iff]
    intro ε hε
    obtain ⟨δ, hδ, near⟩ := bound ε hε
    exact ⟨δ, hδ, fun {s t} close ↦ (le_total s t).elim (fun h ↦ near s t h close)
      (fun h ↦ by rw [dist_comm]; exact near t s h (dist_comm s t ▸ close))⟩
  have lZero : l 0 = 0 := (lt 0).antisymm (hK.2.1 (lK 0)).1
  have lOne : l 1 = 1 := (lt 1).antisymm (leftBound hK.2.2.2.1 le_rfl)
  let q : Path a b := ⟨⟨g, continuous⟩, by simp [g, lZero, f], by simp [g, lOne, f]⟩
  refine ⟨q, ?_, ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact ⟨⟨l t, hK.2.1 (lK t)⟩, (p.extend_extends (hK.2.1 (lK t))).symm⟩
  · intro s t v st tv eq
    change g s = g v at eq
    change g t = g s
    have sv : s.val ≤ v.val := st.trans tv
    have gap := same_on_retained_gap minimal (lK s) (uK v)
      ((lt s).trans (sv.trans (tu v))) (eq.trans (value v).symm)
    have a : l s ≤ l t := lmono st
    have tv' : t.val ≤ v.val := tv
    have b : l t ≤ u v := (lt t).trans (tv'.trans (tu v))
    rcases a.eq_or_lt with h | h
    · exact congrArg f h.symm
    rcases b.eq_or_lt with h' | h'
    · exact (congrArg f h').trans ((value v).trans eq.symm)
    · exact (disjoint_left.mp gap ⟨h, h'⟩ (lK t)).elim

private theorem continuous_prefix_distance {X : Type*} [MetricSpace X] {a b : X}
    (q : Path a b) (x : X) :
    Continuous (fun t : unitInterval ↦ Metric.infDist x (q '' Iic t)) := by
  let D (t : unitInterval) := Metric.infDist x (q '' Iic t)
  have anti : Antitone D := fun s t st ↦ Metric.infDist_le_infDist_of_subset
    (image_mono (Iic_subset_Iic.mpr st)) ⟨q s, mem_image_of_mem _ right_mem_Iic⟩
  apply UniformContinuous.continuous
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨δ, hδ, control⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous q.continuous) ε hε
  have step (s t : unitInterval) (st : s ≤ t) (near : dist s t < δ) :
      dist (D s) (D t) < ε := by
    have comp := isClosed_Iic.isCompact.image q.continuous (s := Iic t)
    obtain ⟨_, ⟨u, ut, rfl⟩, atMin⟩ := comp.exists_infDist_eq_dist
      ⟨q t, mem_image_of_mem _ right_mem_Iic⟩ x
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (anti st))]
    rcases le_or_gt u s with us | su
    · have le : D s ≤ D t :=
        (Metric.infDist_le_dist_of_mem (mem_image_of_mem q (show u ∈ Iic s from us))).trans
          (le_of_eq atMin.symm)
      linarith
    · have du : dist s u ≤ dist s t := by
        change dist s.val u.val ≤ dist s.val t.val
        have sut : s.val ≤ u.val := su.le
        have stt : s.val ≤ t.val := st
        rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr sut),
          abs_of_nonpos (sub_nonpos.mpr stt)]
        exact neg_le_neg (sub_le_sub_left (show u.val ≤ t.val from ut) _)
      have e := control (du.trans_lt near)
      have ds : D s ≤ dist x (q s) :=
        Metric.infDist_le_dist_of_mem (mem_image_of_mem q right_mem_Iic)
      have tri := dist_triangle x (q u) (q s)
      rw [dist_comm (q u) (q s)] at tri
      change D t = _ at atMin
      linarith
  exact ⟨δ, hδ, fun {s t} near ↦ (le_total s t).elim (fun h ↦ step s t h near)
    (fun h ↦ by rw [dist_comm]; exact step t s h (dist_comm s t ▸ near))⟩

/-- A path with interval fibres can be parametrized injectively without
changing its image or endpoints. -/
theorem exists_injective_path_of_interval_fibers {X : Type*} [MetricSpace X] {a b : X}
    (q : Path a b) (ab : a ≠ b)
    (fibers : ∀ ⦃s t u : unitInterval⦄, s ≤ t → t ≤ u → q s = q u → q t = q s) :
    ∃ arc : Path a b, Function.Injective arc ∧ range arc = range q := by
  classical
  let sample := TopologicalSpace.denseSeq unitInterval
  let D (n : ℕ) (t : unitInterval) := Metric.infDist (q (sample n)) (q '' Iic t)
  have anti (n : ℕ) : Antitone (D n) := fun s t st ↦ Metric.infDist_le_infDist_of_subset
    (image_mono (Iic_subset_Iic.mpr st)) ⟨q s, mem_image_of_mem _ right_mem_Iic⟩
  let w (n : ℕ) := (1 / 2 : ℝ) ^ n
  have weights : Summable w := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have pos (n : ℕ) : 0 < w n := by dsimp [w]; positivity
  let term (n : ℕ) (t : unitInterval) := w n * (1 - min 1 (D n t))
  have bound (n : ℕ) (t : unitInterval) : ‖term n t‖ ≤ w n := by
    have lo : 0 ≤ min 1 (D n t) := le_min zero_le_one Metric.infDist_nonneg
    have hi : min 1 (D n t) ≤ 1 := min_le_left _ _
    have factor : 0 ≤ 1 - min 1 (D n t) := sub_nonneg.mpr hi
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pos n).le factor)]
    exact mul_le_of_le_one_right (pos n).le (by linarith)
  let σ (t : unitInterval) := ∑' n, term n t
  have sum (t : unitInterval) : Summable (fun n ↦ term n t) :=
    weights.of_norm_bounded (fun n ↦ bound n t)
  have cont : Continuous σ := continuous_tsum
    (fun n ↦ continuous_const.mul (continuous_const.sub
      (continuous_const.min (continuous_prefix_distance q (q (sample n))))))
    weights bound
  have termsMono (n : ℕ) : Monotone (term n) := by
    intro s t st
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left (min_le_min_left _ (anti n st)) _) (pos n).le
  have mono : Monotone σ := fun s t st ↦ (sum s).tsum_le_tsum (fun n ↦ termsMono n st) (sum t)
  have eqOf {s t : unitInterval} (st : s ≤ t) (eq : q s = q t) : σ s = σ t := by
    have imageEq : q '' Iic s = q '' Iic t := by
      refine (image_mono (Iic_subset_Iic.mpr st)).antisymm ?_
      rintro _ ⟨u, hu, rfl⟩
      rcases le_or_gt u s with h | h
      · exact mem_image_of_mem _ h
      · exact ⟨s, right_mem_Iic, (fibers h.le hu eq).symm⟩
    simp only [σ, term, D, imageEq]
  have strict {s t : unitInterval} (st : s ≤ t) (ne : q s ≠ q t) : σ s < σ t := by
    have off : q t ∉ q '' Iic s := by
      rintro ⟨u, hu, e⟩
      exact ne ((fibers hu st e).trans e)
    have comp : IsCompact (q '' Iic s) := isClosed_Iic.isCompact.image q.continuous
    have nonempty : (q '' Iic s).Nonempty := ⟨q s, mem_image_of_mem _ right_mem_Iic⟩
    have positive : 0 < Metric.infDist (q t) (q '' Iic s) :=
      lt_of_le_of_ne Metric.infDist_nonneg
        (fun eq ↦ off ((comp.isClosed.mem_iff_infDist_zero nonempty).mpr eq.symm))
    let δ := min 1 (Metric.infDist (q t) (q '' Iic s)) / 3
    have δpos : 0 < δ := by dsimp [δ]; exact div_pos (lt_min zero_lt_one positive) (by norm_num)
    have near := (TopologicalSpace.denseRange_denseSeq unitInterval).inter_nhds_nonempty
      ((Metric.isOpen_ball.preimage q.continuous).mem_nhds
        (show t ∈ q ⁻¹' Metric.ball (q t) δ from Metric.mem_ball_self δpos))
    obtain ⟨v, ⟨n, rfl⟩, hv⟩ := near
    have close : dist (q (sample n)) (q t) < δ := hv
    have lip : Metric.infDist (q t) (q '' Iic s) ≤
        D n s + dist (q t) (q (sample n)) := Metric.infDist_le_infDist_add_dist
    rw [dist_comm (q t) (q (sample n))] at lip
    have small : D n t < δ := (Metric.infDist_le_dist_of_mem
      (mem_image_of_mem q right_mem_Iic)).trans_lt close
    have big : δ < min 1 (D n s) := by
      have part₁ := min_le_left (1 : ℝ) (Metric.infDist (q t) (q '' Iic s))
      have part₂ := min_le_right (1 : ℝ) (Metric.infDist (q t) (q '' Iic s))
      change Metric.infDist (q t) (q '' Iic s) ≤ D n s + dist (q (sample n)) (q t) at lip
      exact lt_min (by dsimp [δ]; linarith) (by dsimp [δ] at *; linarith)
    exact (sum s).tsum_lt_tsum (fun i ↦ termsMono i st)
      (mul_lt_mul_of_pos_left (sub_lt_sub_left ((min_le_right _ _).trans_lt (small.trans big)) _)
        (pos n)) (sum t)
  have eqIff (s t : unitInterval) : σ s = σ t ↔ q s = q t := by
    rcases le_total s t with h | h
    · exact ⟨fun e ↦ by by_contra ne; exact (strict h ne).ne e, eqOf h⟩
    · exact ⟨fun e ↦ by by_contra ne; exact (strict h (Ne.symm ne)).ne e.symm,
        fun e ↦ (eqOf h e.symm).symm⟩
  let C := range σ
  let π (s : unitInterval) : C := ⟨σ s, mem_range_self s⟩
  have surj : Function.Surjective π := fun ⟨_, ⟨s, e⟩⟩ ↦ ⟨s, Subtype.ext e⟩
  have quo := IsQuotientMap.of_surjective_continuous surj
    (cont.subtype_mk (fun s ↦ mem_range_self s))
  let h (s : C) := q (surj s).choose
  have eval (s : unitInterval) : h (π s) = q s := (eqIff _ _).mp
    (congrArg Subtype.val (surj (π s)).choose_spec)
  have hc : Continuous h := quo.continuous_iff.mpr (q.continuous.congr (fun t ↦ (eval t).symm))
  have hi : Function.Injective h := by
    intro s t he
    exact ((surj s).choose_spec).symm.trans
      ((Subtype.ext ((eqIff _ _).mpr he)).trans (surj t).choose_spec)
  have interval : C = Icc (σ 0) (σ 1) := by
    apply subset_antisymm
    · rintro _ ⟨t, rfl⟩
      exact ⟨mono t.property.1, mono t.property.2⟩
    · have inside : IsPreconnected C := by
        let g : ℝ → ℝ := (⟨⟨σ, cont⟩, rfl, rfl⟩ : Path (σ 0) (σ 1)).extend
        have gcont : Continuous g := Path.continuous_extend _
        have image : g '' Icc 0 1 = C := Path.image_extend_of_subset _ Subset.rfl
        rw [← image]
        exact isPreconnected_Icc.image _ gcont.continuousOn
      exact inside.ordConnected.out (mem_range_self 0) (mem_range_self 1)
  have width : 0 < σ 1 - σ 0 := sub_pos.mpr
    (strict zero_le_one (by simpa using ab))
  let affine (t : unitInterval) : C := ⟨σ 0 + (σ 1 - σ 0) * t.val, by
    rw [interval]
    exact ⟨by nlinarith [t.property.1], by nlinarith [t.property.2]⟩⟩
  have aff0 : affine 0 = π 0 := Subtype.ext (by simp [affine, π])
  have aff1 : affine 1 = π 1 := Subtype.ext (by simp [affine, π])
  have surjAff : Function.Surjective affine := by
    rintro ⟨v, hv⟩
    rw [interval] at hv
    refine ⟨⟨(v - σ 0) / (σ 1 - σ 0), ⟨div_nonneg (sub_nonneg.mpr hv.1) width.le, ?_⟩⟩,
      Subtype.ext ?_⟩
    · rw [div_le_one width]
      exact sub_le_sub_right hv.2 _
    · dsimp [affine]
      field_simp
      ring
  let arc : Path a b :=
    ⟨⟨h ∘ affine, hc.comp ((continuous_const.add
      (continuous_const.mul continuous_subtype_val)).subtype_mk _)⟩,
      by simp [aff0, eval], by simp [aff1, eval]⟩
  refine ⟨arc, hi.comp ?_, ?_⟩
  · intro s t e
    exact Subtype.ext (mul_left_cancel₀ width.ne' (add_left_cancel (congrArg Subtype.val e)))
  · change range (h ∘ affine) = range q
    rw [surjAff.range_comp, ← surj.range_comp]
    exact congrArg range (funext eval)

/-- The image of a path with distinct endpoints contains an injective path
with those same endpoints. -/
theorem exists_injective_path_subset {X : Type*} [MetricSpace X] {a b : X}
    (p : Path a b) (ne : a ≠ b) :
    ∃ arc : Path a b, Function.Injective arc ∧ range arc ⊆ range p := by
  obtain ⟨q, sub, fibers⟩ := exists_path_with_interval_fibers p
  obtain ⟨arc, inj, eq⟩ := exists_injective_path_of_interval_fibers q ne fibers
  exact ⟨arc, inj, eq ▸ sub⟩

end Erdos64
