import Erdos64.PlanarTriangleSides
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.GroupTheory.Perm.List
import Mathlib.Data.Finset.Sort

namespace Erdos64.PlanarSixHub

open SimpleGraph Set
open scoped Classical

private def ray (o a : ℝ × ℝ) : ℂ := ⟨a.1 - o.1, a.2 - o.2⟩

/-- The polar angle of the ray from `o` through `a`, measured in `(-π, π]`. -/
noncomputable def rayAngle (o a : ℝ × ℝ) : ℝ := (ray o a).arg

/-- The counterclockwise angular distance, with zero for the same direction. -/
noncomputable def ccwDistance (a b : ℝ) : ℝ :=
  if a ≤ b then b - a else b - a + 2 * Real.pi

private theorem ray_ne_zero {o a : ℝ × ℝ} (h : a ≠ o) : ray o a ≠ 0 := by
  intro z
  exact h (Prod.ext (sub_eq_zero.mp (congrArg Complex.re z))
    (sub_eq_zero.mp (congrArg Complex.im z)))

private theorem turn_eq_sin (o a b : ℝ × ℝ) :
    turn o a b = (‖ray o a‖ * ‖ray o b‖) * Real.sin (rayAngle o b - rayAngle o a) := by
  rw [Real.sin_sub]
  unfold rayAngle
  calc
    _ = (‖ray o a‖ * Real.cos (ray o a).arg) * (‖ray o b‖ * Real.sin (ray o b).arg) -
        (‖ray o a‖ * Real.sin (ray o a).arg) * (‖ray o b‖ * Real.cos (ray o b).arg) := by
      simp [turn, ray]
    _ = _ := by ring

private theorem distance_range {a b : ℝ}
    (ha : a ∈ Ioc (-Real.pi) Real.pi) (hb : b ∈ Ioc (-Real.pi) Real.pi) :
    ccwDistance a b ∈ Ico 0 (2 * Real.pi) := by
  rcases ha with ⟨ha₁, ha₂⟩
  rcases hb with ⟨hb₁, hb₂⟩
  unfold ccwDistance
  split_ifs with h
  · exact ⟨by linarith, by linarith⟩
  · exact ⟨by linarith, by linarith⟩

private theorem sin_distance_diff (a b c : ℝ) :
    Real.sin (ccwDistance a b - ccwDistance a c) = Real.sin (b - c) := by
  unfold ccwDistance
  split_ifs <;>
    first
    | rw [show b - a + 2 * Real.pi - (c - a) = (b - c) + 2 * Real.pi by ring,
        Real.sin_add_two_pi]
    | rw [show b - a - (c - a + 2 * Real.pi) = (b - c) - 2 * Real.pi by ring,
        Real.sin_sub_two_pi]
    | congr 1; ring

private theorem sin_pos_iff_of_range {t : ℝ} (ht : t ∈ Ico 0 (2 * Real.pi)) :
    0 < Real.sin t ↔ 0 < t ∧ t < Real.pi := by
  constructor
  · intro pos
    have tp : 0 < t := lt_of_le_of_ne ht.1 (fun h ↦ by simp [← h] at pos)
    refine ⟨tp, ?_⟩
    by_contra! h
    have s : 0 ≤ Real.sin (t - Real.pi) := by
      rcases eq_or_lt_of_le h with eq | lt
      · simp [← eq]
      · exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [ht.2])).le
    rw [Real.sin_sub_pi] at s
    linarith
  · exact fun h ↦ Real.sin_pos_of_pos_of_lt_pi h.1 h.2

private theorem sector_sin_iff {b c : ℝ}
    (hb : b ∈ Ico 0 (2 * Real.pi)) (hc : c ∈ Ico 0 (2 * Real.pi))
    (ne : Real.sin b ≠ 0) :
    (if 0 < Real.sin b then 0 < Real.sin c ∧ 0 < Real.sin (b - c)
      else ¬ (0 ≤ Real.sin (c - b) ∧ 0 ≤ Real.sin (-c))) ↔ 0 < c ∧ c < b := by
  have bp : 0 < b := lt_of_le_of_ne hb.1 (fun h ↦ ne (by simp [← h]))
  by_cases bπ : b < Real.pi
  · rw [if_pos (Real.sin_pos_of_pos_of_lt_pi bp bπ)]
    constructor
    · intro ⟨s, t⟩
      have h := (sin_pos_iff_of_range hc).mp s
      refine ⟨h.1, ?_⟩
      by_contra! ge
      rcases eq_or_lt_of_le ge with eq | lt
      · simp [eq] at t
      · have neg := Real.sin_neg_of_neg_of_neg_pi_lt (x := b - c) (by linarith)
          (by linarith [h.2])
        linarith
    · intro ⟨cp, cb⟩
      exact ⟨Real.sin_pos_of_pos_of_lt_pi cp (cb.trans bπ),
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)⟩
  · have πb : Real.pi < b := lt_of_le_of_ne (le_of_not_gt bπ)
      (fun eq ↦ ne (by simp [← eq]))
    rw [if_neg (fun h ↦ bπ ((sin_pos_iff_of_range hb).mp h).2), Real.sin_neg]
    constructor
    · intro no
      have cp : 0 < c := by
        refine lt_of_le_of_ne hc.1 (fun eq ↦ no ?_)
        rw [← eq, zero_sub, Real.sin_neg, Real.sin_zero, neg_zero]
        exact ⟨neg_nonneg.mpr (le_of_not_gt
          (fun h ↦ bπ ((sin_pos_iff_of_range hb).mp h).2)), le_rfl⟩
      refine ⟨cp, ?_⟩
      by_contra! ge
      have cs : Real.sin c ≤ 0 :=
        le_of_not_gt (fun h ↦ (not_lt_of_ge (πb.le.trans ge))
          ((sin_pos_iff_of_range hc).mp h).2)
      apply no
      refine ⟨?_, neg_nonneg.mpr cs⟩
      rcases eq_or_lt_of_le ge with eq | lt
      · simp [eq]
      · exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hc.2])).le
    · intro ⟨cp, cb⟩ ⟨s, t⟩
      have πc : Real.pi ≤ c := le_of_not_gt (fun h ↦
        (not_le_of_gt (Real.sin_pos_of_pos_of_lt_pi cp h)) (neg_nonneg.mp t))
      exact (not_le_of_gt (Real.sin_neg_of_neg_of_neg_pi_lt
        (by linarith : c - b < 0) (by linarith [hb.2]))) s

/-- The determinant test agrees with the strict interval of counterclockwise
angles, including when the tested ray is one of the boundary rays. -/
theorem inCCWSector_iff_distance {o a b c : ℝ × ℝ}
    (ha : a ≠ o) (hb : b ≠ o) (hc : c ≠ o) (ne : turn o a b ≠ 0) :
    InCCWSector o a b c ↔
      0 < ccwDistance (rayAngle o a) (rayAngle o c) ∧
        ccwDistance (rayAngle o a) (rayAngle o c) < ccwDistance (rayAngle o a) (rayAngle o b) := by
  let A := rayAngle o a
  let B := ccwDistance A (rayAngle o b)
  let C := ccwDistance A (rayAngle o c)
  have turnStep (u v : ℝ × ℝ) :
      turn o u v = (‖ray o u‖ * ‖ray o v‖) *
        Real.sin (ccwDistance A (rayAngle o v) - ccwDistance A (rayAngle o u)) := by
    rw [sin_distance_diff, ← turn_eq_sin]
  have self : ccwDistance A (rayAngle o a) = 0 := by simp [ccwDistance, A]
  have ab := turnStep a b
  have ac := turnStep a c
  have ca := turnStep c a
  rw [self, sub_zero] at ab ac
  rw [self, zero_sub] at ca
  have pa := norm_pos_iff.mpr (ray_ne_zero ha)
  have pb := norm_pos_iff.mpr (ray_ne_zero hb)
  have pc := norm_pos_iff.mpr (ray_ne_zero hc)
  have sn : Real.sin B ≠ 0 := fun h ↦ ne (by rw [ab, h, mul_zero])
  unfold InCCWSector
  rw [ab, ac, turnStep c b, turnStep b c, ca]
  simp only [mul_pos_iff_of_pos_left (mul_pos pa pb),
    mul_pos_iff_of_pos_left (mul_pos pa pc), mul_pos_iff_of_pos_left (mul_pos pc pb),
    mul_nonneg_iff_of_pos_left (mul_pos pb pc), mul_nonneg_iff_of_pos_left (mul_pos pc pa)]
  exact sector_sin_iff
    (distance_range (Complex.arg_mem_Ioc _) (Complex.arg_mem_Ioc _))
    (distance_range (Complex.arg_mem_Ioc _) (Complex.arg_mem_Ioc _)) sn

private theorem distance_pos {a b : ℝ}
    (ha : a ∈ Ioc (-Real.pi) Real.pi) (hb : b ∈ Ioc (-Real.pi) Real.pi) (ne : a ≠ b) :
    0 < ccwDistance a b :=
  lt_of_le_of_ne (distance_range ha hb).1 (by
    unfold ccwDistance
    rcases ha with ⟨ha₁, ha₂⟩
    rcases hb with ⟨hb₁, hb₂⟩
    split_ifs
    · intro eq
      exact ne (by linarith)
    · linarith)

/-- The norm of the displacement used to measure a ray angle. -/
noncomputable def rayRadius (o z : ℝ × ℝ) : ℝ := ‖ray o z‖

theorem continuous_rayRadius (o : ℝ × ℝ) : Continuous (rayRadius o) := by
  change Continuous (fun z : ℝ × ℝ ↦ ‖Complex.equivRealProdCLM.symm (z - o)‖)
  fun_prop

@[simp] theorem rayRadius_self (o : ℝ × ℝ) : rayRadius o o = 0 := by
  simp only [rayRadius, norm_eq_zero]
  apply Complex.ext <;> simp [ray]

theorem rayRadius_eq_zero {o z : ℝ × ℝ} : rayRadius o z = 0 ↔ z = o :=
  ⟨fun h ↦ by by_contra ne; exact ray_ne_zero ne (norm_eq_zero.mp h), fun h ↦ h ▸ rayRadius_self o⟩

theorem dist_le_rayRadius (o z : ℝ × ℝ) : dist z o ≤ rayRadius o z := by
  rw [dist_eq_norm]
  exact Complex.equivRealProd_apply_le (ray o z)

private theorem ray_linePoint (o a : ℝ × ℝ) (t : ℝ) :
    ray o (linePoint o a t) = (t : ℂ) * ray o a := by
  apply Complex.ext <;> simp [ray, linePoint, Complex.mul_re, Complex.mul_im] <;> ring

/-- Positive segment parameters preserve the outgoing ray's angle. -/
theorem rayAngle_linePoint (o a : ℝ × ℝ) {t : ℝ} (ht : 0 < t) :
    rayAngle o (linePoint o a t) = rayAngle o a := by
  rw [rayAngle, ray_linePoint, Complex.arg_real_mul _ ht, rayAngle]

theorem rayRadius_linePoint (o a : ℝ × ℝ) {t : ℝ} (ht : 0 ≤ t) :
    rayRadius o (linePoint o a t) = t * rayRadius o a := by
  simp [rayRadius, ray_linePoint, abs_of_nonneg ht]

private theorem ray_injective (o : ℝ × ℝ) : Function.Injective (ray o) := by
  intro u v h
  exact Prod.ext (sub_left_injective (congrArg Complex.re h))
    (sub_left_injective (congrArg Complex.im h))

private theorem circleMap_ccw (o z : ℝ × ℝ) (A : ℝ) :
    circleMap 0 (rayRadius o z) (A + ccwDistance A (rayAngle o z)) = ray o z := by
  by_cases h : A ≤ rayAngle o z
  · rw [ccwDistance, if_pos h, add_sub_cancel]
    exact (circleMap_zero _ _).trans (Complex.norm_mul_exp_arg_mul_I _)
  · rw [ccwDistance, if_neg h, show A + (rayAngle o z - A + 2 * Real.pi) =
      rayAngle o z + 2 * Real.pi by ring, periodic_circleMap]
    exact (circleMap_zero _ _).trans (Complex.norm_mul_exp_arg_mul_I _)

/-- A sector of radius `r` with strict angular bounds measured from `a`. -/
def raySector (o a : ℝ × ℝ) (r l u : ℝ) : Set (ℝ × ℝ) :=
  {z | rayRadius o z ∈ Ioo 0 r ∧ ccwDistance (rayAngle o a) (rayAngle o z) ∈ Ioo l u}

/-- A radial sector with angles inside one revolution is preconnected,
including sectors of width greater than π. -/
theorem isPreconnected_raySector (o a : ℝ × ℝ) {r l u : ℝ}
    (lo : 0 ≤ l) (hi : u ≤ 2 * Real.pi) :
    IsPreconnected (raySector o a r l u) := by
  let A := rayAngle o a
  let F : ℝ × ℝ → ℝ × ℝ := fun v ↦
    o + Complex.equivRealProdCLM (circleMap 0 v.1 (A + v.2))
  have param (v : ℝ × ℝ) : ray o (F v) = circleMap 0 v.1 (A + v.2) := by
    apply Complex.ext <;> simp [F, ray] <;> rfl
  have radius {v : ℝ × ℝ} (hv : 0 ≤ v.1) : rayRadius o (F v) = v.1 := by
    rw [rayRadius, param, norm_circleMap_zero, abs_of_nonneg hv]
  have image : F '' (Ioo 0 r ×ˢ Ioo l u) = raySector o a r l u := by
    ext z
    constructor
    · rintro ⟨v, ⟨hr, ha⟩, rfl⟩
      have range := distance_range (Complex.arg_mem_Ioc (ray o a))
        (Complex.arg_mem_Ioc (ray o (F v)))
      change ccwDistance A (rayAngle o (F v)) ∈ Ico 0 (2 * Real.pi) at range
      have same := circleMap_ccw o (F v) A
      rw [param, radius hr.1.le] at same
      have eq := eq_of_circleMap_eq hr.1.ne'
        (show |A + ccwDistance A (rayAngle o (F v)) - (A + v.2)| < 2 * Real.pi from
          abs_lt.mpr ⟨by linarith [range.1, ha.2], by linarith [range.2, ha.1]⟩) same
      have angle := add_left_cancel eq
      exact ⟨(radius hr.1.le).symm ▸ hr, angle.symm ▸ ha⟩
    · rintro ⟨hr, ha⟩
      refine ⟨(rayRadius o z, ccwDistance A (rayAngle o z)), ⟨hr, ha⟩, ray_injective o ?_⟩
      rw [param]
      exact circleMap_ccw o z A
  rw [← image]
  have cont : Continuous F := by unfold F circleMap; fun_prop
  exact (isPreconnected_Ioo.prod isPreconnected_Ioo).image F cont.continuousOn

theorem ccwDistance_rayAngle_range (o a b : ℝ × ℝ) :
    ccwDistance (rayAngle o a) (rayAngle o b) ∈ Ico 0 (2 * Real.pi) :=
  distance_range (Complex.arg_mem_Ioc _) (Complex.arg_mem_Ioc _)

theorem ccwDistance_rayAngle_eq_zero {o a b : ℝ × ℝ} :
    ccwDistance (rayAngle o a) (rayAngle o b) = 0 ↔ rayAngle o a = rayAngle o b := by
  constructor
  · intro h
    by_contra ne
    exact (distance_pos (Complex.arg_mem_Ioc _) (Complex.arg_mem_Ioc _) ne).ne' h
  · intro h
    simp [h, ccwDistance]

/-- Recover the counterclockwise angular distance from its class modulo a
turn and the usual half-open interval of representatives. -/
theorem ccwDistance_rayAngle_eq_of_angle (o a z : ℝ × ℝ) {θ : ℝ}
    (bounds : θ ∈ Ico 0 (2 * Real.pi))
    (angle : (θ : Real.Angle) = (rayAngle o z : Real.Angle) - (rayAngle o a : Real.Angle)) :
    ccwDistance (rayAngle o a) (rayAngle o z) = θ := by
  let A := rayAngle o a
  let Z := rayAngle o z
  letI : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have cls : ((ccwDistance A Z : ℝ) : Real.Angle) = (Z : Real.Angle) - (A : Real.Angle) := by
    unfold ccwDistance
    split_ifs
    · exact Real.Angle.coe_sub _ _
    · rw [Real.Angle.coe_add, Real.Angle.coe_sub]
      rw [show ((2 * Real.pi : ℝ) : Real.Angle) = 0 from AddCircle.coe_period (2 * Real.pi), add_zero]
  exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0) (p := 2 * Real.pi)
    (by simpa using ccwDistance_rayAngle_range o a z) (by simpa using bounds)).mp
    (cls.trans angle.symm)

theorem ccwDistance_rayAngle_injective (o a : ℝ × ℝ) {b c : ℝ × ℝ}
    (h : ccwDistance (rayAngle o a) (rayAngle o b) =
      ccwDistance (rayAngle o a) (rayAngle o c)) : rayAngle o b = rayAngle o c := by
  have hb : rayAngle o b ∈ Ioc (-Real.pi) Real.pi := Complex.arg_mem_Ioc _
  have hc : rayAngle o c ∈ Ioc (-Real.pi) Real.pi := Complex.arg_mem_Ioc _
  unfold ccwDistance at h
  split_ifs at h <;> linarith [hb.1, hb.2, hc.1, hc.2]

theorem ccwDistance_rayAngle_swap {o a b z : ℝ × ℝ}
    (pos : 0 < ccwDistance (rayAngle o b) (rayAngle o z))
    (lt : ccwDistance (rayAngle o b) (rayAngle o z) < ccwDistance (rayAngle o b) (rayAngle o a)) :
    ccwDistance (rayAngle o a) (rayAngle o b) < ccwDistance (rayAngle o a) (rayAngle o z) := by
  have ha : rayAngle o a ∈ Ioc (-Real.pi) Real.pi := Complex.arg_mem_Ioc _
  have hb : rayAngle o b ∈ Ioc (-Real.pi) Real.pi := Complex.arg_mem_Ioc _
  have hz : rayAngle o z ∈ Ioc (-Real.pi) Real.pi := Complex.arg_mem_Ioc _
  unfold ccwDistance at *
  split_ifs at * <;> linarith [ha.1, ha.2, hb.1, hb.2, hz.1, hz.2]

/-- A point on the ray of `a` and no farther from `o` than `a` lies on the segment. -/
theorem mem_lineSegment_of_rayAngle {o a z : ℝ × ℝ} (hne : a ≠ o)
    (hang : rayAngle o z = rayAngle o a) (hr : rayRadius o z ≤ rayRadius o a) :
    z ∈ linePoint o a '' Icc 0 1 := by
  have positive : 0 < rayRadius o a := norm_pos_iff.mpr (ray_ne_zero hne)
  by_cases eq : z = o
  · subst z
    exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [linePoint]⟩
  let t := rayRadius o z / rayRadius o a
  have ht : 0 < t := div_pos (norm_pos_iff.mpr (ray_ne_zero eq)) positive
  refine ⟨t, ⟨ht.le, (div_le_one₀ positive).mpr hr⟩, ray_injective o ?_⟩
  apply Complex.ext_norm_arg_iff.mpr
  refine ⟨?_, (rayAngle_linePoint o a ht).trans hang.symm⟩
  change rayRadius o (linePoint o a t) = rayRadius o z
  rw [rayRadius_linePoint o a ht.le]
  exact div_mul_cancel₀ _ positive.ne'

private theorem distance_cmp {a b c : ℝ} (hb : b ∈ Ioc (-Real.pi) Real.pi)
    (hc : c ∈ Ioc (-Real.pi) Real.pi)
    (order : (a < b ∧ b < c) ∨ (a < b ∧ c < a) ∨ (b < c ∧ c < a)) :
    ccwDistance a b < ccwDistance a c := by
  rcases hb with ⟨hb₁, hb₂⟩
  rcases hc with ⟨hc₁, hc₂⟩
  rcases order with ⟨ab, bc⟩ | ⟨ab, ca⟩ | ⟨bc, ca⟩
  · simp only [ccwDistance, if_pos ab.le, if_pos (ab.trans bc).le]
    linarith
  · simp only [ccwDistance, if_pos ab.le, if_neg (not_le_of_gt ca)]
    linarith
  · simp only [ccwDistance, if_neg (not_le_of_gt ca), if_neg (not_le_of_gt (bc.trans ca))]
    linarith

private theorem sorted_key_lt {α : Type*} {l : List α} (nd : l.Nodup) {key : α → ℝ}
    (sorted : l.Sorted (fun a b ↦ key a ≤ key b)) (inj : Function.Injective key)
    {i j : ℕ} (hi : i < l.length) (hj : j < l.length) (lt : i < j) :
    key l[i] < key l[j] :=
  lt_of_le_of_ne (sorted.rel_get_of_lt (a := ⟨i, hi⟩) (b := ⟨j, hj⟩) lt)
    (fun eq ↦ (Nat.ne_of_lt lt) (nd.getElem_inj_iff.mp (inj eq)))

private theorem sorted_cycle_next {α : Type*} [DecidableEq α] {l : List α}
    (nd : l.Nodup) {key : α → ℝ}
    (sorted : l.Sorted (fun a b ↦ key a ≤ key b)) (inj : Function.Injective key)
    (range : ∀ a, key a ∈ Ioc (-Real.pi) Real.pi)
    {a b : α} (ha : a ∈ l) (hb : b ∈ l) (ne : a ≠ b) (next_ne : l.formPerm a ≠ b) :
    0 < ccwDistance (key a) (key (l.formPerm a)) ∧
      ccwDistance (key a) (key (l.formPerm a)) < ccwDistance (key a) (key b) := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
  have ij : i ≠ j := fun eq ↦ by subst j; exact ne rfl
  rw [List.formPerm_apply_getElem l nd i hi] at next_ne ⊢
  let k := (i + 1) % l.length
  have hk : k < l.length := Nat.mod_lt _ (by omega)
  change l[k] ≠ l[j] at next_ne
  have kj : k ≠ j := fun eq ↦ by subst j; exact next_ne rfl
  have ltKey {m n : ℕ} := @sorted_key_lt _ _ nd key sorted inj m n
  have order : (i < k ∧ k < j) ∨ (i < k ∧ j < i) ∨ (k < j ∧ j < i) := by
    by_cases h : i + 1 < l.length
    · have eq : k = i + 1 := Nat.mod_eq_of_lt h
      omega
    · have eq : i + 1 = l.length := by omega
      have zero : k = 0 := by simp [k, eq]
      omega
  have diff : i ≠ k := by omega
  exact ⟨distance_pos (range _) (range _)
      (fun eq ↦ diff (nd.getElem_inj_iff.mp (inj eq))),
    distance_cmp (range _) (range _) (order.elim
      (fun h ↦ Or.inl ⟨ltKey hi hk h.1, ltKey hk hj h.2⟩)
      (fun h ↦ h.elim
        (fun h ↦ Or.inr (Or.inl ⟨ltKey hi hk h.1, ltKey hj hi h.2⟩))
        (fun h ↦ Or.inr (Or.inr ⟨ltKey hk hj h.1, ltKey hj hi h.2⟩))))⟩

private theorem formPerm_pow_getElem {α : Type*} [DecidableEq α] (l : List α)
    (nd : l.Nodup) (i : ℕ) (hi : i < l.length) (n : ℕ) :
    (l.formPerm ^ n) l[i] = l[(i + n) % l.length]'(Nat.mod_lt _ (by omega)) := by
  induction n with
  | zero => simp [Nat.mod_eq_of_lt hi]
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, List.formPerm_apply_getElem l nd]
    simp [Nat.mod_add_mod, Nat.add_assoc]

private theorem sorted_cycle_earlier {α : Type*} [DecidableEq α] {l : List α}
    (nd : l.Nodup) {key : α → ℝ} (sorted : l.Sorted (fun a b ↦ key a ≤ key b))
    (inj : Function.Injective key) (range : ∀ a, key a ∈ Ioc (-Real.pi) Real.pi)
    (i : ℕ) (hi : i < l.length) {m n : ℕ} (positive : 0 < m) (earlier : m < n)
    (beforeWrap : n < l.length) :
    (l.formPerm ^ m) l[i] ≠ l[i] ∧
      ccwDistance (key l[i]) (key ((l.formPerm ^ m) l[i])) <
        ccwDistance (key l[i]) (key ((l.formPerm ^ n) l[i])) := by
  rw [formPerm_pow_getElem l nd i hi, formPerm_pow_getElem l nd i hi]
  let j := (i + m) % l.length
  let k := (i + n) % l.length
  have hj : j < l.length := Nat.mod_lt _ (by omega)
  have hk : k < l.length := Nat.mod_lt _ (by omega)
  change l[j] ≠ l[i] ∧ ccwDistance (key l[i]) (key l[j]) < ccwDistance (key l[i]) (key l[k])
  have index (t : ℕ) (ht : t < l.length) :
      (i + t) % l.length = if i + t < l.length then i + t else i + t - l.length := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have order : (i < j ∧ j < k) ∨ (i < j ∧ k < i) ∨ (j < k ∧ k < i) := by
    have jm := index m (earlier.trans beforeWrap)
    have kn := index n beforeWrap
    change j = _ at jm
    change k = _ at kn
    split_ifs at jm kn <;> omega
  have ltKey {m n : ℕ} := @sorted_key_lt _ _ nd key sorted inj m n
  exact ⟨fun eq ↦ (show j ≠ i by omega) (nd.getElem_inj_iff.mp eq),
    distance_cmp (range _) (range _) (order.elim
      (fun h ↦ Or.inl ⟨ltKey hi hj h.1, ltKey hj hk h.2⟩)
      (fun h ↦ h.elim
        (fun h ↦ Or.inr (Or.inl ⟨ltKey hi hj h.1, ltKey hk hi h.2⟩))
        (fun h ↦ Or.inr (Or.inr ⟨ltKey hj hk h.1, ltKey hk hi h.2⟩))))⟩

private theorem same_angle_parameter {o p w : ℝ × ℝ} (hp : p ≠ o) (hw : w ≠ o)
    (same : rayAngle o p = rayAngle o w) :
    ∃ t > 0, w = linePoint o p t := by
  have pn := norm_pos_iff.mpr (ray_ne_zero hp)
  have wn := norm_pos_iff.mpr (ray_ne_zero hw)
  refine ⟨‖ray o w‖ / ‖ray o p‖, div_pos wn pn, Prod.ext ?_ ?_⟩
  · have ep := Complex.norm_mul_cos_arg (ray o p)
    have ew := Complex.norm_mul_cos_arg (ray o w)
    change (ray o p).arg = (ray o w).arg at same
    rw [← same] at ew
    change ‖ray o p‖ * Real.cos (ray o p).arg = p.1 - o.1 at ep
    change ‖ray o w‖ * Real.cos (ray o p).arg = w.1 - o.1 at ew
    simp only [linePoint]
    field_simp [pn.ne']
    linear_combination ‖ray o w‖ * ep - ‖ray o p‖ * ew
  · have ep := Complex.norm_mul_sin_arg (ray o p)
    have ew := Complex.norm_mul_sin_arg (ray o w)
    change (ray o p).arg = (ray o w).arg at same
    rw [← same] at ew
    change ‖ray o p‖ * Real.sin (ray o p).arg = p.2 - o.2 at ep
    change ‖ray o w‖ * Real.sin (ray o p).arg = w.2 - o.2 at ew
    simp only [linePoint]
    field_simp [pn.ne']
    linear_combination ‖ray o w‖ * ep - ‖ray o p‖ * ew

variable {V : Type*} {G : SimpleGraph V}

private theorem rayAngle_injective {point : V → ℝ × ℝ} (inj : Function.Injective point)
    (intersection : EdgeIntersection G point) (v : V) :
    Function.Injective fun a : G.neighborSet v ↦ rayAngle (point v) (point a) := by
  intro a b eq
  by_contra ne
  obtain ⟨t, pos, hw⟩ := same_angle_parameter
    (fun h ↦ a.property.ne (inj h).symm) (fun h ↦ b.property.ne (inj h).symm) eq
  exact (not_lt_of_ge pos.le) (spoke_parameter_neg inj intersection a.property b.property
    (fun h ↦ ne (Subtype.ext h.symm)) hw)

private noncomputable def raysInOrder {α : Type*} [Fintype α] (key : α → ℝ)
    (inj : Function.Injective key) :
    {l : List α // l.Nodup ∧ (∀ a, a ∈ l) ∧ l.Sorted (fun a b ↦ key a ≤ key b)} := by
  let r (a b : α) := key a ≤ key b
  letI : IsTrans α r := ⟨fun _ _ _ ↦ le_trans⟩
  letI : IsAntisymm α r := ⟨fun _ _ ab ba ↦ inj (le_antisymm ab ba)⟩
  letI : IsTotal α r := ⟨fun a b ↦ le_total (key a) (key b)⟩
  exact ⟨Finset.univ.sort r, Finset.sort_nodup _ _,
    fun a ↦ (Finset.mem_sort r).mpr (Finset.mem_univ a), Finset.sort_sorted _ _⟩

/-- Cyclic successor in the order of distinct real angle labels. -/
noncomputable def rotationOfAngles {α : Type*} [Fintype α] (key : α → ℝ)
    (inj : Function.Injective key) : Equiv.Perm α :=
  (raysInOrder key inj).val.formPerm

/-- The cyclic permutation obtained by sorting the neighbors by polar angle,
then sending the final neighbor back to the first. -/
noncomputable def polarRotation {point : V → ℝ × ℝ} (inj : Function.Injective point)
    (intersection : EdgeIntersection G point) [∀ v, Fintype (G.neighborSet v)]
    (v : V) : Equiv.Perm (G.neighborSet v) :=
  rotationOfAngles _ (rayAngle_injective inj intersection v)

/-- If a distinct ray is not the successor, the successor lies strictly
between the two rays in counterclockwise angular distance. -/
theorem rotationOfAngles_next {α : Type*} [Fintype α] {key : α → ℝ}
    (inj : Function.Injective key) (range : ∀ a, key a ∈ Ioc (-Real.pi) Real.pi)
    {a b : α} (ne : a ≠ b) (notNext : rotationOfAngles key inj a ≠ b) :
    0 < ccwDistance (key a) (key (rotationOfAngles key inj a)) ∧
      ccwDistance (key a) (key (rotationOfAngles key inj a)) < ccwDistance (key a) (key b) := by
  let l := raysInOrder key inj
  exact sorted_cycle_next l.property.1 l.property.2.2 inj range
    (l.property.2.1 a) (l.property.2.1 b) ne notNext

/-- Every ray other than the source and its successor has strictly greater
counterclockwise angular distance than the successor. -/
theorem polarRotation_next {point : V → ℝ × ℝ} (inj : Function.Injective point)
    (intersection : EdgeIntersection G point) [∀ v, Fintype (G.neighborSet v)]
    (v : V) (a b : G.neighborSet v) (ne : a ≠ b)
    (notNext : polarRotation inj intersection v a ≠ b) :
    let key := fun w : G.neighborSet v ↦ rayAngle (point v) (point w)
    0 < ccwDistance (key a) (key (polarRotation inj intersection v a)) ∧
      ccwDistance (key a) (key (polarRotation inj intersection v a)) <
        ccwDistance (key a) (key b) :=
  rotationOfAngles_next (rayAngle_injective inj intersection v)
    (fun _ ↦ Complex.arg_mem_Ioc _) ne notNext

private theorem rotationOfAngles_min {α : Type*} [Fintype α] {key : α → ℝ}
    (inj : Function.Injective key) (range : ∀ a, key a ∈ Ioc (-Real.pi) Real.pi)
    {a b : α} (ne : a ≠ b) :
    0 < ccwDistance (key a) (key (rotationOfAngles key inj a)) ∧
      ccwDistance (key a) (key (rotationOfAngles key inj a)) ≤ ccwDistance (key a) (key b) := by
  by_cases same : rotationOfAngles key inj a = b
  · rw [same]
    exact ⟨distance_pos (range _) (range _) (fun eq ↦ ne (inj eq)), le_rfl⟩
  · obtain ⟨pos, lt⟩ := rotationOfAngles_next inj range ne same
    exact ⟨pos, lt.le⟩

/-- At a vertex with another neighbor the successor minimizes the strictly
positive counterclockwise angular distance, including for opposite rays. -/
theorem polarRotation_min {point : V → ℝ × ℝ} (inj : Function.Injective point)
    (intersection : EdgeIntersection G point) [∀ v, Fintype (G.neighborSet v)]
    (v : V) (a b : G.neighborSet v) (ne : a ≠ b) :
    let key := fun w : G.neighborSet v ↦ rayAngle (point v) (point w)
    0 < ccwDistance (key a) (key (polarRotation inj intersection v a)) ∧
      ccwDistance (key a) (key (polarRotation inj intersection v a)) ≤
        ccwDistance (key a) (key b) :=
  rotationOfAngles_min (rayAngle_injective inj intersection v)
    (fun _ ↦ Complex.arg_mem_Ioc _) ne

private theorem rotationOfAngles_first_return {α : Type*} [Fintype α] {key : α → ℝ}
    (inj : Function.Injective key) (range : ∀ a, key a ∈ Ioc (-Real.pi) Real.pi)
    (retain : α → Prop) {a b : α}
    (ne : a ≠ b) (target : retain b) (minimal : ∀ c, retain c → c ≠ a →
      ccwDistance (key a) (key b) ≤ ccwDistance (key a) (key c)) :
    ∃ n > 0, (rotationOfAngles key inj ^ n) a = b ∧
      retain ((rotationOfAngles key inj ^ n) a) ∧
      ∀ m, 0 < m → m < n → ¬ retain ((rotationOfAngles key inj ^ m) a) := by
  let list := raysInOrder key inj
  let l := list.val
  have nd := list.property.1
  have sorted := list.property.2.2
  have ha : a ∈ l := list.property.2.1 a
  have hb : b ∈ l := list.property.2.1 b
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
  have ij : i ≠ j := fun eq ↦ by subst j; exact ne rfl
  let n := if i < j then j - i else l.length - i + j
  have hn : 0 < n ∧ n < l.length := by dsimp [n]; split_ifs <;> omega
  have ind : (i + n) % l.length = j := by
    dsimp [n]
    split_ifs with h
    · rw [show i + (j - i) = j by omega, Nat.mod_eq_of_lt hj]
    · rw [show i + (l.length - i + j) = l.length + j by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt hj]
  have perm : (l.formPerm ^ n) l[i] = l[j] := by
    rw [formPerm_pow_getElem l nd i hi]
    simp only [ind]
  refine ⟨n, hn.1, perm, perm.symm ▸ target, ?_⟩
  intro m mpos mn retained
  have h := sorted_cycle_earlier nd sorted inj range i hi mpos mn hn.2
  rw [perm] at h
  exact (not_lt_of_ge (minimal _ retained h.1)) h.2

/-- The nearest distinct retained ray is the first retained ray encountered
while following the full rotation. -/
theorem polarRotation_first_return {point : V → ℝ × ℝ} (inj : Function.Injective point)
    (intersection : EdgeIntersection G point) [∀ v, Fintype (G.neighborSet v)]
    (v : V) (retain : G.neighborSet v → Prop) {a b : G.neighborSet v}
    (ne : a ≠ b) (target : retain b) (minimal : ∀ c, retain c → c ≠ a →
      ccwDistance (rayAngle (point v) (point a)) (rayAngle (point v) (point b)) ≤
        ccwDistance (rayAngle (point v) (point a)) (rayAngle (point v) (point c))) :
    ∃ n > 0, (polarRotation inj intersection v ^ n) a = b ∧
      retain ((polarRotation inj intersection v ^ n) a) ∧
      ∀ m, 0 < m → m < n → ¬ retain ((polarRotation inj intersection v ^ m) a) :=
  rotationOfAngles_first_return (rayAngle_injective inj intersection v)
    (fun _ ↦ Complex.arg_mem_Ioc _) retain ne target minimal

/-- The first positive return to a ray takes exactly one full turn. -/
theorem rotationOfAngles_period {α : Type*} [Fintype α] {key : α → ℝ}
    (inj : Function.Injective key) (a : α) :
    (rotationOfAngles key inj ^ Fintype.card α) a = a ∧
      ∀ m, 0 < m → m < Fintype.card α → (rotationOfAngles key inj ^ m) a ≠ a := by
  let list := raysInOrder key inj
  let l := list.val
  have length : l.length = Fintype.card α := by simp [l, list, raysInOrder]
  rw [← length]
  have nd := list.property.1
  have ha : a ∈ l := list.property.2.1 a
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  constructor
  · change (l.formPerm ^ l.length) l[i] = l[i]
    rw [formPerm_pow_getElem l nd i hi]
    simp [Nat.mod_eq_of_lt hi]
  · intro m pos hm eq
    change (l.formPerm ^ m) l[i] = l[i] at eq
    rw [formPerm_pow_getElem l nd i hi] at eq
    have ind := nd.getElem_inj_iff.mp eq
    by_cases h : i + m < l.length
    · rw [Nat.mod_eq_of_lt h] at ind
      omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at ind
      omega

private theorem rotationOfAngles_return_to_self {α : Type*} [Fintype α] {key : α → ℝ}
    (inj : Function.Injective key) (a : α) :
    ∃ n > 0, (rotationOfAngles key inj ^ n) a = a ∧
      ∀ m, 0 < m → m < n → (rotationOfAngles key inj ^ m) a ≠ a := by
  letI : Nonempty α := ⟨a⟩
  exact ⟨Fintype.card α, Fintype.card_pos, rotationOfAngles_period inj a⟩

/-- The open counterclockwise sector ending at the `k`-th successor contains
exactly successors numbered strictly between zero and `k`. -/
theorem rotationOfAngles_sector_steps {α : Type*} [Fintype α] {key : α → ℝ}
    (inj : Function.Injective key) (range : ∀ a, key a ∈ Ioc (-Real.pi) Real.pi)
    (a b : α) {k : ℕ} (hk : k < Fintype.card α) :
    (0 < ccwDistance (key a) (key b) ∧
      ccwDistance (key a) (key b) < ccwDistance (key a) (key ((rotationOfAngles key inj ^ k) a))) ↔
      ∃ n, 0 < n ∧ n < k ∧ (rotationOfAngles key inj ^ n) a = b := by
  let L := raysInOrder key inj
  let l := L.val
  have length : l.length = Fintype.card α := by simp [l, L, raysInOrder]
  have ha : a ∈ l := L.property.2.1 a
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  have increasing {m n : ℕ} (pos : 0 < m) (lt : m < n) (before : n < l.length) :=
    (sorted_cycle_earlier L.property.1 L.property.2.2 inj range i hi pos lt before).2
  have hits : ∃ n < l.length, (l.formPerm ^ n) l[i] = b := by
    have hb : b ∈ l := L.property.2.1 b
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
    let n := if i ≤ j then j - i else l.length - i + j
    have lt : n < l.length := by dsimp [n]; split_ifs <;> omega
    have ind : (i + n) % l.length = j := by
      dsimp [n]
      split_ifs
      · rw [show i + (j - i) = j by omega, Nat.mod_eq_of_lt hj]
      · rw [show i + (l.length - i + j) = l.length + j by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt hj]
    exact ⟨n, lt, by rw [formPerm_pow_getElem l L.property.1 i hi]; simp only [ind]⟩
  rw [← length] at hk
  change (_ ∧ ccwDistance (key l[i]) (key b) <
    ccwDistance (key l[i]) (key ((l.formPerm ^ k) l[i]))) ↔
    ∃ n, 0 < n ∧ n < k ∧ (l.formPerm ^ n) l[i] = b
  constructor
  · intro ⟨positive, below⟩
    obtain ⟨n, hn, rfl⟩ := hits
    have pos : 0 < n := by
      by_contra! h
      have nz : n = 0 := by omega
      simp [nz, ccwDistance] at positive
    refine ⟨n, pos, ?_, rfl⟩
    rcases lt_trichotomy n k with lt | eq | gt
    · exact lt
    · exact (below.ne (by rw [eq])).elim
    · have kpos : 0 < k := by
        by_contra! h
        have kz : k = 0 := by omega
        have hneg : ccwDistance (key l[i]) (key ((l.formPerm ^ n) l[i])) < 0 := by
          simpa [kz, ccwDistance] using below
        exact (not_lt_of_ge positive.le) hneg
      exact ((increasing kpos gt hn).not_gt below).elim
  · rintro ⟨n, pos, lt, rfl⟩
    obtain ⟨distinct, order⟩ :=
      sorted_cycle_earlier L.property.1 L.property.2.2 inj range i hi pos lt hk
    exact ⟨distance_pos (range _) (range _) (fun eq ↦ distinct (inj eq).symm), order⟩

/-- Passing to an injectively included set of rays restricts the angular
rotation by taking the first return to the included set. -/
theorem rotationOfAngles_restrict {α β : Type*} [Fintype α] [Fintype β] {key : α → ℝ}
    (inj : Function.Injective key) (range : ∀ a, key a ∈ Ioc (-Real.pi) Real.pi)
    (lift : β ↪ α) (a : β) :
    let small := rotationOfAngles (key ∘ lift) (inj.comp lift.injective)
    ∃ n > 0, (rotationOfAngles key inj ^ n) (lift a) = lift (small a) ∧
      ∀ m, 0 < m → m < n → (rotationOfAngles key inj ^ m) (lift a) ∉ Set.range lift := by
  let small := rotationOfAngles (key ∘ lift) (inj.comp lift.injective)
  by_cases other : ∃ b : β, a ≠ b
  swap
  · push Not at other
    obtain ⟨n, hn, hit, earlier⟩ := rotationOfAngles_return_to_self inj (lift a)
    refine ⟨n, hn, hit.trans (congrArg lift (other (small a))), ?_⟩
    rintro m mp mn ⟨c, hc⟩
    exact earlier m mp mn (hc.symm.trans (congrArg lift (other c).symm))
  obtain ⟨b, ab⟩ := other
  have ne : lift a ≠ lift (small a) := by
    intro eq
    have h := (rotationOfAngles_min (inj.comp lift.injective) (fun a ↦ range (lift a)) ab).1
    change 0 < ccwDistance (key (lift a)) (key (lift (small a))) at h
    simp [← eq, ccwDistance] at h
  have minimal (c : α) (retained : c ∈ Set.range lift) (different : c ≠ lift a) :
      ccwDistance (key (lift a)) (key (lift (small a))) ≤ ccwDistance (key (lift a)) (key c) := by
    obtain ⟨d, rfl⟩ := retained
    have hne : a ≠ d := fun eq ↦ different (congrArg lift eq.symm)
    exact (rotationOfAngles_min (inj.comp lift.injective) (fun a ↦ range (lift a)) hne).2
  obtain ⟨n, hn, hit, _, earlier⟩ :=
    rotationOfAngles_first_return inj range (· ∈ Set.range lift) ne ⟨small a, rfl⟩ minimal
  exact ⟨n, hn, hit, earlier⟩

/-- An injective, noncrossing drawing has a geometric rotation at every vertex. -/
noncomputable def straightLineRotationOfPoints {point : V → ℝ × ℝ}
    (inj : Function.Injective point) (intersection : EdgeIntersection G point)
    [∀ v, Fintype (G.neighborSet v)] :
    StraightLineRotation G (polarRotation inj intersection) where
  point := point
  injective := inj
  intersection := intersection
  noFixed v a b ne eq := by
    have h := (polarRotation_min inj intersection v a b ne).1
    rw [eq] at h
    simp [ccwDistance] at h
  angular v a b noncollinear notNext := by
    have neq : a ≠ b := by
      intro eq
      subst b
      exact noncollinear (by unfold turn; ring)
    have away (w : G.neighborSet v) : point w ≠ point v :=
      fun eq ↦ w.property.ne (inj eq).symm
    exact (inCCWSector_iff_distance (away a) (away b) (away _) noncollinear).mpr
      (polarRotation_next inj intersection v a b neq notNext)

private theorem distance_pi_of_turn_zero {o a b : ℝ × ℝ}
    (ha : a ≠ o) (hb : b ≠ o) (ne : rayAngle o a ≠ rayAngle o b)
    (zero : turn o a b = 0) : ccwDistance (rayAngle o a) (rayAngle o b) = Real.pi := by
  let A := rayAngle o a
  let B := rayAngle o b
  let t := ccwDistance A B
  have range : t ∈ Ico 0 (2 * Real.pi) :=
    distance_range (Complex.arg_mem_Ioc _) (Complex.arg_mem_Ioc _)
  have tp : 0 < t := distance_pos (Complex.arg_mem_Ioc _) (Complex.arg_mem_Ioc _) ne
  have sine : Real.sin t = 0 := by
    have step : Real.sin t = Real.sin (B - A) := by
      simpa [ccwDistance] using sin_distance_diff A B A
    rw [step]
    rw [turn_eq_sin] at zero
    exact (mul_eq_zero.mp zero).resolve_left (mul_pos (norm_pos_iff.mpr (ray_ne_zero ha))
      (norm_pos_iff.mpr (ray_ne_zero hb))).ne'
  apply le_antisymm
  · by_contra! gt
    have h := Real.sin_pos_of_pos_of_lt_pi (x := t - Real.pi)
      (by linarith) (by linarith [range.2])
    rw [Real.sin_sub_pi, sine, neg_zero] at h
    exact (lt_irrefl 0) h
  · by_contra! lt
    exact (Real.sin_pos_of_pos_of_lt_pi tp lt).ne' sine

private theorem distance_from_opposite {d a b : ℝ}
    (opposite : ccwDistance a b = Real.pi) (far : Real.pi < ccwDistance d b)
    (range : ccwDistance d b < 2 * Real.pi) (range' : ccwDistance d a < 2 * Real.pi) :
    ccwDistance d a = ccwDistance d b - Real.pi := by
  unfold ccwDistance at *
  split_ifs at * <;> linarith [Real.pi_pos]

/-- The angular and no-fixed-ray conditions determine the polar permutation. -/
theorem StraightLineRotation.eq_polarRotation
    {rot : ∀ v, Equiv.Perm (G.neighborSet v)} (D : StraightLineRotation G rot)
    [∀ v, Fintype (G.neighborSet v)] (v : V) :
    rot v = polarRotation D.injective D.intersection v := by
  let r := rot v
  let s := polarRotation D.injective D.intersection v
  let key (a : G.neighborSet v) := rayAngle (D.point v) (D.point a)
  have key_inj : Function.Injective key := rayAngle_injective D.injective D.intersection v
  have away (a : G.neighborSet v) : D.point a ≠ D.point v :=
    fun eq ↦ a.property.ne (D.injective eq).symm
  have skip {a b : G.neighborSet v} (ab : a ≠ b) (different : r a ≠ s a) :
      ccwDistance (key a) (key (s a)) = Real.pi := by
    have pos := (polarRotation_min D.injective D.intersection v a b ab).1
    have distinct : a ≠ s a := by
      intro eq
      change 0 < ccwDistance (key a) (key (s a)) at pos
      simp [← eq, ccwDistance] at pos
    apply distance_pi_of_turn_zero (away _) (away _) (fun eq ↦ distinct (key_inj eq))
    by_contra noncoll
    have h := (inCCWSector_iff_distance (away a) (away (s a)) (away (r a)) noncoll).mp
      (D.angular v a (s a) noncoll different)
    have minimal := (polarRotation_min D.injective D.intersection v a (r a)
      (Ne.symm (D.noFixed v a b ab))).2
    exact (not_lt_of_ge minimal) h.2
  apply Equiv.ext
  intro a
  change r a = s a
  by_contra different
  let b := s a
  have ab : a ≠ b := by
    intro eq
    have ra : r a ≠ a := fun same ↦ different (same.trans eq)
    have h := (polarRotation_min D.injective D.intersection v a (r a) ra.symm).1
    change 0 < ccwDistance (key a) (key b) at h
    simp [← eq, ccwDistance] at h
  have opp : ccwDistance (key a) (key b) = Real.pi := skip ab different
  let d := r.symm b
  have rd : r d = b := r.apply_symm_apply b
  have da : d ≠ a := fun eq ↦ different (by simpa only [eq] using rd)
  have db : d ≠ b := fun eq ↦ D.noFixed v d a da (rd.trans eq.symm)
  have ds : r d ≠ s d := fun eq ↦ da (s.injective (eq.symm.trans rd))
  have opp' : ccwDistance (key d) (key (s d)) = Real.pi := skip da ds
  have far := (polarRotation_next D.injective D.intersection v d b db
    (fun h ↦ ds (rd.trans h.symm))).2
  change ccwDistance (key d) (key (s d)) < ccwDistance (key d) (key b) at far
  rw [opp'] at far
  have range : ccwDistance (key d) (key b) < 2 * Real.pi :=
    (distance_range (Complex.arg_mem_Ioc _) (Complex.arg_mem_Ioc _)).2
  have range' : ccwDistance (key d) (key a) < 2 * Real.pi :=
    (distance_range (Complex.arg_mem_Ioc _) (Complex.arg_mem_Ioc _)).2
  have dist := distance_from_opposite opp far range range'
  have minimal := (polarRotation_min D.injective D.intersection v d a da).2
  change ccwDistance (key d) (key (s d)) ≤ ccwDistance (key d) (key a) at minimal
  rw [opp', dist] at minimal
  linarith

private def liftNeighbor {U : Set V} {v : U} (w : (G.induce U).neighborSet v) :
    G.neighborSet v.val := ⟨w.val.val, w.property⟩

private theorem liftNeighbor_injective {U : Set V} (v : U) :
    Function.Injective (liftNeighbor (G := G) (v := v)) := fun _ _ eq ↦
  Subtype.ext (Subtype.ext (congrArg (fun w : G.neighborSet v.val ↦ w.val) eq))

/-- Inclusion of the neighbor set of an induced subgraph into the full neighbor set. -/
def inducedNeighbor {U : Set V} (v : U) :
    (G.induce U).neighborSet v ↪ G.neighborSet v.val :=
  ⟨liftNeighbor, liftNeighbor_injective v⟩

/-- Reading the full rotation and skipping all rays outside an induced piece
recovers the rotation at every vertex of the piece. -/
def RotationRestrictsTo (rot : ∀ v, Equiv.Perm (G.neighborSet v)) {U : Set V}
    (small : ∀ v, Equiv.Perm ((G.induce U).neighborSet v)) : Prop :=
  ∀ (v : U) (a : (G.induce U).neighborSet v),
    ∃ n > 0, (rot v.val ^ n) (liftNeighbor a) = liftNeighbor (small v a) ∧
      ∀ m, 0 < m → m < n → ((rot v.val ^ m) (liftNeighbor a)).val ∉ U

/-- Deleting neighbors restricts a rotation read from local angular labels. -/
theorem rotationOfNeighborAngles_restrict [∀ v, Fintype (G.neighborSet v)] {U : Set V}
    [∀ v, Fintype ((G.induce U).neighborSet v)] (key : ∀ v, G.neighborSet v → ℝ)
    (inj : ∀ v, Function.Injective (key v)) (range : ∀ v a, key v a ∈ Ioc (-Real.pi) Real.pi) :
    RotationRestrictsTo (U := U) (fun v ↦ rotationOfAngles (key v) (inj v))
      (fun v ↦ rotationOfAngles (key v.val ∘ inducedNeighbor v)
        ((inj v.val).comp (inducedNeighbor v).injective)) := by
  intro v a
  obtain ⟨n, hn, hit, earlier⟩ :=
    rotationOfAngles_restrict (inj v.val) (range v.val) (inducedNeighbor v) a
  refine ⟨n, hn, hit, ?_⟩
  intro m mp mn mem
  let c := (rotationOfAngles (key v.val) (inj v.val) ^ m) (liftNeighbor a)
  exact earlier m mp mn ⟨⟨⟨c.val, mem⟩, c.property⟩, rfl⟩

/-- In an induced piece with unchanged coordinates, its successor is the
first ray of that piece encountered by following the full polar rotation. -/
theorem StraightLineRotation.successor_first_return {point : V → ℝ × ℝ}
    (inj : Function.Injective point) (intersection : EdgeIntersection G point)
    [∀ v, Fintype (G.neighborSet v)] {U : Set V}
    [∀ v, Fintype ((G.induce U).neighborSet v)]
    {rot : ∀ v, Equiv.Perm ((G.induce U).neighborSet v)}
    (piece : StraightLineRotation (G.induce U) rot)
    (agree : ∀ w : U, point w.val = piece.point w) :
    RotationRestrictsTo (polarRotation inj intersection) rot := by
  intro v a
  let lift := liftNeighbor (G := G) (v := v)
  by_cases other : ∃ b : (G.induce U).neighborSet v, a ≠ b
  swap
  · push Not at other
    obtain ⟨n, hn, hit, earlier⟩ :=
      rotationOfAngles_return_to_self (rayAngle_injective inj intersection v.val) (lift a)
    refine ⟨n, hn, hit.trans (congrArg lift (other (rot v a))), ?_⟩
    intro m mp mn member
    let c := (polarRotation inj intersection v.val ^ m) (lift a)
    let ci : (G.induce U).neighborSet v := ⟨⟨c.val, member⟩, c.property⟩
    exact earlier m mp mn (congrArg lift (other ci).symm)
  obtain ⟨b, ab⟩ := other
  have ne : lift a ≠ lift (rot v a) :=
    fun eq ↦ piece.noFixed v a b ab (liftNeighbor_injective v eq).symm
  have minimal (c : G.neighborSet v.val) (hc : c.val ∈ U) (different : c ≠ lift a) :
      ccwDistance (rayAngle (point v.val) (point (lift a).val))
        (rayAngle (point v.val) (point (lift (rot v a)).val)) ≤
      ccwDistance (rayAngle (point v.val) (point (lift a).val))
        (rayAngle (point v.val) (point c.val)) := by
    let ci : (G.induce U).neighborSet v := ⟨⟨c.val, hc⟩, c.property⟩
    have hne : a ≠ ci := fun eq ↦ different (congrArg lift eq.symm)
    change ccwDistance (rayAngle (point v.val) (point a.val.val))
      (rayAngle (point v.val) (point (rot v a).val.val)) ≤
      ccwDistance (rayAngle (point v.val) (point a.val.val))
        (rayAngle (point v.val) (point ci.val.val))
    simp only [agree, piece.eq_polarRotation v]
    exact (polarRotation_min piece.injective piece.intersection v a ci hne).2
  obtain ⟨n, hn, hit, _, earlier⟩ :=
    polarRotation_first_return inj intersection v.val (fun w ↦ w.val ∈ U)
      ne (rot v a).val.property minimal
  exact ⟨n, hn, hit, earlier⟩

/-- Glue the coordinates of the two drawings and construct the full cyclic
rotation from their polar angles. Restricting it to either piece recovers
that piece's input rotation. -/
theorem exists_glued_triangle_rotation [∀ v, Fintype (G.neighborSet v)]
    {O I : Set V} {outerRot : ∀ v, Equiv.Perm ((G.induce O).neighborSet v)}
    {innerRot : ∀ v, Equiv.Perm ((G.induce I).neighborSet v)}
    (outer : StraightLineRotation (G.induce O) outerRot)
    (inner : StraightLineRotation (G.induce I) innerRot)
    {x p q : V} (xp : G.Adj x p) (xq : G.Adj x q) (pq : G.Adj p q)
    (boundary : ∀ v, v ∈ O ∧ v ∈ I ↔ v = x ∨ v = p ∨ v = q)
    (cover : ∀ v, v ∈ O ∨ v ∈ I)
    (edges : ∀ ⦃u v⦄, G.Adj u v → (u ∈ O ∧ v ∈ O) ∨ (u ∈ I ∧ v ∈ I)) :
    let ox : O := ⟨x, ((boundary x).mpr (Or.inl rfl)).1⟩
    let op : O := ⟨p, ((boundary p).mpr (Or.inr (Or.inl rfl))).1⟩
    let oq : O := ⟨q, ((boundary q).mpr (Or.inr (Or.inr rfl))).1⟩
    let ix : I := ⟨x, ((boundary x).mpr (Or.inl rfl)).2⟩
    let ip : I := ⟨p, ((boundary p).mpr (Or.inr (Or.inl rfl))).2⟩
    let iq : I := ⟨q, ((boundary q).mpr (Or.inr (Or.inr rfl))).2⟩
    0 < turn (outer.point ox) (outer.point op) (outer.point oq) →
    0 < turn (inner.point ix) (inner.point ip) (inner.point iq) →
    (∀ w : I, OffTriangle x p q w.val →
      Inside (inner.point ix) (inner.point ip) (inner.point iq) (inner.point w)) →
    (∀ w : O, ¬ Inside (outer.point ox) (outer.point op) (outer.point oq) (outer.point w)) →
    (∀ ⦃u v : O⦄, (G.induce O).Adj u v → ∀ t ∈ Icc (0 : ℝ) 1,
      ¬ Inside (outer.point ox) (outer.point op) (outer.point oq)
        (linePoint (outer.point u) (outer.point v) t)) →
    ∃ (F : StraightLineRotation (G.induce I) innerRot)
      (rot : ∀ v, Equiv.Perm (G.neighborSet v)) (D : StraightLineRotation G rot),
      (∀ w : O, D.point w.val = outer.point w) ∧ (∀ w : I, D.point w.val = F.point w) ∧
      (∀ w : I, OffTriangle x p q w.val →
        Inside (outer.point ox) (outer.point op) (outer.point oq) (F.point w)) ∧
      rot = polarRotation D.injective D.intersection ∧
      RotationRestrictsTo rot outerRot ∧ RotationRestrictsTo rot innerRot := by
  dsimp only
  intro opos ipos inside outside noEdges
  obtain ⟨F, _, out, inn, aligned, inj, intersection⟩ :=
    exists_glued_triangle_drawing outer inner xp xq pq boundary cover
      @edges opos ipos inside outside @noEdges
  letI outerFinite (v : O) : Fintype ((G.induce O).neighborSet v) :=
    Fintype.ofInjective _ (liftNeighbor_injective v)
  letI innerFinite (v : I) : Fintype ((G.induce I).neighborSet v) :=
    Fintype.ofInjective _ (liftNeighbor_injective v)
  exact ⟨F, polarRotation inj intersection, straightLineRotationOfPoints inj intersection,
    out, inn, aligned, rfl, outer.successor_first_return inj intersection out,
    F.successor_first_return inj intersection inn⟩

end Erdos64.PlanarSixHub
