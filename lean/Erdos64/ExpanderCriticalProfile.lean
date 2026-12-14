import Erdos64.ExpanderProfileMixing
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace Erdos64.ExpanderExactCycles

open Finset Filter Topology
open scoped Classical

/-- Time allotted to reach the next dyadic squared-mass level when every
step in the current level loses at least `drop j`. -/
noncomputable def dyadicWarmTime (drop : ℕ → ℝ) : ℕ → ℕ
  | 0 => 0
  | j+1 => dyadicWarmTime drop j + ⌈((1/2 : ℝ)^j)/(drop j)⌉₊ + 1

/-- A nonincreasing sequence with the prescribed dissipation reaches each
dyadic level by the allotted time, unless it has already reached the floor. -/
theorem mass_le_dyadic_at_warm_time {mass : ℕ → ℝ} (anti : Antitone mass)
    (initial : mass 0 ≤ 1) {floor : ℝ}
    {drop : ℕ → ℝ} (positive : ∀ j, 0 < drop j)
    (step : ∀ j t, floor < mass t → (1/2:ℝ)^(j+1) < mass t →
      mass t ≤ (1/2:ℝ)^j → drop j ≤ mass t-mass (t+1)) :
    ∀ j, mass (dyadicWarmTime drop j) ≤ max floor ((1/2:ℝ)^j) := by
  intro j
  induction j with
  | zero => simpa only [dyadicWarmTime,pow_zero] using initial.trans (le_max_right floor 1)
  | succ j ih =>
    let T := dyadicWarmTime drop j
    let m := ⌈((1/2:ℝ)^j)/drop j⌉₊+1
    change mass (T+m) ≤ max floor ((1/2:ℝ)^(j+1))
    by_contra! h
    have bottom : ∀ i ≤ m, max floor ((1/2:ℝ)^(j+1)) < mass (T+i) :=
      fun i hi ↦ h.trans_le (anti (Nat.add_le_add_left hi T))
    have first : mass T ≤ (1/2:ℝ)^j := by
      have h₀ := (le_max_left floor ((1/2:ℝ)^(j+1))).trans_lt (bottom 0 (Nat.zero_le _))
      rw [Nat.add_zero] at h₀
      rcases le_total floor ((1/2:ℝ)^j) with smaller | larger
      · simpa only [max_eq_right smaller] using ih
      · exact False.elim (h₀.not_ge (by simpa only [max_eq_left larger] using ih))
    have each (i : ℕ) (hi : i < m) : drop j ≤ mass (T+i)-mass (T+(i+1)) := by
      have h₀ := bottom i hi.le
      exact step j (T+i) ((le_max_left ..).trans_lt h₀) ((le_max_right ..).trans_lt h₀)
        ((anti (Nat.le_add_right T i)).trans first)
    have total (i : ℕ) (hi : i ≤ m) :
        (i:ℝ)*drop j ≤ mass T - mass (T+i) := by
      induction i with
      | zero => simp
      | succ i ind =>
        have ih' := ind (by omega)
        have one := each i (by omega)
        rw [Nat.cast_succ]
        linarith only [ih',one]
    have lower : (1/2:ℝ)^j ≤ (m:ℝ)*drop j := by
      have h₀ := (div_le_iff₀ (positive j)).mp (Nat.le_ceil (((1/2:ℝ)^j)/drop j))
      have h₁ := mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (show ⌈((1/2:ℝ)^j)/drop j⌉₊ ≤ m by dsimp [m]; omega))
        (positive j).le
      exact h₀.trans h₁
    have endpos : 0 < mass (T+m) :=
      (by positivity : 0 < (1/2:ℝ)^(j+1)).trans
        ((le_max_right ..).trans_lt h)
    linarith only [first,total m le_rfl,lower,endpos]

/-- Geometric growth of level durations bounds the total time by a fixed
multiple of the last duration. -/
theorem dyadicWarmTime_le_of_geometric_growth {drop W : ℕ → ℝ}
    (one : ∀ j, 1 ≤ W j) (room : ∀ j, ((1/2:ℝ)^j)/(drop j) ≤ W j)
    {r : ℝ} (rp : 1 < r) (growth : ∀ j, r*W j ≤ W (j+1)) :
    ∀ j, (dyadicWarmTime drop (j+1):ℝ) ≤ (3/(r-1)+3)*W j := by
  let C := 3/(r-1)
  have Cp : 0 < C := div_pos (by norm_num) (sub_pos.mpr rp)
  have id : C*r = C+3 := by
    dsimp [C]
    field_simp [ne_of_gt (sub_pos.mpr rp)]
    ring
  have time (j : ℕ) : (dyadicWarmTime drop j:ℝ) ≤ C*W j := by
    induction j with
    | zero => simp [dyadicWarmTime, mul_nonneg Cp.le (zero_le_one.trans (one 0))]
    | succ j ih =>
      have ceil : (⌈((1/2:ℝ)^j)/(drop j)⌉₊:ℝ) ≤ W j+1 := by
        exact (Nat.cast_le.mpr (Nat.ceil_le.mpr (show ((1/2:ℝ)^j)/(drop j) ≤ (⌈W j⌉₊:ℝ) from
          (room j).trans (Nat.le_ceil _)))).trans
          (Nat.ceil_lt_add_one (zero_le_one.trans (one j))).le
      have next := mul_le_mul_of_nonneg_left (growth j) Cp.le
      rw [← mul_assoc,id] at next
      simp only [dyadicWarmTime,Nat.cast_add,Nat.cast_one]
      nlinarith only [ih,ceil,one j,next]
  intro j
  have ceil : (⌈((1/2:ℝ)^j)/(drop j)⌉₊:ℝ) ≤ W j+1 :=
    (Nat.cast_le.mpr (Nat.ceil_le.mpr ((room j).trans (Nat.le_ceil _)))).trans
      (Nat.ceil_lt_add_one (zero_le_one.trans (one j))).le
  simp only [dyadicWarmTime,Nat.cast_add,Nat.cast_one]
  nlinarith only [time j,ceil,one j]

/-- The step function upper bound is expressed using each deadline, so its
weighted sum can be bounded directly without inverting the schedule. -/
noncomputable def dyadicHeatEnvelope (T : ℕ → ℕ) (t : ℕ) : ℝ :=
  ∑' j : ℕ, if t < T (j+1) then (1/2:ℝ)^j else 0

private theorem summable_dyadicHeatEnvelope_terms (T : ℕ → ℕ) (t : ℕ) :
    Summable (fun j : ℕ ↦ if t < T (j+1) then (1/2:ℝ)^j else 0) := by
  apply Summable.of_nonneg_of_le _ _ (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num))
  · intro j; split <;> positivity
  · intro j; split
    · rfl
    · positivity

theorem dyadicHeatEnvelope_nonneg (T : ℕ → ℕ) (t : ℕ) : 0 ≤ dyadicHeatEnvelope T t :=
  tsum_nonneg (fun _ ↦ by split <;> positivity)

theorem mass_le_dyadicHeatEnvelope {mass : ℕ → ℝ} (anti : Antitone mass)
    {floor : ℝ} {T : ℕ → ℕ} (zero : T 0 = 0)
    (bound : ∀ j, mass (T j) ≤ max floor ((1/2:ℝ)^j)) (t : ℕ) :
    mass t ≤ max floor (dyadicHeatEnvelope T t) := by
  by_cases horizon : ∃ j, t < T (j+1)
  · let j := Nat.find horizon
    have lt : t < T (j+1) := Nat.find_spec horizon
    have ge : T j ≤ t := by
      change T (Nat.find horizon) ≤ t
      cases h : Nat.find horizon with
      | zero => simp [zero]
      | succ l =>
        exact le_of_not_gt (Nat.find_min horizon (show l < Nat.find horizon by
          rw [h]
          omega))
    have point : (1/2:ℝ)^j ≤ dyadicHeatEnvelope T t := by
      simpa only [if_pos lt] using (summable_dyadicHeatEnvelope_terms T t).le_tsum j
        (fun i _ ↦ by split <;> positivity)
    exact ((anti ge).trans (bound j)).trans (max_le_max le_rfl point)
  · push_neg at horizon
    by_contra! absent
    have pos : 0 < mass t := (dyadicHeatEnvelope_nonneg T t).trans_lt
      ((le_max_right ..).trans_lt absent)
    have decay := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    obtain ⟨j, hj⟩ := (decay.eventually_lt_const pos).exists
    have le := (anti (horizon j)).trans (bound (j+1))
    have dyadic : (1/2:ℝ)^(j+1) ≤ (1/2:ℝ)^j :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    exact (not_le_of_gt (max_lt ((le_max_left ..).trans_lt absent) (dyadic.trans_lt hj))) le

/-- Summing the weighted envelope over time costs at most the sum of the
squared deadlines weighted by their dyadic levels. -/
theorem summable_weighted_dyadicHeatEnvelope {T : ℕ → ℕ}
    (h : Summable (fun j : ℕ ↦ (T (j+1):ℝ)^2*(1/2:ℝ)^j)) :
    Summable (fun t : ℕ ↦ ((t:ℝ)+1)*dyadicHeatEnvelope T t) := by
  let f (j t : ℕ) := if t < T (j+1) then ((t:ℝ)+1)*(1/2:ℝ)^j else 0
  have nn (j t) : 0 ≤ f j t := by dsimp [f]; split <;> positivity
  have finite (j : ℕ) : HasSum (f j) (∑ t ∈ range (T (j+1)), f j t) :=
    hasSum_sum_of_ne_finset_zero (fun t ht ↦ by simpa only [f,if_neg (mt mem_range.mpr ht)])
  have rows : Summable (fun j ↦ ∑' t, f j t) := by
    apply Summable.of_nonneg_of_le (fun j ↦ tsum_nonneg (nn j)) _ h
    intro j
    rw [(finite j).tsum_eq]
    calc
      _ ≤ ∑ t ∈ range (T (j+1)), (T (j+1):ℝ)*(1/2:ℝ)^j := by
        apply sum_le_sum
        intro t ht
        have lt := mem_range.mp ht
        rw [show f j t = ((t:ℝ)+1)*(1/2:ℝ)^j from if_pos lt]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show t+1 ≤ T (j+1) by omega))
          (by positivity)
      _ = _ := by simp only [sum_const,card_range,nsmul_eq_mul]; ring
  have pair : Summable (fun p : ℕ × ℕ ↦ f p.1 p.2) :=
    (summable_prod_of_nonneg (fun p ↦ nn p.1 p.2)).mpr ⟨fun j ↦ (finite j).summable,rows⟩
  have swapped : Summable (fun p : ℕ × ℕ ↦ f p.2 p.1) := pair.prod_symm
  have cols := ((summable_prod_of_nonneg (fun p ↦ nn p.2 p.1)).mp swapped).2
  refine cols.congr (fun t ↦ ?_)
  unfold dyadicHeatEnvelope
  rw [← (summable_dyadicHeatEnvelope_terms T t).tsum_mul_left]
  apply tsum_congr
  intro j
  unfold f
  split <;> simp_all

/-- Shift the base-two logarithm so that the critical profile is
nonincreasing at every size, including the bounded initial sizes. -/
noncomputable def criticalLogShift (b : ℝ) : ℝ := 8*b/Real.log 2+1

noncomputable def criticalBase (b x : ℝ) : ℝ :=
  criticalLogShift b+Real.log x/Real.log 2

noncomputable def criticalExpansionProfile (κ b : ℝ) (n : ℕ) : ℝ :=
  κ*(criticalBase b ((max 1 n:ℕ):ℝ))^b / (((max 1 n:ℕ):ℝ)^(1/4:ℝ))

private theorem log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

theorem criticalLogShift_one_le {b : ℝ} (bp : 0 ≤ b) : 1 ≤ criticalLogShift b := by
  unfold criticalLogShift
  have h : 0 ≤ 8*b/Real.log 2 := div_nonneg (by positivity) log_two_pos.le
  linarith

private theorem criticalBase_pos {b x : ℝ} (bp : 0 ≤ b) (x1 : 1 ≤ x) :
    0 < criticalBase b x := by
  unfold criticalBase
  have h := div_nonneg (Real.log_nonneg x1) log_two_pos.le
  linarith [criticalLogShift_one_le bp]

theorem criticalExpansionProfile_pos {κ b : ℝ} (kp : 0 < κ) (bp : 0 ≤ b) (n : ℕ) :
    0 < criticalExpansionProfile κ b n := by
  have x1 : (1:ℝ) ≤ ((max 1 n:ℕ):ℝ) := by exact_mod_cast le_max_left 1 n
  unfold criticalExpansionProfile
  have pos := criticalBase_pos bp x1
  positivity

theorem criticalExpansionProfile_antitone {κ b : ℝ} (kn : 0 ≤ κ) (bp : 0 < b) :
    Antitone (criticalExpansionProfile κ b) := by
  intro m n mn
  let x := ((max 1 m:ℕ):ℝ)
  let y := ((max 1 n:ℕ):ℝ)
  have x1 : 1 ≤ x := by
    simpa only [x,Nat.cast_one] using (Nat.cast_le.mpr (le_max_left 1 m) :
      ((1:ℕ):ℝ) ≤ ((max 1 m:ℕ):ℝ))
  have xy : x ≤ y := Nat.cast_le.mpr (max_le_max_left 1 mn)
  have xp := zero_lt_one.trans_le x1
  have yp := xp.trans_le xy
  let A := criticalBase b x
  let B := criticalBase b y
  have ap : 0 < A := criticalBase_pos bp.le x1
  have bp' : 0 < B := criticalBase_pos bp.le (x1.trans xy)
  have logs := Real.log_le_log xp xy
  have large : 4*b ≤ Real.log 2*A := by
    unfold A criticalBase criticalLogShift
    have nonneg := Real.log_nonneg x1
    have id : Real.log 2 * (8*b/Real.log 2+1+Real.log x/Real.log 2) =
        8*b+Real.log 2+Real.log x := by field_simp [log_two_pos.ne']
    linarith [log_two_pos]
  have diff : Real.log B-Real.log A ≤ (Real.log y-Real.log x)/(4*b) := by
    have first := Real.log_le_sub_one_of_pos (div_pos bp' ap)
    rw [Real.log_div bp'.ne' ap.ne', show B/A-1 = (B-A)/A by field_simp] at first
    have eq : B-A = (Real.log y-Real.log x)/Real.log 2 := by
      unfold A B criticalBase
      ring
    rw [eq, div_div] at first
    exact first.trans (div_le_div_of_nonneg_left (sub_nonneg.mpr logs) (by positivity) large)
  have compare : B^b/y^(1/4:ℝ) ≤ A^b/x^(1/4:ℝ) := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_div (Real.rpow_pos_of_pos bp' _).ne' (Real.rpow_pos_of_pos yp _).ne',
      Real.log_div (Real.rpow_pos_of_pos ap _).ne' (Real.rpow_pos_of_pos xp _).ne',
      Real.log_rpow bp',Real.log_rpow ap,Real.log_rpow xp,Real.log_rpow yp]
    have scaled := (le_div_iff₀ (show 0 < 4*b by positivity)).mp diff
    linarith only [scaled]
  simpa only [criticalExpansionProfile, x, y, A, B, mul_div_assoc] using
    mul_le_mul_of_nonneg_left compare kn

/-- The shifted profile follows from the paper's unshifted boundary
condition after a fixed rescaling of its positive coefficient. -/
theorem exists_critical_profile_of_isoperimetry {κ b : ℝ} (kp : 0 < κ) (bp : 0 < b) :
    ∃ κ' > 0, ∀ {n : ℕ} (G : SimpleGraph (Fin n)),
      (∀ T : Finset (Fin n), T.Nonempty → 2*T.card ≤ n →
        κ*(T.card:ℝ)^(3/4:ℝ)*(Real.log (2*(T.card:ℝ)))^b ≤ (cutEdges G (T:Set _)).ncard) →
      EdgeExpansionProfile G (criticalExpansionProfile κ' b) := by
  let C := (criticalLogShift b+1)/Real.log 2
  have cp : 0 < C := div_pos (by linarith [criticalLogShift_one_le bp.le]) log_two_pos
  refine ⟨κ/C^b,by positivity,fun {n} G hyp T nonempty small ↦ ?_⟩
  let x := (T.card:ℝ)
  have ct : 1 ≤ T.card := card_pos.mpr nonempty
  have x1 : 1 ≤ x := by
    simpa only [x,Nat.cast_one] using (Nat.cast_le.mpr ct : ((1:ℕ):ℝ) ≤ (T.card:ℝ))
  have xp := zero_lt_one.trans_le x1
  have hlog : Real.log 2 ≤ Real.log (2*x) := Real.log_le_log (by norm_num) (by linarith)
  have lp := log_two_pos.trans_le hlog
  have base : criticalBase b x ≤ C*Real.log (2*x) := by
    have first := mul_le_mul_of_nonneg_left hlog
      (show 0 ≤ criticalLogShift b by linarith [criticalLogShift_one_le bp.le])
    have second : Real.log x ≤ Real.log (2*x) := Real.log_le_log xp (by linarith)
    unfold criticalBase
    apply (le_of_mul_le_mul_right ?_ log_two_pos)
    have id : C*Real.log (2*x)*Real.log 2 = (criticalLogShift b+1)*Real.log (2*x) := by
      dsimp [C]
      field_simp [log_two_pos.ne']
    rw [id,add_mul,div_mul_cancel₀ _ log_two_pos.ne']
    linarith
  have raised := Real.rpow_le_rpow (criticalBase_pos bp.le x1).le base bp.le
  rw [Real.mul_rpow cp.le lp.le] at raised
  have ratio : criticalBase b x^b/C^b ≤ (Real.log (2*x))^b :=
    (div_le_iff₀ (Real.rpow_pos_of_pos cp _)).mpr (by simpa only [mul_comm] using raised)
  rw [criticalExpansionProfile,max_eq_right ct]
  have reweight : κ/C^b*(criticalBase b x)^b/x^(1/4:ℝ)*x =
      (κ*x^(3/4:ℝ))*((criticalBase b x)^b/C^b) := by
    have aux : x^(3/4:ℝ)*x^(1/4:ℝ) = x := by
      rw [← Real.rpow_add xp,show (3/4:ℝ)+1/4=1 by norm_num,Real.rpow_one]
    field_simp
    linear_combination -(criticalBase b x)^b * aux
  change κ/C^b*(criticalBase b x)^b/x^(1/4:ℝ)*x ≤ _
  rw [reweight]
  exact (mul_le_mul_of_nonneg_left ratio (by positivity)).trans
    (hyp T nonempty (by simpa only [Fintype.card_fin] using small))

noncomputable def criticalDissipation (κ b : ℝ) (D j : ℕ) : ℝ :=
  (κ^2/(128*(D:ℝ)^2 * (8:ℝ)^(1/2:ℝ))) *
    ((1/2:ℝ)^j / (((2:ℝ)^(1/2:ℝ))^j)) * (criticalLogShift b+j)^(2*b)

theorem criticalDissipation_pos {κ b : ℝ} (kp : 0 < κ) (bp : 0 ≤ b)
    {D : ℕ} (dp : 0 < D) (j : ℕ) : 0 < criticalDissipation κ b D j := by
  have shift : 0 < criticalLogShift b := zero_lt_one.trans_le (criticalLogShift_one_le bp)
  unfold criticalDissipation
  positivity

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
  (G : SimpleGraph V) [DecidableRel G.Adj]

/-- In dyadic level j, the truncation can use the fixed support budget
`8 * 2^j`. The threshold `16/n` makes this budget at most half the graph. -/
theorem critical_profile_dyadic_dissipation {κ b : ℝ} (kp : 0 < κ) (bp : 0 < b) {D : ℕ}
    (dp : 0 < D) (cap : ∀ u,G.degree u ≤ D)
    (profile : EdgeExpansionProfile G (criticalExpansionProfile κ b))
    (f : V → ℝ) (nn : ∀ u,0 ≤ f u) (prob : ∑ u,f u = 1) (j : ℕ) :
    let U := ∑ u,(f u)^2
    16/(Fintype.card V:ℝ) < U → (1/2:ℝ)^(j+1) < U → U ≤ (1/2:ℝ)^j →
    criticalDissipation κ b D j ≤ U - ∑ u,((lazyKernel G D).mulVec f u)^2 := by
  intro U threshold bottom top
  let k : ℕ := 8*2^j
  have np : (0:ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have up : 0 < U := (by positivity : 0 < (1/2:ℝ)^(j+1)).trans bottom
  have kpos : 0 < k := by dsimp [k]; positivity
  have kr : 0 < (k:ℝ) := Nat.cast_pos.mpr kpos
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k from kpos)
  have lower : 4/U ≤ (k:ℝ) := by
    apply (div_le_iff₀ up).mpr
    have scaled := mul_le_mul_of_nonneg_left bottom.le kr.le
    have id : (k:ℝ)*(1/2:ℝ)^(j+1) = 4 := by
      simp only [k,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_succ,div_pow,one_pow]
      field_simp
      ring
    exact id ▸ scaled
  have size : 2*k ≤ Fintype.card V := by
    have bound := ((div_lt_iff₀ np).mp threshold).le.trans
      (mul_le_mul_of_nonneg_right top np.le)
    have mulBound := mul_le_mul_of_nonneg_right bound (show 0 ≤ (2:ℝ)^j by positivity)
    have id : (1/2:ℝ)^j * (2:ℝ)^j = 1 := by rw [←mul_pow]; norm_num
    have rel : (16:ℝ)*2^j ≤ Fintype.card V := by
      rw [mul_right_comm ((1/2:ℝ)^j), id, one_mul] at mulBound
      exact mulBound
    have kk : (2:ℝ)*(k:ℝ) = 16*2^j := by
      simp only [k,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
      ring
    exact_mod_cast kk.le.trans rel
  have logSize : Real.log (k:ℝ)/Real.log 2 = 3+j := by
    simp only [k,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,
      show Real.log 8 = 3*Real.log 2 by
        have h := Real.log_pow (2:ℝ) 3
        norm_num at h
        exact h]
    field_simp [log_two_pos.ne']
  have base : criticalLogShift b+(j:ℝ) ≤ criticalBase b (k:ℝ) := by
    rw [criticalBase,logSize]
    linarith
  have shift : 0 < criticalLogShift b+(j:ℝ) := by
    have := criticalLogShift_one_le bp.le
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have value : κ*(criticalLogShift b+j)^b/(k:ℝ)^(1/4:ℝ) ≤ criticalExpansionProfile κ b k := by
    simp only [criticalExpansionProfile,max_eq_right (show 1 ≤ k from kpos)]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow shift.le base bp.le) kp.le) (by positivity)
  have denom : (((k:ℝ)^(1/4:ℝ))^2) = (8:ℝ)^(1/2:ℝ)*(((2:ℝ)^(1/2:ℝ))^j) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul kr.le,show (1/4:ℝ)*(2:ℕ)=1/2 by norm_num]
    simp only [k,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 8) (by positivity),
      ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
      mul_comm (j:ℝ) (1/2),Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  have estimate := profile.truncated_step G (criticalExpansionProfile_antitone kp.le bp)
    dp cap k size (criticalExpansionProfile_pos kp bp.le k) f nn prob up lower
  refine le_trans ?_ estimate
  have cmp := mul_le_mul (pow_le_pow_left₀ (by positivity) value 2) bottom.le
    (by positivity : 0 ≤ (1/2:ℝ)^(j+1)) (sq_nonneg (criticalExpansionProfile κ b k))
  have comparison := div_le_div_of_nonneg_right cmp (show (0:ℝ) ≤ 64*(D:ℝ)^2 by positivity)
  apply comparison.trans' (le_of_eq ?_)
  unfold criticalDissipation
  have shifted : ((criticalLogShift b+j)^b)^2 = (criticalLogShift b+j)^(2*b) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul shift.le,
      show b*(2:ℕ) = 2*b by norm_num; ring]
  rw [div_pow (κ*(criticalLogShift b+j)^b) _ 2, mul_pow κ _ 2, denom, shifted,
    pow_succ (1/2:ℝ) j]
  ring

end Erdos64.ExpanderExactCycles
