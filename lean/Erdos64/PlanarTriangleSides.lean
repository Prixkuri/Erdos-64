import Erdos64.PlanarSixHub
import Mathlib.Topology.Order.IntermediateValue

namespace Erdos64.PlanarSixHub

open SimpleGraph Set
open scoped Classical

/-- Twice the signed area of the ordered triangle. -/
def turn (a b c : ℝ × ℝ) : ℝ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- Affine parameterization of a line segment for parameters in `[0,1]`. -/
def linePoint (a b : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  ((1 - t) * a.1 + t * b.1, (1 - t) * a.2 + t * b.2)

/-- The open counterclockwise sector from `a` to `b`, based at `o`, when
the two boundary rays are not collinear. -/
def InCCWSector (o a b c : ℝ × ℝ) : Prop :=
  if 0 < turn o a b then 0 < turn o a c ∧ 0 < turn o c b
  else ¬ (0 ≤ turn o b c ∧ 0 ≤ turn o c a)

/-- The endpoint pairs describe different unoriented edges. -/
def DistinctEdges {V : Type*} (a b c d : V) : Prop :=
  ¬ (a = c ∧ b = d) ∧ ¬ (a = d ∧ b = c)

/-- Different edges may meet only at a common endpoint. -/
def EdgeIntersection {V : Type*} (G : SimpleGraph V) (point : V → ℝ × ℝ) : Prop :=
  ∀ ⦃a b c d⦄, G.Adj a b → G.Adj c d → DistinctEdges a b c d →
    ∀ ⦃s t : ℝ⦄, s ∈ Icc 0 1 → t ∈ Icc 0 1 →
      linePoint (point a) (point b) s = linePoint (point c) (point d) t →
      ∃ w, (w = a ∨ w = b) ∧ (w = c ∨ w = d) ∧ linePoint (point a) (point b) s = point w

/-- A straight-line drawing, with its rotation read in counterclockwise
angular order. The angular condition compares the successor of a ray to
any noncollinear second ray, without reference to faces or triangle sides. -/
structure StraightLineRotation {V : Type*} (G : SimpleGraph V)
    (rot : ∀ v, Equiv.Perm (G.neighborSet v)) where
  point : V → ℝ × ℝ
  injective : Function.Injective point
  intersection : EdgeIntersection G point
  -- The determinant test alone cannot distinguish two opposite rays.
  noFixed : ∀ v (a b : G.neighborSet v), a ≠ b → rot v a ≠ a
  angular : ∀ v (a b : G.neighborSet v), turn (point v) (point a) (point b) ≠ 0 →
    rot v a ≠ b → InCCWSector (point v) (point a) (point b) (point (rot v a))

private theorem turn_cycle (a b c : ℝ × ℝ) : turn b c a = turn a b c := by
  unfold turn
  ring

private theorem turn_swap (a b c : ℝ × ℝ) : turn a c b = -turn a b c := by
  unfold turn
  ring

private theorem turn_repeat (a b : ℝ × ℝ) : turn a b a = 0 := by simp [turn]

private theorem turn_line (a b u v : ℝ × ℝ) (t : ℝ) :
    turn a b (linePoint u v t) = (1 - t) * turn a b u + t * turn a b v := by
  simp only [turn, linePoint]
  ring

/-- The open interior of a counterclockwise triangle. -/
def Inside (a b c w : ℝ × ℝ) : Prop :=
  0 < turn a b w ∧ 0 < turn b c w ∧ 0 < turn c a w

private theorem inside_cycle {a b c w : ℝ × ℝ} : Inside b c a w ↔ Inside a b c w := by
  unfold Inside
  tauto

private theorem on_triangle_edge {a b c w : ℝ × ℝ} (pos : 0 < turn a b c)
    (ab : turn a b w = 0) (bc : 0 ≤ turn b c w) (ca : 0 ≤ turn c a w) :
    ∃ t ∈ Icc (0 : ℝ) 1, w = linePoint a b t := by
  have sum : turn a b w + turn b c w + turn c a w = turn a b c := by
    unfold turn
    ring
  let t := turn c a w / turn a b c
  have wt : w = linePoint a b t := by
    have formula (i : ℝ × ℝ → ℝ) (hi : i = Prod.fst ∨ i = Prod.snd) :
        turn a b c * (i w - i a) =
          turn c a w * (i b - i a) + turn a b w * (i c - i a) := by
      rcases hi with rfl | rfl <;> unfold turn <;> ring
    apply Prod.ext
    · have key := formula Prod.fst (Or.inl rfl)
      simp only [ab, zero_mul, add_zero] at key
      change w.1 = (1 - t) * a.1 + t * b.1
      dsimp [t]
      field_simp [pos.ne']
      nlinarith only [key]
    · have key := formula Prod.snd (Or.inr rfl)
      simp only [ab, zero_mul, add_zero] at key
      change w.2 = (1 - t) * a.2 + t * b.2
      dsimp [t]
      field_simp [pos.ne']
      nlinarith only [key]
  exact ⟨t, ⟨div_nonneg ca pos.le, (div_le_one pos).mpr (by linarith)⟩, wt⟩

variable {V : Type*} {G : SimpleGraph V} {rot : ∀ v, Equiv.Perm (G.neighborSet v)}

private theorem same_inside_of_adj (E : StraightLineRotation G rot)
    {x p q u v : V} (xp : G.Adj x p) (pq : G.Adj p q) (qx : G.Adj q x)
    (pos : 0 < turn (E.point x) (E.point p) (E.point q))
    (hu : OffTriangle x p q u) (hv : OffTriangle x p q v) (uv : G.Adj u v) :
    Inside (E.point x) (E.point p) (E.point q) (E.point u) ↔
      Inside (E.point x) (E.point p) (E.point q) (E.point v) := by
  have noExit {u v : V} (hu : OffTriangle x p q u) (hv : OffTriangle x p q v)
      (uv : G.Adj u v) (inside : Inside (E.point x) (E.point p) (E.point q) (E.point u)) :
      Inside (E.point x) (E.point p) (E.point q) (E.point v) := by
    let a := E.point x
    let b := E.point p
    let c := E.point q
    let w := linePoint (E.point u) (E.point v)
    let f := fun t ↦ min (turn a b (w t)) (min (turn b c (w t)) (turn c a (w t)))
    have contTurn (d e : ℝ × ℝ) : Continuous fun t ↦ turn d e (w t) := by
      simp only [w, turn_line]
      fun_prop
    have cont : Continuous f := (contTurn a b).min ((contTurn b c).min (contTurn c a))
    have f0 : 0 < f 0 := by
      simpa [f, w, linePoint, turn, Inside, a, b, c, lt_min_iff] using inside
    by_contra notInside
    have f1 : f 1 ≤ 0 := by
      apply le_of_not_gt
      simpa [f, w, linePoint, turn, Inside, a, b, c, lt_min_iff] using notInside
    obtain ⟨t, ht, zero⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1)
      cont.continuousOn (show 0 ∈ Icc (f 1) (f 0) from ⟨f1, f0.le⟩)
    have hab : 0 ≤ turn a b (w t) := zero.symm.trans_le (min_le_left _ _)
    have hbc : 0 ≤ turn b c (w t) :=
      zero.symm.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hca : 0 ≤ turn c a (w t) :=
      zero.symm.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hit {i j : V} (ij : G.Adj i j) (hi : i = x ∨ i = p ∨ i = q)
        (hj : j = x ∨ j = p ∨ j = q)
        (eq : ∃ s ∈ Icc (0 : ℝ) 1, w t = linePoint (E.point i) (E.point j) s) : False := by
      obtain ⟨s, hs, eq⟩ := eq
      have uj : u ≠ j := fun h ↦
        (show ¬ (u = x ∨ u = p ∨ u = q) by simpa [OffTriangle] using hu) (h ▸ hj)
      have ui : u ≠ i := fun h ↦
        (show ¬ (u = x ∨ u = p ∨ u = q) by simpa [OffTriangle] using hu) (h ▸ hi)
      obtain ⟨k, hk, hki, _⟩ := E.intersection uv ij
        ⟨fun h ↦ ui h.1, fun h ↦ uj h.1⟩ ht hs eq
      have hktri : k = x ∨ k = p ∨ k = q := hki.elim (· ▸ hi) (· ▸ hj)
      rcases hk with h | h
      · exact (show ¬ (u = x ∨ u = p ∨ u = q) by simpa [OffTriangle] using hu) (h ▸ hktri)
      · exact (show ¬ (v = x ∨ v = p ∨ v = q) by simpa [OffTriangle] using hv) (h ▸ hktri)
    by_cases ab : turn a b (w t) = 0
    · exact hit xp (Or.inl rfl) (Or.inr (Or.inl rfl)) (on_triangle_edge pos ab hbc hca)
    by_cases bc : turn b c (w t) = 0
    · exact hit pq (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
        (on_triangle_edge (by rwa [turn_cycle]) bc hca hab)
    have ca : turn c a (w t) = 0 := by
      by_contra ne
      have : 0 < f t := lt_min (lt_of_le_of_ne hab (Ne.symm ab))
        (lt_min (lt_of_le_of_ne hbc (Ne.symm bc)) (lt_of_le_of_ne hca (Ne.symm ne)))
      linarith
    exact hit qx (Or.inr (Or.inr rfl)) (Or.inl rfl)
      (on_triangle_edge (by rwa [← turn_cycle c a b]) ca hab hbc)
  exact ⟨noExit hu hv uv, noExit hv hu uv.symm⟩

private theorem inside_of_corner (E : StraightLineRotation G rot) {x p q w : V}
    (xp : G.Adj x p) (xq : G.Adj x q) (pq : G.Adj p q)
    (xw : G.Adj x w) (off : OffTriangle x p q w)
    (pos : 0 < turn (E.point x) (E.point p) (E.point q))
    (a : 0 < turn (E.point x) (E.point p) (E.point w))
    (b : 0 < turn (E.point q) (E.point x) (E.point w)) :
    Inside (E.point x) (E.point p) (E.point q) (E.point w) := by
  refine ⟨a, ?_, b⟩
  by_contra bad
  let h := turn (E.point p) (E.point q) (E.point x)
  let j := turn (E.point p) (E.point q) (E.point w)
  have hh : 0 < h := by dsimp [h]; rwa [turn_cycle]
  have hj : j ≤ 0 := le_of_not_gt bad
  let t := h / (h - j)
  have den : 0 < h - j := by linarith
  have ht : 0 < t := div_pos hh den
  have ht' : t ≤ 1 := (div_le_one den).mpr (by linarith)
  let m := linePoint (E.point x) (E.point w) t
  have zero : turn (E.point p) (E.point q) m = 0 := by
    change turn (E.point p) (E.point q) (linePoint (E.point x) (E.point w) t) = 0
    rw [turn_line]
    change (1 - t) * h + t * j = 0
    dsimp [t]
    field_simp [den.ne']; ring
  have left : 0 ≤ turn (E.point q) (E.point x) m := by
    change 0 ≤ turn (E.point q) (E.point x) (linePoint (E.point x) (E.point w) t)
    rw [turn_line]
    have eq : turn (E.point q) (E.point x) (E.point x) = 0 := by unfold turn; ring
    rw [eq]
    simpa using mul_nonneg ht.le b.le
  have right : 0 ≤ turn (E.point x) (E.point p) m := by
    change 0 ≤ turn (E.point x) (E.point p) (linePoint (E.point x) (E.point w) t)
    rw [turn_line, turn_repeat]
    simpa using mul_nonneg ht.le a.le
  obtain ⟨s, hs, he⟩ := on_triangle_edge hh zero left right
  obtain ⟨v, hv, hv', _⟩ := E.intersection xw pq
    ⟨fun h ↦ xp.ne h.1, fun h ↦ xq.ne h.1⟩ (show t ∈ Icc 0 1 from ⟨ht.le, ht'⟩) hs he
  rcases hv with rfl | rfl
  · exact hv'.elim xp.ne xq.ne
  · exact hv'.elim off.2.1 off.2.2

private theorem turn_repeat_right (a b : ℝ × ℝ) : turn a b b = 0 := by unfold turn; ring

private theorem sector_pair (E : StraightLineRotation G rot) {x p q : V}
    (xp : G.Adj x p) (xq : G.Adj x q) (pq : G.Adj p q)
    (pos : 0 < turn (E.point x) (E.point p) (E.point q)) :
    let c := rot x ⟨p, xp⟩
    let d := rot x ⟨q, xq⟩
    (c = ⟨q, xq⟩ ∨
      (OffTriangle x p q c ∧ Inside (E.point x) (E.point p) (E.point q) (E.point c))) ∧
    (d = ⟨p, xp⟩ ∨
      (OffTriangle x p q d ∧ ¬ Inside (E.point x) (E.point p) (E.point q) (E.point d))) := by
  dsimp only
  let c := rot x ⟨p, xp⟩
  let d := rot x ⟨q, xq⟩
  constructor
  · change c = _ ∨ _
    by_cases hc : c = ⟨q, xq⟩
    · exact Or.inl hc
    have wedge := E.angular x ⟨p, xp⟩ ⟨q, xq⟩ pos.ne' hc
    simp only [InCCWSector, if_pos pos] at wedge
    change 0 < turn (E.point x) (E.point p) (E.point (c : V)) ∧
      0 < turn (E.point x) (E.point (c : V)) (E.point q) at wedge
    have off : OffTriangle x p q c := ⟨(show G.Adj x c from c.property).ne.symm,
      fun eq ↦ (lt_irrefl (0 : ℝ)) (by simpa [eq, turn_repeat_right] using wedge.1),
      fun eq ↦ hc (Subtype.ext eq)⟩
    exact Or.inr ⟨off, inside_of_corner E xp xq pq c.property off pos wedge.1
      (by
        change 0 < turn (E.point q) (E.point x) (E.point (c : V))
        rw [← turn_cycle (E.point q) (E.point x) (E.point (c : V))]
        exact wedge.2)⟩
  · change d = _ ∨ _
    by_cases hd : d = ⟨p, xp⟩
    · exact Or.inl hd
    have neg : turn (E.point x) (E.point q) (E.point p) < 0 := by rw [turn_swap]; linarith
    have wedge := E.angular x ⟨q, xq⟩ ⟨p, xp⟩ neg.ne hd
    simp only [InCCWSector, if_neg (not_lt_of_ge neg.le)] at wedge
    change ¬ (0 ≤ turn (E.point x) (E.point p) (E.point (d : V)) ∧
      0 ≤ turn (E.point x) (E.point (d : V)) (E.point q)) at wedge
    have off : OffTriangle x p q d := ⟨(show G.Adj x d from d.property).ne.symm,
      fun eq ↦ hd (Subtype.ext eq), fun eq ↦ wedge
        ⟨by simpa [eq] using pos.le, by simp [eq, turn_repeat_right]⟩⟩
    exact Or.inr ⟨off, fun h ↦ wedge ⟨h.1.le,
      by rw [turn_cycle (E.point q) (E.point x) (E.point (d : V))]; exact h.2.2.le⟩⟩

private noncomputable def sides_positive (E : StraightLineRotation G rot) {x p q : V}
    (xp : G.Adj x p) (xq : G.Adj x q) (pq : G.Adj p q)
    (pos : 0 < turn (E.point x) (E.point p) (E.point q)) : TriangleSides rot xp xq pq := by
  have atX := sector_pair E xp xq pq pos
  have atP := sector_pair E pq xp.symm xq.symm (by rwa [turn_cycle])
  have atQ := sector_pair E xq.symm pq.symm xp (by rwa [← turn_cycle (E.point q)])
  have inP (w : ℝ × ℝ) : Inside (E.point p) (E.point q) (E.point x) w ↔
      Inside (E.point x) (E.point p) (E.point q) w := inside_cycle
  have inQ (w : ℝ × ℝ) : Inside (E.point q) (E.point x) (E.point p) w ↔
      Inside (E.point x) (E.point p) (E.point q) w := inside_cycle.symm
  refine { side := fun w ↦ !decide (Inside (E.point x) (E.point p) (E.point q) (E.point w))
           same_side := ?_, left_x := ?_, left_p := ?_, left_q := ?_,
           right_x := ?_, right_q := ?_, right_p := ?_ }
  · intro u v hu hv adj
    rw [propext (same_inside_of_adj E xp pq xq.symm pos hu hv adj)]
  · simpa [SectorNext] using atX.2
  · simpa [SectorNext, OffTriangle, inP, and_assoc, and_comm, and_left_comm] using atP.2
  · simpa [SectorNext, OffTriangle, inQ, and_assoc, and_comm, and_left_comm] using atQ.2
  · simpa [SectorNext] using atX.1
  · simpa [SectorNext, OffTriangle, inQ, and_assoc, and_comm, and_left_comm] using atQ.1
  · simpa [SectorNext, OffTriangle, inP, and_assoc, and_comm, and_left_comm] using atP.1

private theorem swap_sector {x p q v : V} {next : Equiv.Perm (G.neighborSet v)}
    {a b : G.neighborSet v} {side : V → Bool} {label : Bool}
    (h : SectorNext (x := x) (p := q) (q := p) next a b side label) :
    SectorNext (x := x) (p := p) (q := q) next a b (fun w ↦ !side w) (!label) := by
  rcases h with h | ⟨off, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨⟨off.1, off.2.2, off.2.1⟩, congrArg Bool.not h⟩

private theorem collinear_parameter {a b c : ℝ × ℝ} (ne : a ≠ b) (h : turn a b c = 0) :
    ∃ t : ℝ, c = linePoint a b t := by
  unfold turn at h
  by_cases hx : b.1 = a.1
  · have hy : b.2 - a.2 ≠ 0 := sub_ne_zero.mpr fun eq ↦ ne (Prod.ext hx.symm eq.symm)
    have hc : c.1 = a.1 := by
      rw [hx, sub_self, zero_mul, zero_sub, neg_eq_zero] at h
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hy)
    refine ⟨(c.2 - a.2) / (b.2 - a.2), Prod.ext ?_ ?_⟩
    · simp only [linePoint, hx, hc]; ring
    · simp only [linePoint]
      field_simp [hy]; ring
  · have hx' : b.1 - a.1 ≠ 0 := sub_ne_zero.mpr hx
    refine ⟨(c.1 - a.1) / (b.1 - a.1), Prod.ext ?_ ?_⟩
    · simp only [linePoint]; field_simp [hx']; ring
    · simp only [linePoint]
      field_simp [hx']
      linear_combination h

private theorem not_on_opposite_edge (E : StraightLineRotation G rot) {x p q : V}
    (xp : G.Adj x p) (xq : G.Adj x q) (pq : G.Adj p q) {t : ℝ} (ht : t ∈ Icc 0 1) :
    E.point x ≠ linePoint (E.point p) (E.point q) t := by
  intro eq
  have atStart : linePoint (E.point x) (E.point p) 0 = E.point x := by simp [linePoint]
  obtain ⟨w, _, wh, hit⟩ := E.intersection xp pq
    ⟨fun h ↦ xp.ne h.1, fun h ↦ xq.ne h.1⟩
    (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩) ht (atStart.trans eq)
  have hxw := E.injective (atStart.symm.trans hit)
  exact wh.elim (fun h ↦ xp.ne (hxw.trans h)) (fun h ↦ xq.ne (hxw.trans h))

/-- A triangle in a straight-line drawing cannot be collinear: the middle
vertex would lie on the opposite edge. -/
theorem StraightLineRotation.triangle_noncollinear (E : StraightLineRotation G rot) {x p q : V}
    (xp : G.Adj x p) (xq : G.Adj x q) (pq : G.Adj p q) :
    turn (E.point x) (E.point p) (E.point q) ≠ 0 := by
  intro collinear
  obtain ⟨t, ht⟩ := collinear_parameter (fun eq ↦ xp.ne (E.injective eq)) collinear
  rcases le_or_gt 0 t with hnonneg | hneg
  · rcases le_or_gt t 1 with hle | hgt
    · exact not_on_opposite_edge E xq.symm pq.symm xp ⟨hnonneg, hle⟩ ht
    · have tp : 0 < t := zero_lt_one.trans hgt
      have interval : 1 / t ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one tp).mpr hgt.le⟩
      apply not_on_opposite_edge E xp.symm pq xq interval
      rw [ht]
      apply Prod.ext <;> simp only [linePoint] <;> field_simp [tp.ne'] <;> ring
  · have den : 0 < 1 - t := by linarith
    have interval : -t / (1 - t) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith) den.le, (div_le_one den).mpr (by linarith)⟩
    apply not_on_opposite_edge E xq xp pq.symm interval
    rw [ht]
    apply Prod.ext <;> simp only [linePoint] <;> field_simp [den.ne'] <;> ring

/-- A triangle in a straight-line drawing gives the actual
side coloring and all six rotation-sector conditions used by `TriangleSides`. -/
noncomputable def StraightLineRotation.triangleSides (E : StraightLineRotation G rot) {x p q : V}
    (xp : G.Adj x p) (xq : G.Adj x q) (pq : G.Adj p q) :
    TriangleSides rot xp xq pq := by
  by_cases pos : 0 < turn (E.point x) (E.point p) (E.point q)
  · exact sides_positive E xp xq pq pos
  have noncollinear := E.triangle_noncollinear xp xq pq
  let rev := sides_positive E xq xp pq.symm
    (by rw [turn_swap]; exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt pos) noncollinear))
  refine { side := fun w ↦ !rev.side w, same_side := ?_, left_x := ?_, left_p := ?_,
           left_q := ?_, right_x := ?_, right_q := ?_, right_p := ?_ }
  · intro u v hu hv adj
    apply congrArg Bool.not
    exact rev.same_side ⟨hu.1, hu.2.2, hu.2.1⟩ ⟨hv.1, hv.2.2, hv.2.1⟩ adj
  · exact swap_sector rev.right_x
  · exact swap_sector rev.right_q
  · exact swap_sector rev.right_p
  · exact swap_sector rev.left_x
  · exact swap_sector rev.left_p
  · exact swap_sector rev.left_q

/-- In a straight-line plane drawing, the triangle is facial if one corner
is cubic and deleting the other two leaves a connected graph. -/
theorem StraightLineRotation.facial_triangle (E : StraightLineRotation G rot) {x p q : V}
    [Fintype (G.neighborSet p)] (xp : G.Adj x p) (xq : G.Adj x q) (pq : G.Adj p q)
    (deg : G.degree p = 3) (conn : (G.induce ({x, q}ᶜ : Set V)).Connected) :
    FacialTriangle rot xp xq pq :=
  facial_triangle_of_sides (E.triangleSides xp xq pq) deg conn

section TrianglePlacement

/-- Affine placement of a drawing by the barycentric coordinates of a
reference triangle. -/
noncomputable def placeTriangle (a b c a' b' c' w : ℝ × ℝ) : ℝ × ℝ :=
  let s := turn a b c
  let i := turn b c w / s
  let j := turn c a w / s
  let k := turn a b w / s
  (i * a'.1 + j * b'.1 + k * c'.1, i * a'.2 + j * b'.2 + k * c'.2)

private theorem placeTriangle_vertices {a b c : ℝ × ℝ} (ne : turn a b c ≠ 0)
    (a' b' c' : ℝ × ℝ) :
    placeTriangle a b c a' b' c' a = a' ∧ placeTriangle a b c a' b' c' b = b' ∧
      placeTriangle a b c a' b' c' c = c' := by
  have hb : turn c a b = turn a b c := (turn_cycle c a b).symm
  have ha : turn b c a = turn a b c := turn_cycle a b c
  simp [placeTriangle, ha, hb, turn_repeat, turn_repeat_right, ne]

private theorem placeTriangle_line (a b c a' b' c' u v : ℝ × ℝ) (t : ℝ) :
    placeTriangle a b c a' b' c' (linePoint u v t) =
      linePoint (placeTriangle a b c a' b' c' u) (placeTriangle a b c a' b' c' v) t := by
  apply Prod.ext <;> simp only [placeTriangle, linePoint, turn] <;> ring

private theorem turn_placeTriangle {a b c : ℝ × ℝ} (ne : turn a b c ≠ 0)
    (a' b' c' u v w : ℝ × ℝ) :
    turn (placeTriangle a b c a' b' c' u) (placeTriangle a b c a' b' c' v)
        (placeTriangle a b c a' b' c' w) =
      (turn a' b' c' / turn a b c) * turn u v w := by
  simp only [turn, placeTriangle] at ne ⊢
  field_simp [ne]; ring

/-- Repositioning a straight-line drawing onto a same-orientation reference
triangle preserves the given rotation and all incidences. -/
noncomputable def StraightLineRotation.placeOnTriangle (E : StraightLineRotation G rot)
    (a b c a' b' c' : ℝ × ℝ) (scale : 0 < turn a' b' c' / turn a b c) :
    StraightLineRotation G rot := by
  have ne : turn a b c ≠ 0 := by
    intro zero
    simp [zero] at scale
  let f := placeTriangle a b c a' b' c'
  have preserves (u v w : ℝ × ℝ) :
      turn (f u) (f v) (f w) = (turn a' b' c' / turn a b c) * turn u v w :=
    turn_placeTriangle ne a' b' c' u v w
  have inj : Function.Injective f := by
    intro u v eq
    have flat (w : ℝ × ℝ) : turn u v w = 0 := by
      have h := preserves u v w
      rw [eq] at h
      have zero : turn (f v) (f v) (f w) = 0 := by simp [turn]
      rw [zero] at h
      exact (mul_eq_zero.mp h.symm).resolve_left scale.ne'
    apply Prod.ext
    · have h := flat (u.1, u.2 + 1)
      simp only [turn, sub_self, add_sub_cancel_left, mul_one, mul_zero, sub_zero] at h
      linarith
    · have h := flat (u.1 + 1, u.2)
      simp only [turn, sub_self, add_sub_cancel_left, mul_one, mul_zero, zero_sub] at h
      linarith
  refine ⟨f ∘ E.point, inj.comp E.injective, ?_, E.noFixed, ?_⟩
  · intro u v w z uv wz distinct s t hs ht eq
    change linePoint (f (E.point u)) (f (E.point v)) s =
      linePoint (f (E.point w)) (f (E.point z)) t at eq
    have eq' : linePoint (E.point u) (E.point v) s = linePoint (E.point w) (E.point z) t := by
      apply inj
      simpa only [f, placeTriangle_line] using eq
    obtain ⟨i, hi, hj, event⟩ := E.intersection uv wz distinct hs ht eq'
    refine ⟨i, hi, hj, ?_⟩
    change linePoint (f (E.point u)) (f (E.point v)) s = f (E.point i)
    simpa only [f, placeTriangle_line] using congrArg f event
  · intro v u w nonzero different
    change turn (f (E.point v)) (f (E.point u)) (f (E.point w)) ≠ 0 at nonzero
    rw [preserves] at nonzero
    have noncollinear : turn (E.point v) (E.point u) (E.point w) ≠ 0 :=
      fun zero ↦ nonzero (by simp [zero])
    have between := E.angular v u w noncollinear different
    change InCCWSector (f (E.point v)) (f (E.point u)) (f (E.point w)) (f (E.point (rot v u)))
    simpa only [InCCWSector, preserves, mul_pos_iff_of_pos_left scale,
      mul_nonneg_iff_of_pos_left scale] using between

/-- Two drawings of a common oriented boundary triangle can be aligned at
all three vertices while keeping the rotation of the drawing being moved. -/
theorem StraightLineRotation.exists_align_triangle (E : StraightLineRotation G rot)
    {x p q : V} (xp : G.Adj x p) (xq : G.Adj x q) (pq : G.Adj p q)
    (a b c : ℝ × ℝ) (sameOrientation : 0 < turn a b c / turn (E.point x) (E.point p) (E.point q)) :
    ∃ F : StraightLineRotation G rot, F.point x = a ∧ F.point p = b ∧ F.point q = c := by
  refine ⟨E.placeOnTriangle (E.point x) (E.point p) (E.point q) a b c sameOrientation, ?_⟩
  exact placeTriangle_vertices (E.triangle_noncollinear xp xq pq) a b c

end TrianglePlacement

section TriangleGluing

private theorem turn_four (o a b c d : ℝ × ℝ) :
    turn o a b * turn o c d =
      turn o a c * turn o b d - turn o a d * turn o b c := by
  unfold turn
  ring

/-- At a glued corner the inner rotation supplies the successor of the first
boundary ray. Every extra outer ray with a noncollinear direction lies after
that successor in the counterclockwise order from the first ray. -/
private theorem inner_successor_before_outer_ray {o p q s w : ℝ × ℝ}
    (pos : 0 < turn o p q)
    (successor : s = q ∨ InCCWSector o p q s)
    (outer : ¬ (0 ≤ turn o p w ∧ 0 ≤ turn o w q)) : InCCWSector o p w s := by
  simp only [InCCWSector, if_pos pos] at successor
  have sp : 0 < turn o p s := successor.elim (fun h ↦ h.symm ▸ pos) (·.1)
  have sq : 0 ≤ turn o s q :=
    successor.elim (fun h ↦ by simp [h, turn_repeat_right]) (fun h ↦ h.2.le)
  by_cases pw : 0 < turn o p w
  · have qw : 0 < turn o q w := by
      rw [turn_swap]
      exact neg_pos.mpr (lt_of_not_ge (fun h ↦ outer ⟨pw.le, h⟩))
    have identity := turn_four o p q s w
    rw [turn_swap o s q] at identity
    have sw : 0 < turn o s w := (mul_pos_iff_of_pos_left pos).mp
      (by linarith [mul_pos sp qw, mul_nonneg pw.le sq])
    simp [InCCWSector, pw, sp, sw]
  · have neg : turn o s p < 0 := by rw [turn_swap]; linarith
    simpa [InCCWSector, pw] using fun h : 0 ≤ turn o w s ∧ 0 ≤ turn o s p ↦
      (not_le_of_gt neg) h.2

/-- At the other boundary ray the outer rotation supplies the successor.
An inner ray cannot intervene before that successor. -/
private theorem outer_successor_before_inner_ray {o p q s w : ℝ × ℝ}
    (pos : 0 < turn o p q)
    (successor : s = p ∨ InCCWSector o q p s)
    (inner : InCCWSector o p q w) : InCCWSector o q w s := by
  have qp : ¬ 0 < turn o q p := by rw [turn_swap]; linarith
  simp only [InCCWSector, if_pos pos] at inner
  simp only [InCCWSector, if_neg qp] at successor
  have qw : turn o q w < 0 := by rw [turn_swap]; linarith [inner.2]
  simp only [InCCWSector, if_neg (not_lt_of_ge qw.le)]
  intro h
  rcases successor with same | outer
  · have hw := h.1
    rw [same, turn_swap o p w] at hw
    linarith [inner.1]
  · have ps : turn o p s < 0 := lt_of_not_ge (fun le ↦ outer ⟨le, h.2⟩)
    have qs : turn o q s ≤ 0 := by rw [turn_swap]; linarith [h.2]
    have identity := turn_four o p q w s
    linarith [mul_nonneg pos.le h.1, mul_nonpos_of_nonneg_of_nonpos inner.1.le qs,
      mul_pos_of_neg_of_neg ps qw]

private theorem linePoint_zero (a b : ℝ × ℝ) : linePoint a b 0 = a := by simp [linePoint]
private theorem linePoint_one (a b : ℝ × ℝ) : linePoint a b 1 = b := by simp [linePoint]

/-- Two different edges at the same vertex cannot run along the same ray. -/
theorem spoke_parameter_neg {point : V → ℝ × ℝ} (inj : Function.Injective point)
    (intersection : EdgeIntersection G point) {x p w : V}
    (xp : G.Adj x p) (xw : G.Adj x w) (different : w ≠ p) {t : ℝ}
    (hw : point w = linePoint (point x) (point p) t) : t < 0 := by
  by_contra! nonneg
  have differentEdges : DistinctEdges x p x w :=
    ⟨fun h ↦ different h.2.symm, fun h ↦ xw.ne h.1⟩
  rcases le_or_gt t 1 with hle | hgt
  · have hit : linePoint (point x) (point p) t =
        linePoint (point x) (point w) 1 := by rwa [linePoint_one, eq_comm]
    obtain ⟨j, hj, _, hpoint⟩ := intersection xp xw differentEdges
      ⟨nonneg, hle⟩ (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩) hit
    have wj := inj (hw.trans hpoint)
    exact hj.elim (fun h ↦ xw.ne (wj.trans h).symm) (fun h ↦ different (wj.trans h))
  · have tp : 0 < t := zero_lt_one.trans hgt
    have hit : linePoint (point x) (point p) 1 =
        linePoint (point x) (point w) (1 / t) := by
      rw [linePoint_one, hw]
      apply Prod.ext <;> simp only [linePoint] <;> field_simp [tp.ne'] <;> ring
    obtain ⟨j, _, hj, hpoint⟩ := intersection xp xw differentEdges
      (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩)
      (show 1 / t ∈ Icc 0 1 from ⟨by positivity, (div_le_one tp).mpr hgt.le⟩) hit
    rw [linePoint_one] at hpoint
    have pj := inj hpoint
    exact hj.elim (fun h ↦ xp.ne (pj.trans h).symm) (fun h ↦ different (pj.trans h).symm)

private theorem outside_closed_corner (E : StraightLineRotation G rot) {x p q w : V}
    (xp : G.Adj x p) (xq : G.Adj x q) (pq : G.Adj p q) (xw : G.Adj x w)
    (off : OffTriangle x p q w) (pos : 0 < turn (E.point x) (E.point p) (E.point q))
    (outside : ¬ Inside (E.point x) (E.point p) (E.point q) (E.point w)) :
    ¬ (0 ≤ turn (E.point x) (E.point p) (E.point w) ∧
      0 ≤ turn (E.point x) (E.point w) (E.point q)) := by
  intro ⟨left, right⟩
  have left' : 0 < turn (E.point x) (E.point p) (E.point w) := by
    refine lt_of_le_of_ne left (fun zero ↦ ?_)
    obtain ⟨t, hw⟩ := collinear_parameter (fun eq ↦ xp.ne (E.injective eq)) zero.symm
    have eq : turn (E.point x) (E.point w) (E.point q) =
        t * turn (E.point x) (E.point p) (E.point q) := by
      rw [hw]
      unfold linePoint turn
      ring
    exact (not_lt_of_ge right) (eq ▸ mul_neg_of_neg_of_pos
      (spoke_parameter_neg E.injective E.intersection xp xw off.2.1 hw) pos)
  have right' : 0 < turn (E.point x) (E.point w) (E.point q) := by
    by_contra! zero
    have zy : turn (E.point x) (E.point q) (E.point w) = 0 := by
      rw [turn_swap]
      linarith
    obtain ⟨t, hw⟩ := collinear_parameter (fun eq ↦ xq.ne (E.injective eq)) zy
    rw [hw, turn_line, turn_repeat, mul_zero, zero_add] at left
    exact (not_lt_of_ge left) (mul_neg_of_neg_of_pos
      (spoke_parameter_neg E.injective E.intersection xq xw off.2.2 hw) pos)
  apply outside
  apply inside_of_corner E xp xq pq xw off pos left'
  rw [← turn_cycle (E.point q) (E.point x) (E.point w)]
  exact right'

private theorem triangle_turns_nonneg {a b c w : ℝ × ℝ} (pos : 0 < turn a b c)
    (loc : Inside a b c w ∨ w = a ∨ w = b ∨ w = c) :
    0 ≤ turn a b w ∧ 0 ≤ turn b c w ∧ 0 ≤ turn c a w := by
  have p := pos.le
  have p' : 0 ≤ turn b c a := by rwa [turn_cycle]
  have p'' : 0 ≤ turn c a b := by rwa [← turn_cycle c a b]
  rcases loc with h | h | h | h
  · exact ⟨h.1.le, h.2.1.le, h.2.2.le⟩
  · subst w; simpa [turn_repeat, turn_repeat_right] using p'
  · subst w; simpa [turn_repeat, turn_repeat_right] using p''
  · subst w; simpa [turn_repeat, turn_repeat_right] using p

private theorem inside_open_segment {a b c u v : ℝ × ℝ} (pos : 0 < turn a b c)
    (hu : Inside a b c u ∨ u = a ∨ u = b ∨ u = c)
    (hv : Inside a b c v ∨ v = a ∨ v = b ∨ v = c)
    (strict : Inside a b c u ∨ Inside a b c v) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    Inside a b c (linePoint u v t) := by
  have left := triangle_turns_nonneg pos hu
  have right := triangle_turns_nonneg pos hv
  have step {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (h : 0 < r ∨ 0 < s) :
      0 < (1 - t) * r + t * s := by
    rcases h with h | h
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht.2) h) (mul_nonneg ht.1.le hs)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2.le) hr) (mul_pos ht.1 h)
  simp only [Inside, turn_line]
  exact ⟨step left.1 right.1 (strict.imp (·.1) (·.1)),
    step left.2.1 right.2.1 (strict.imp (·.2.1) (·.2.1)),
    step left.2.2 right.2.2 (strict.imp (·.2.2) (·.2.2))⟩

/-- In a straight-line drawing, at a counterclockwise triangle corner an
extra spoke is strictly inside the triangle exactly when it belongs to the
open angular sector between the two boundary spokes. -/
theorem StraightLineRotation.inside_iff_corner_sector (E : StraightLineRotation G rot)
    {x p q w : V} (xp : G.Adj x p) (xq : G.Adj x q) (pq : G.Adj p q) (xw : G.Adj x w)
    (hw : OffTriangle x p q w) (pos : 0 < turn (E.point x) (E.point p) (E.point q)) :
    Inside (E.point x) (E.point p) (E.point q) (E.point w) ↔
      InCCWSector (E.point x) (E.point p) (E.point q) (E.point w) := by
  rw [InCCWSector, if_pos pos, turn_cycle (E.point q) (E.point x) (E.point w)]
  exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ inside_of_corner E xp xq pq xw hw pos h.1 h.2⟩

/-- At an aligned boundary corner retain the inner successor of the first
triangle ray and the outer successor of the second. A spoke from the other
piece cannot intervene in either step. -/
theorem boundary_successors_splice {W : Type*} {H : SimpleGraph W}
    {rotI : ∀ v, Equiv.Perm (H.neighborSet v)}
    (outer : StraightLineRotation G rot) (inner : StraightLineRotation H rotI)
    {x p q : V} {ix ip iq : W}
    (xp : G.Adj x p) (xq : G.Adj x q) (pq : G.Adj p q)
    (xip : H.Adj ix ip) (xiq : H.Adj ix iq) (ipq : H.Adj ip iq)
    (hx : inner.point ix = outer.point x) (hp : inner.point ip = outer.point p)
    (hq : inner.point iq = outer.point q)
    (pos : 0 < turn (outer.point x) (outer.point p) (outer.point q)) :
    (∀ {w : V}, G.Adj x w → OffTriangle x p q w →
      ¬ Inside (outer.point x) (outer.point p) (outer.point q) (outer.point w) →
      turn (outer.point x) (outer.point p) (outer.point w) ≠ 0 →
      InCCWSector (outer.point x) (outer.point p) (outer.point w)
        (inner.point (rotI ix ⟨ip, xip⟩))) ∧
    (∀ {w : W}, H.Adj ix w → OffTriangle ix ip iq w →
      Inside (inner.point ix) (inner.point ip) (inner.point iq) (inner.point w) →
      InCCWSector (outer.point x) (outer.point q) (inner.point w)
        (outer.point (rot x ⟨q, xq⟩))) := by
  have ipos : 0 < turn (inner.point ix) (inner.point ip) (inner.point iq) := by
    rwa [hx, hp, hq]
  constructor
  · intro w xw off outside _
    apply inner_successor_before_outer_ray pos _
      (outside_closed_corner outer xp xq pq xw off pos outside)
    by_cases h : rotI ix ⟨ip, xip⟩ = ⟨iq, xiq⟩
    · exact Or.inl (by rw [h]; exact hq)
    · have sector := inner.angular ix ⟨ip, xip⟩ ⟨iq, xiq⟩ ipos.ne' h
      exact Or.inr (by simpa only [hx, hp, hq] using sector)
  · intro w xw off inside
    have sector := (inner.inside_iff_corner_sector xip xiq ipq xw off ipos).mp inside
    rw [hx, hp, hq] at sector
    apply outer_successor_before_inner_ray pos _ sector
    by_cases h : rot x ⟨q, xq⟩ = ⟨p, xp⟩
    · exact Or.inl (by rw [h])
    · have ne : turn (outer.point x) (outer.point q) (outer.point p) ≠ 0 := by
        rw [turn_swap]
        exact neg_ne_zero.mpr pos.ne'
      exact Or.inr (outer.angular x ⟨q, xq⟩ ⟨p, xp⟩ ne h)

/-- Align an inner straight-line drawing with an outer one along a common
triangle. All inner vertices off the boundary are strictly inside their
triangle, and the outer drawing leaves the open triangle free. The combined
coordinates give an injective noncrossing drawing of the whole graph. -/
theorem exists_glued_triangle_drawing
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
    ∃ (F : StraightLineRotation (G.induce I) innerRot) (point : V → ℝ × ℝ),
      (∀ w : O, point w.val = outer.point w) ∧ (∀ w : I, point w.val = F.point w) ∧
      (∀ w : I, OffTriangle x p q w.val →
        Inside (outer.point ox) (outer.point op) (outer.point oq) (F.point w)) ∧
      Function.Injective point ∧ EdgeIntersection G point := by
  dsimp only
  intro opos ipos innerInside outerOutside outerEdges
  let ox : O := ⟨x, ((boundary x).mpr (Or.inl rfl)).1⟩
  let op : O := ⟨p, ((boundary p).mpr (Or.inr (Or.inl rfl))).1⟩
  let oq : O := ⟨q, ((boundary q).mpr (Or.inr (Or.inr rfl))).1⟩
  let ix : I := ⟨x, ((boundary x).mpr (Or.inl rfl)).2⟩
  let ip : I := ⟨p, ((boundary p).mpr (Or.inr (Or.inl rfl))).2⟩
  let iq : I := ⟨q, ((boundary q).mpr (Or.inr (Or.inr rfl))).2⟩
  let a := outer.point ox
  let b := outer.point op
  let c := outer.point oq
  let α := inner.point ix
  let β := inner.point ip
  let γ := inner.point iq
  have scale : 0 < turn a b c / turn α β γ := div_pos opos ipos
  let F := inner.placeOnTriangle α β γ a b c scale
  obtain ⟨ex, ep, eq⟩ := placeTriangle_vertices ipos.ne' a b c
  have agreeX : F.point ix = a := ex
  have agreeP : F.point ip = b := ep
  have agreeQ : F.point iq = c := eq
  have alignedInside (w : I) (h : OffTriangle x p q w.val) : Inside a b c (F.point w) := by
    rw [← agreeX, ← agreeP, ← agreeQ]
    change Inside (placeTriangle α β γ a b c α) (placeTriangle α β γ a b c β)
      (placeTriangle α β γ a b c γ) (placeTriangle α β γ a b c (inner.point w))
    have nonzero : turn α β γ ≠ 0 := ipos.ne'
    have h' : Inside α β γ (inner.point w) := innerInside w h
    simpa only [Inside, turn_placeTriangle nonzero, mul_pos_iff_of_pos_left scale] using h'
  have agree {w : V} (ho : w ∈ O) (hi : w ∈ I) :
      outer.point ⟨w, ho⟩ = F.point ⟨w, hi⟩ := by
    rcases (boundary w).mp ⟨ho, hi⟩ with rfl | rfl | rfl
    · exact agreeX.symm
    · exact agreeP.symm
    · exact agreeQ.symm
  let point (w : V) := if h : w ∈ O then outer.point ⟨w, h⟩
    else F.point ⟨w, (cover w).resolve_left h⟩
  have out (w : O) : point w.val = outer.point w := dif_pos w.property
  have inn (w : I) : point w.val = F.point w := by
    by_cases h : w.val ∈ O
    · exact (dif_pos h).trans (agree h w.property)
    · exact dif_neg h
  have inInner {w : V} (h : w ∉ O) : Inside a b c (point w) := by
    have hi := (cover w).resolve_left h
    rw [inn ⟨w, hi⟩]
    apply alignedInside
    change OffTriangle x p q w
    exact ⟨fun e ↦ h (e.symm ▸ ox.property), fun e ↦ h (e.symm ▸ op.property),
      fun e ↦ h (e.symm ▸ oq.property)⟩
  have injective : Function.Injective point := by
    intro u v h
    by_cases uO : u ∈ O <;> by_cases vO : v ∈ O
    · exact congrArg Subtype.val (outer.injective ((out ⟨u, uO⟩).symm.trans
        (h.trans (out ⟨v, vO⟩))))
    · exact (outerOutside ⟨u, uO⟩ (((out ⟨u, uO⟩).symm.trans h).symm ▸ inInner vO)).elim
    · exact (outerOutside ⟨v, vO⟩ ((h.trans (out ⟨v, vO⟩)) ▸ inInner uO)).elim
    · let ui : I := ⟨u, (cover u).resolve_left uO⟩
      let vi : I := ⟨v, (cover v).resolve_left vO⟩
      exact congrArg Subtype.val (F.injective ((inn ui).symm.trans (h.trans (inn vi))))
  refine ⟨F, point, out, inn, alignedInside, injective, ?_⟩
  · intro u v w z uv wz distinct s t hs ht h
    let hit (u v w z : V) (s t : ℝ) := ∃ j, (j = u ∨ j = v) ∧ (j = w ∨ j = z) ∧
      linePoint (point u) (point v) s = point j
    change hit u v w z s t
    have outHit {u v w z : V} {s t : ℝ} (hu : u ∈ O ∧ v ∈ O) (hw : w ∈ O ∧ z ∈ O)
        (uv : G.Adj u v) (wz : G.Adj w z) (distinct : DistinctEdges u v w z)
        (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1)
        (h : linePoint (point u) (point v) s = linePoint (point w) (point z) t) :
        hit u v w z s t := by
      rw [out ⟨u, hu.1⟩, out ⟨v, hu.2⟩, out ⟨w, hw.1⟩, out ⟨z, hw.2⟩] at h
      obtain ⟨j, hj, hj', he⟩ := outer.intersection
        (show (G.induce O).Adj ⟨u, hu.1⟩ ⟨v, hu.2⟩ from uv)
        (show (G.induce O).Adj ⟨w, hw.1⟩ ⟨z, hw.2⟩ from wz)
        ⟨fun h ↦ distinct.1 ⟨congrArg Subtype.val h.1, congrArg Subtype.val h.2⟩,
          fun h ↦ distinct.2 ⟨congrArg Subtype.val h.1, congrArg Subtype.val h.2⟩⟩ hs ht h
      exact ⟨j.val, hj.imp (congrArg Subtype.val) (congrArg Subtype.val),
        hj'.imp (congrArg Subtype.val) (congrArg Subtype.val),
        by rwa [out ⟨u, hu.1⟩, out ⟨v, hu.2⟩, out j]⟩
    have mixed {u v w z : V} {s t : ℝ} (hu : u ∈ I ∧ v ∈ I) (hw : w ∈ O ∧ z ∈ O)
        (uv : G.Adj u v) (wz : G.Adj w z) (distinct : DistinctEdges u v w z)
        (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1)
        (h : linePoint (point u) (point v) s = linePoint (point w) (point z) t) :
        hit u v w z s t := by
      have empty : ¬ Inside a b c (linePoint (point u) (point v) s) := by
        rw [h, out ⟨w, hw.1⟩, out ⟨z, hw.2⟩]
        exact outerEdges (show (G.induce O).Adj ⟨w, hw.1⟩ ⟨z, hw.2⟩ from wz) t ht
      by_cases allOut : u ∈ O ∧ v ∈ O
      · exact outHit allOut hw uv wz distinct hs ht h
      have loc (r : V) (atI : r ∈ I) :
          Inside a b c (point r) ∨ point r = a ∨ point r = b ∨ point r = c := by
        by_cases atO : r ∈ O
        · rcases (boundary r).mp ⟨atO, atI⟩ with rfl | rfl | rfl
          · exact Or.inr (Or.inl (out ox))
          · exact Or.inr (Or.inr (Or.inl (out op)))
          · exact Or.inr (Or.inr (Or.inr (out oq)))
        · exact Or.inl (inInner atO)
      have endHit (j : V) (hj : j ∈ I) (atEnd : j = u ∨ j = v)
          (he : linePoint (point u) (point v) s = point j) : hit u v w z s t := by
        have jO : j ∈ O := by
          by_contra no
          exact empty (he.symm ▸ inInner no)
        have triangleEdge {i k : V} (hi : i ∈ O) (hk : k ∈ O) (ik : G.Adj i k)
            (start : i = j) : hit u v w z s t := by
          have he' : linePoint (point i) (point k) 0 = linePoint (point w) (point z) t := by
            rw [linePoint_zero, start, ← he, h]
          refine ⟨j, atEnd, ?_, he⟩
          by_cases hj : j = w ∨ j = z
          · exact hj
          have different : DistinctEdges i k w z :=
            ⟨fun h ↦ hj (Or.inl (start.symm.trans h.1)),
              fun h ↦ hj (Or.inr (start.symm.trans h.1))⟩
          obtain ⟨l, _, hl', same⟩ :=
            outHit ⟨hi, hk⟩ hw ik wz different ⟨le_rfl, zero_le_one⟩ ht he'
          have samePoint : point l = point j := by simpa [linePoint_zero, start] using same.symm
          exact injective samePoint ▸ hl'
        rcases (boundary j).mp ⟨jO, hj⟩ with rfl | rfl | rfl
        · exact triangleEdge ox.property op.property xp rfl
        · exact triangleEdge op.property oq.property pq rfl
        · exact triangleEdge oq.property ox.property xq.symm rfl
      rcases eq_or_lt_of_le hs.1 with h0 | s0
      · exact endHit u hu.1 (Or.inl rfl) (by rw [← h0, linePoint_zero])
      rcases lt_or_eq_of_le hs.2 with s1 | h1
      · have strict : Inside a b c (point u) ∨ Inside a b c (point v) := by
          by_cases uO : u ∈ O
          · exact Or.inr (inInner (fun vO ↦ allOut ⟨uO, vO⟩))
          · exact Or.inl (inInner uO)
        exact (empty (inside_open_segment opos (loc u hu.1) (loc v hu.2) strict ⟨s0, s1⟩)).elim
      · exact endHit v hu.2 (Or.inr rfl) (by rw [h1, linePoint_one])
    rcases edges uv with hu | hu <;> rcases edges wz with hw | hw
    · exact outHit hu hw uv wz distinct hs ht h
    · have rev : DistinctEdges w z u v :=
        ⟨fun h ↦ distinct.1 ⟨h.1.symm, h.2.symm⟩,
          fun h ↦ distinct.2 ⟨h.2.symm, h.1.symm⟩⟩
      obtain ⟨j, hj, hj', he⟩ := mixed hw hu wz uv rev ht hs h.symm
      exact ⟨j, hj', hj, h.trans he⟩
    · exact mixed hu hw uv wz distinct hs ht h
    · rw [inn ⟨u, hu.1⟩, inn ⟨v, hu.2⟩, inn ⟨w, hw.1⟩, inn ⟨z, hw.2⟩] at h
      obtain ⟨j, hj, hj', he⟩ := F.intersection
        (show (G.induce I).Adj ⟨u, hu.1⟩ ⟨v, hu.2⟩ from uv)
        (show (G.induce I).Adj ⟨w, hw.1⟩ ⟨z, hw.2⟩ from wz)
        ⟨fun h ↦ distinct.1 ⟨congrArg Subtype.val h.1, congrArg Subtype.val h.2⟩,
          fun h ↦ distinct.2 ⟨congrArg Subtype.val h.1, congrArg Subtype.val h.2⟩⟩ hs ht h
      exact ⟨j.val, hj.imp (congrArg Subtype.val) (congrArg Subtype.val),
        hj'.imp (congrArg Subtype.val) (congrArg Subtype.val),
        by rwa [inn ⟨u, hu.1⟩, inn ⟨v, hu.2⟩, inn j]⟩

end TriangleGluing

end Erdos64.PlanarSixHub
