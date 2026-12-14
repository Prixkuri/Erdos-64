import Mathlib.Tactic
import Mathlib.Tactic.Eval

/-!
# The weighted three-port base graph

The vertices are the little triangles in the six-fold subdivision of the
twenty oriented icosahedron faces, in the order of `eg64_weighted_plane_verify.py`.
Each slot is the side opposite the corresponding one of the three corners.
-/

namespace Erdos64.PlanarSixHub
namespace PortCertificate

/-- The turn weights in the order of the four disjuncts of `DominatesPortThreshold`. -/
def turnWeights : Fin 4 → ℕ × ℕ × ℕ
  | 0 => (3, 6, 8)
  | 1 => (4, 6, 7)
  | 2 => (4, 5, 8)
  | 3 => (2, 8, 9)

/-- The lexicographic ordering of the six permutations of the sorted weights. -/
def permuteTurns (k : Nat) (w : Nat × Nat × Nat) : Nat × Nat × Nat :=
  let (a, b, c) := w
  match k with
  | 0 => (a, b, c)
  | 1 => (a, c, b)
  | 2 => (b, a, c)
  | 3 => (b, c, a)
  | 4 => (c, a, b)
  | _ => (c, b, a)

private def word (r : Fin 4) : Array Nat :=
  if r = 2 then
    #[4, 5, 5, 4, 5, 4, 5, 5, 5, 2, 0, 1, 1, 3, 3, 4, 4, 4,
      0, 2, 1, 3, 3, 0, 0, 0, 2, 1, 3, 0, 2, 2, 1, 1, 2, 3]
  else
    #[5, 2, 4, 1, 2, 5, 3, 1, 3, 1, 2, 0, 2, 5, 5, 5, 2, 2,
      5, 0, 0, 1, 1, 1, 2, 2, 1, 5, 2, 1, 5, 4, 3, 5, 4, 1]

/-- At vertex `v`, component `j` is the turn omitting side `j`. -/
def localTurns (r : Fin 4) (v : Nat) : Nat × Nat × Nat :=
  permuteTurns (word r)[v % 36]! (turnWeights r)

/-- Read a triple in side-slot order, from zero to two. -/
def slotWeight (w : Nat × Nat × Nat) (j : Nat) : Nat :=
  if j = 0 then w.1 else if j = 1 then w.2.1 else w.2.2

/-- The doubled half-edge weights belonging to turns omitting the three slots. -/
def halfWeights (w : Nat × Nat × Nat) : Nat × Nat × Nat :=
  let (a, b, c) := w
  let total := a + b + c
  (total - 2 * a, total - 2 * b, total - 2 * c)

theorem halfWeights_pos (r : Fin 4) (k : Fin 6) :
    let h := halfWeights (permuteTurns k (turnWeights r))
    0 < h.1 ∧ 0 < h.2.1 ∧ 0 < h.2.2 := by
  fin_cases r <;> fin_cases k <;> decide

theorem halfWeights_turn (r : Fin 4) (k : Fin 6) (i j : Fin 3) (different : i ≠ j) :
    let w := permuteTurns k (turnWeights r)
    slotWeight (halfWeights w) i + slotWeight (halfWeights w) j =
      2 * slotWeight w (3 - i - j) := by
  fin_cases r <;> fin_cases k <;> fin_cases i <;> fin_cases j <;>
    first | contradiction | decide

private def faces : List (Nat × Nat × Nat) :=
  (List.range 5).flatMap fun i ↦
    let a := 1 + i
    let b := 1 + (i + 1) % 5
    let c := 6 + i
    let d := 6 + (i + 1) % 5
    [(0, a, b), (b, a, c), (b, c, d), (11, d, c)]

private def littleCells : List ((Nat × Nat) × (Nat × Nat) × (Nat × Nat)) :=
  (List.range 6).flatMap fun i ↦
    (List.range (6 - i)).flatMap fun j ↦
      ((i, j), (i + 1, j), (i, j + 1)) ::
        (if i + j + 2 ≤ 6 then [((i + 1, j), (i + 1, j + 1), (i, j + 1))] else [])

/-- Base-7 encoding of the barycentric coefficients indexed by the twelve original
vertices. Along a common macro edge it is independent of which face supplies the point. -/
private def pointKey (face : Nat × Nat × Nat) (point : Nat × Nat) : Nat :=
  (6 - point.1 - point.2) * 7 ^ face.1 + point.1 * 7 ^ face.2.1 + point.2 * 7 ^ face.2.2

private def sideKey (a b : Nat) : Nat × Nat := (min a b, max a b)

/-- The unordered endpoints of the side opposite corner `j` of triangle `v`. -/
def geometricSide (v j : Nat) : Nat × Nat :=
  let face := faces[v / 36]!
  let (a, b, c) := littleCells[v % 36]!
  let (x, y, z) := (pointKey face a, pointKey face b, pointKey face c)
  if j = 0 then sideKey y z else if j = 1 then sideKey z x else sideKey x y

private def sides : List ((Nat × Nat) × Nat) :=
  ((faces.flatMap fun face ↦ littleCells.map fun (a, b, c) ↦
    (pointKey face a, pointKey face b, pointKey face c)).zipIdx).flatMap
    fun ((a, b, c), v) ↦ [(sideKey b c, 3 * v), (sideKey c a, 3 * v + 1),
      (sideKey a b, 3 * v + 2)]

private def pairSides : List ((Nat × Nat) × Nat) → Option (List (Nat × Nat))
  | [] => some []
  | (s, a) :: (t, b) :: rest =>
    if s = t ∧ (rest.head?).all (fun x ↦ x.1 != s) then
      ((a, b) :: (b, a) :: ·) <$> pairSides rest
    else none
  | _ => none

private def sortWithFuel (le : α → α → Bool) : Nat → List α → List α
  | 0, xs => xs
  | _ + 1, [] => []
  | fuel + 1, x :: xs =>
    let (lo, hi) := xs.partition (fun y ↦ !le x y)
    sortWithFuel le fuel lo ++ x :: sortWithFuel le fuel hi

/-- The array pairs the 2160 side slots. A slot is encoded as `3 * vertex + side`. -/
def pairedSlots : Option (Array Nat) := do
  let pairs ← pairSides (sortWithFuel (fun a b ↦
    a.1.1 < b.1.1 || (a.1.1 == b.1.1 && a.1.2 ≤ b.1.2)) 2160 sides)
  pure ((sortWithFuel (fun a b ↦ a.1 ≤ b.1) 2160 pairs).map Prod.snd).toArray

private def vertexArcs (slots : Array Nat) (r : Fin 4) (v : Nat) :
    List (Nat × Nat) :=
  let h := halfWeights (localTurns r v)
  (List.range 3).map fun j ↦
    let slot := slots[3 * v + j]!
    let u := slot / 3
    (u, slotWeight h j + slotWeight (halfWeights (localTurns r u)) (slot % 3))

/-- Each directed arc stores its destination and doubled weight. -/
def weightedArcs (slots : Array Nat) (r : Fin 4) : Array (List (Nat × Nat)) :=
  ((List.range 720).map (vertexArcs slots r)).toArray

/-- A nonempty route to `root`, with no immediate reversal at intermediate
vertices. The second-to-last vertex of the prefix is `prev`. -/
inductive ReturnRoute (arcs : Nat → List (Nat × Nat)) (root : Nat) :
    Nat → Nat → Nat → Nat → Prop
  | last {prev u cost} (edge : (root, cost) ∈ arcs u) (forward : root ≠ prev) :
      ReturnRoute arcs root prev u 1 cost
  | more {prev u v weight steps cost}
      (edge : (v, weight) ∈ arcs u) (forward : v ≠ prev) (notRoot : v ≠ root)
      (tail : ReturnRoute arcs root u v steps cost) :
      ReturnRoute arcs root prev u (steps + 1) (weight + cost)

private def noReturn (arcs : Nat → List (Nat × Nat)) (root : Nat) :
    Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => true
  | fuel + 1, prev, u, budget => (arcs u).all fun (v, weight) ↦
      if v = prev ∨ budget < weight then true
      else if v = root then false
      else noReturn arcs root fuel u v (budget - weight)

private theorem ReturnRoute.noReturn_eq_false {arcs root prev u steps cost}
    (p : ReturnRoute arcs root prev u steps cost) {fuel budget}
    (size : steps ≤ fuel) (afford : cost ≤ budget) :
    noReturn arcs root fuel prev u budget = false := by
  induction p generalizing fuel budget with
  | last edge forward =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      apply Bool.eq_false_of_not_eq_true
      intro h
      rw [noReturn] at h
      simpa [noReturn, forward, Nat.not_lt.mpr afford] using List.all_eq_true.mp h _ edge
  | @more prev u v weight steps cost edge forward notRoot tail ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      apply Bool.eq_false_of_not_eq_true
      intro h
      rw [noReturn] at h
      have ht := List.all_eq_true.mp h _ edge
      have ht' : noReturn arcs root fuel u v (budget - weight) = true := by
        simpa [forward, notRoot, show ¬ budget < weight by omega] using ht
      rw [ih (by omega) (by omega)] at ht'
      contradiction

private def noShortReturn (arcs : Nat → List (Nat × Nat)) (root : Nat) : Bool :=
  (arcs root).all fun (first, weight) ↦
    root ≠ first && (65 < weight || noReturn arcs root 32 root first (65 - weight))

private def slots : Array Nat := pairedSlots.getD #[]

private def packed (r : Fin 4) : Array Nat :=
  let arcs := weightedArcs slots r
  ((List.range 20).map fun face ↦
    ((List.range 36).flatMap fun i ↦ arcs[36 * face + i]!).foldr
      (fun (v, w) rest ↦ v + 1024 * w + 65536 * rest) 0).toArray

private def cachedPacked : Fin 4 → Array Nat
  | 0 => eval% packed 0
  | 1 => eval% packed 1
  | 2 => eval% packed 2
  | 3 => eval% packed 3

private def packedRow (data : Array Nat) (v : Nat) : List (Nat × Nat) :=
  let row := data[v / 36]! / 65536 ^ (3 * (v % 36))
  let entry (digit : Nat) := (digit % 1024, (digit / 1024) % 64)
  [entry row, entry (row / 65536), entry (row / 4294967296)]

private def boundsCheck (arcs : Nat → List (Nat × Nat)) (root : Nat) : Bool :=
  (arcs root).all fun (v, weight) ↦ v < 720 && 2 ≤ weight

private theorem arc_bounds {arcs : Nat → List (Nat × Nat)} {u v weight : Nat}
    (checked : boundsCheck arcs u = true) (edge : (v, weight) ∈ arcs u) :
    v < 720 ∧ 2 ≤ weight := by
  simpa using List.all_eq_true.mp checked (v, weight) edge

private theorem ReturnRoute.steps_le_of_checked {arcs root prev u steps cost}
    (p : ReturnRoute arcs root prev u steps cost) (inRange : u < 720)
    (checked : ∀ v < 720, boundsCheck arcs v = true) :
    2 * steps ≤ cost := by
  induction p with
  | last edge forward => exact (arc_bounds (checked _ inRange) edge).2
  | more edge forward notRoot tail ih =>
    obtain ⟨hv, hw⟩ := arc_bounds (checked _ inRange) edge
    have := ih hv
    omega

/-- A checked table excludes every nonbacktracking closed route of doubled weight
at most 65. The row check also validates closure and the positive weight bound
used to make the search finite. -/
private theorem return_lower_bound {arcs root first weight steps cost}
    (checked : ∀ v < 720, boundsCheck arcs v = true)
    (checkedRoot : noShortReturn arcs root = true)
    (hr : root < 720) (edge : (first, weight) ∈ arcs root)
    (tail : ReturnRoute arcs root root first steps cost) :
    66 ≤ weight + cost := by
  have hf := arc_bounds (checked _ hr) edge
  have stepsBound := tail.steps_le_of_checked hf.1 checked
  by_contra! short
  have found := List.all_eq_true.mp checkedRoot _ edge
  have noTail : noReturn arcs root 32 root first (65 - weight) = true := by
    simpa [show ¬ 65 < weight by omega] using (Bool.and_eq_true_iff.mp found).2
  rw [tail.noReturn_eq_false (by omega) (by omega)] at noTail
  contradiction

/-- The precomputed rows of the four weighted tables, in subdivision order. -/
def baseArcs (r : Fin 4) (v : Nat) : List (Nat × Nat) :=
  packedRow (cachedPacked r) v

private def matchesGeometry (r : Fin 4) (v : Nat) : Bool :=
  let row := baseArcs r v
  let u := row[0]!.1
  let w := row[1]!.1
  let x := row[2]!.1
  u != w && u != x && w != x &&
    (List.range 3).all fun j ↦
      let (dest, cost) := row[j]!
      (List.range 3).any fun k ↦
        (baseArcs r dest)[k]! == (v, cost) &&
          geometricSide v j == geometricSide dest k &&
          cost == slotWeight (halfWeights (localTurns r v)) j +
            slotWeight (halfWeights (localTurns r dest)) k

-- Moving back one of the five equal blocks of four icosahedron faces.
private def rotateVertex (v : Nat) : Nat := (v + 576) % 720

private def checkFace (r : Fin 4) (face : Fin 20) : Bool :=
  (List.range 36).all fun i ↦
    let v := 36 * face + i
    boundsCheck (baseArcs r) v && matchesGeometry r v &&
      baseArcs r (rotateVertex v) == (baseArcs r v).map (fun (u, w) ↦ (rotateVertex u, w))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_all_faces (r : Fin 4) (face : Fin 20) : checkFace r face = true := by
  fin_cases r <;> fin_cases face <;> decide +kernel

private theorem baseArcs_checks (r : Fin 4) (v : Nat) (hv : v < 720) :
    (boundsCheck (baseArcs r) v = true ∧ matchesGeometry r v = true) ∧
      baseArcs r (rotateVertex v) = (baseArcs r v).map (fun (u, w) ↦ (rotateVertex u, w)) := by
  let face : Fin 20 := ⟨v / 36, by omega⟩
  have h := List.all_eq_true.mp (check_all_faces r face) (v % 36)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  simpa only [face, Nat.div_add_mod, Bool.and_eq_true_iff, beq_iff_eq] using h

theorem baseArcs_weight_bounds (r : Fin 4) {v u w : Nat} (hv : v < 720)
    (edge : (u, w) ∈ baseArcs r v) : u < 720 ∧ 2 ≤ w :=
  arc_bounds (baseArcs_checks r v hv).1.1 edge

/-- Each listed arc is paired to a reverse arc across the same geometric side
and its doubled cost is the sum of the two corresponding half-edge costs. -/
theorem baseArcs_geometry (r : Fin 4) {v j : Nat} (hv : v < 720) (hj : j < 3) :
    let (dest, cost) := (baseArcs r v)[j]!
    ∃ k < 3, (baseArcs r dest)[k]! = (v, cost) ∧
      geometricSide v j = geometricSide dest k ∧
      cost = slotWeight (halfWeights (localTurns r v)) j +
        slotWeight (halfWeights (localTurns r dest)) k := by
  have h := (Bool.and_eq_true_iff.mp (baseArcs_checks r v hv).1.2).2
  obtain ⟨k, hk, check⟩ := List.any_eq_true.mp (List.all_eq_true.mp h j (List.mem_range.mpr hj))
  exact ⟨k, List.mem_range.mp hk, by simpa [and_assoc] using check⟩

private theorem rotate_arc {r : Fin 4} {v u w : Nat} (hv : v < 720)
    (edge : (u, w) ∈ baseArcs r v) : (rotateVertex u, w) ∈ baseArcs r (rotateVertex v) := by
  rw [(baseArcs_checks r v hv).2]
  exact List.mem_map.mpr ⟨(u, w), edge, rfl⟩

private theorem rotate_ne {v u : Nat} (hv : v < 720) (hu : u < 720) (different : v ≠ u) :
    rotateVertex v ≠ rotateVertex u := by
  unfold rotateVertex
  omega

private theorem ReturnRoute.rotate {r : Fin 4} {root prev u steps cost : Nat}
    (p : ReturnRoute (baseArcs r) root prev u steps cost)
    (hr : root < 720) (hp : prev < 720) (hu : u < 720) :
    ReturnRoute (baseArcs r) (rotateVertex root) (rotateVertex prev) (rotateVertex u) steps cost := by
  induction p with
  | last edge forward => exact .last (rotate_arc hu edge) (rotate_ne hr hp forward)
  | more edge forward notRoot tail ih =>
    have hv := (baseArcs_weight_bounds r hu edge).1
    exact .more (rotate_arc hu edge) (rotate_ne hv hp forward) (rotate_ne hv hr notRoot) (ih hu hv)

private def checkStarts (r : Fin 4) (face : Fin 4) : Bool :=
  (List.range 36).all fun i ↦ noShortReturn (baseArcs r) (36 * face + i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_first_starts (r face : Fin 4) : checkStarts r face = true := by
  fin_cases r <;> fin_cases face <;> decide +kernel

private theorem checked_start (r : Fin 4) {root : Nat} (hr : root < 144) :
    noShortReturn (baseArcs r) root = true := by
  let face : Fin 4 := ⟨root / 36, by omega⟩
  have h := List.all_eq_true.mp (check_first_starts r face) (root % 36)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  simpa only [face, Nat.div_add_mod] using h

/-- The checked base tables have no arc from a vertex to itself. -/
theorem baseArcs_ne (r : Fin 4) {v u w : Nat} (hv : v < 720)
    (edge : (u, w) ∈ baseArcs r v) : v ≠ u := by
  intro same
  subst u
  induction v using Nat.strong_induction_on with
  | h v ih =>
    by_cases small : v < 144
    · have check := List.all_eq_true.mp (checked_start r small) (v, w) edge
      simp at check
    · have smaller : rotateVertex v < v := by
        unfold rotateVertex
        omega
      exact ih (rotateVertex v) smaller (smaller.trans hv) (rotate_arc hv edge)

/-- Any closed nonbacktracking route in one of the four base tables has doubled
weight at least 66, provided its starting vertex is in the base graph. -/
theorem baseArcs_return_lower_bound (r : Fin 4) {root first weight steps cost : Nat}
    (hr : root < 720) (edge : (first, weight) ∈ baseArcs r root)
    (tail : ReturnRoute (baseArcs r) root root first steps cost) :
    66 ≤ weight + cost := by
  induction root using Nat.strong_induction_on generalizing first with
  | h root ih =>
    by_cases small : root < 144
    · exact return_lower_bound (fun v hv ↦ (baseArcs_checks r v hv).1.1)
        (checked_start r small) hr edge tail
    · have smaller : rotateVertex root < root := by
        unfold rotateVertex
        omega
      exact ih (rotateVertex root) smaller (smaller.trans hr) (rotate_arc hr edge)
        (tail.rotate hr hr (baseArcs_weight_bounds r hr edge).1)

/-- Each row has three slots and its destination list has no repetitions. -/
theorem baseArcs_slots (r : Fin 4) {v : Nat} (hv : v < 720) :
    (baseArcs r v).length = 3 ∧ ((baseArcs r v).map Prod.fst).Nodup := by
  have h := (Bool.and_eq_true_iff.mp (baseArcs_checks r v hv).1.2).1
  have shape : ∃ a b c, baseArcs r v = [a, b, c] := ⟨_, _, _, rfl⟩
  obtain ⟨a, b, c, row⟩ := shape
  rw [row] at h ⊢
  simpa [and_assoc, ne_eq] using h

/-- The half-edge identity at any two distinct slots of a concrete row. -/
theorem localHalfWeights_turn (r : Fin 4) (v : Nat) (i j : Fin 3) (ne : i ≠ j) :
    slotWeight (halfWeights (localTurns r v)) i + slotWeight (halfWeights (localTurns r v)) j =
      2 * slotWeight (localTurns r v) (3 - i - j) := by
  let k := (word r)[v % 36]!
  have same : permuteTurns k (turnWeights r) =
      permuteTurns (min k 5) (turnWeights r) := by
    by_cases hk : k < 5
    · rw [min_eq_left hk.le]
    · rw [min_eq_right (by omega)]
      obtain ⟨d, hd⟩ : ∃ d, k = d + 5 := ⟨k - 5, by omega⟩
      rw [hd]
      rfl
  change slotWeight (halfWeights (permuteTurns k (turnWeights r))) i +
    slotWeight (halfWeights (permuteTurns k (turnWeights r))) j =
      2 * slotWeight (permuteTurns k (turnWeights r)) (3 - i - j)
  rw [same]
  exact halfWeights_turn r ⟨min k 5, by omega⟩ i j ne

end PortCertificate
end Erdos64.PlanarSixHub
