import Mathlib.Data.Fin.Basic

namespace Erdos64.SpliceCertificate

private abbrev Graph := Array (List Nat)

private def join (g : Graph) (u v : Nat) : Graph :=
  (g.modify u (v :: ·)).modify v (u :: ·)

private def readGraph6 (input : String) : Graph := Id.run do
  let data := (input.trim.toList.map (fun c => c.toNat - 63)).toArray
  let n := 4096 * data[1]! + 64 * data[2]! + data[3]!
  let mut graph : Graph := Array.replicate n []
  let mut index := 0
  for v in [:n] do
    for u in [:v] do
      if data[4 + index / 6]!.testBit (5 - index % 6) then
        graph := join graph u v
      index := index + 1
  return graph.map List.reverse

private def readChoices (input : String) : Array Nat :=
  (input.trim.toList.map (fun c => c.toNat - '0'.toNat)).toArray

private def base := readGraph6 (include_str "../data/splice-f6-ranked.g6")

private def choices := readChoices (include_str "../data/splice-f6-ranked.choices")

private def base9076 := readGraph6 (include_str "../data/k3_g15_n620.g6")

private def choices9076 := readChoices (include_str "../data/k3_g15_n620.choices")

private def base370 : Graph :=
  let ring := (List.range 30).map fun i => (i, (i + 1) % 30)
  let chords := (List.range 5).flatMap fun k =>
    ([(29, 12), (28, 7), (26, 3)] : List (Nat × Nat)).map fun (u, v) =>
      ((u + 6 * k) % 30, (v + 6 * k) % 30)
  ((ring ++ chords).foldl (fun g (u, v) => join g u v) (Array.replicate 30 [])).map
    List.mergeSort

private def choices370 : Array Nat :=
  (#[1, 5, 0, 5, 3, 1, 4, 5, 2, 2, 4, 4, 4, 3, 0, 5, 5, 4, 1, 3, 3, 2, 5, 3, 2, 5,
    5, 3, 4, 1] : Array Nat).map (· + 2)

private def edges7 : List (Nat × Nat) :=
  [(1, 3), (3, 4), (4, 2), (5, 1), (2, 6), (3, 5), (5, 0), (0, 6), (6, 4)]

private def edges15 : List (Nat × Nat) :=
  edges7 ++ edges7.map (fun (u, v) => (u + 7, v + 7)) ++ [(1, 8), (2, 14), (14, 9)]

private def blockGraph (large : Bool) : Graph :=
  let (n, edges) := if large then (15, edges15) else (7, edges7)
  edges.foldl (fun g (u, v) => join g u v) (Array.replicate n [])

private def paths (g : Graph) (start finish : Nat) : List Nat :=
  visit g.size start [start] 1
where
  visit (fuel atVertex : Nat) (seen : List Nat) (cost : Nat) : List Nat :=
    if atVertex == finish then [cost] else
    match fuel with
    | 0 => []
    | fuel + 1 => (g[atVertex]!.filter fun w => !seen.contains w).flatMap fun w =>
      visit fuel w (w :: seen) (cost + 1)

private def ports (code : Nat) : Array Nat :=
  let large := code ≥ 5
  let (distinguished, other) := if large then (14, [7, 0]) else (0, [1, 2])
  let i := (code - 2) % 3
  (other.take i ++ [distinguished] ++ other.drop i).toArray

private def spectra (code : Nat) : Array (List Nat) :=
  let g := blockGraph (decide (code ≥ 5))
  let p := ports code
  ((List.range 9).map fun j => if j / 3 == j % 3 then [] else
    (paths g p[j / 3]! p[j % 3]!).eraseDups.mergeSort).toArray

private def spectrumTable : Array (Array (List Nat)) :=
  ((List.range 8).map spectra).toArray

private def turn (base : Graph) (choices : Array Nat) (u v w : Nat) : List Nat :=
  let ns := base[v]!
  spectrumTable[choices[v]!]![3 * ns.idxOf u + ns.idxOf w]!

private def minimumTable : Array (Array Nat) :=
  spectrumTable.map (·.map fun costs => costs.headD 0)

private def minimumTurn (base : Graph) (choices : Array Nat) (u v w : Nat) : Nat :=
  let ns := base[v]!
  minimumTable[choices[v]!]![3 * ns.idxOf u + ns.idxOf w]!

-- Distances after removing all labels smaller than the chosen cycle root.
private def distances (base : Graph) (start limit : Nat) : Array Nat := Id.run do
  let mut dist := (Array.replicate base.size (limit + 1)).set! start 0
  let mut frontier := [start]
  for depth in [1:limit + 1] do
    let mut next := []
    for v in frontier do
      for w in base[v]! do
        if start < w && dist[w]! > limit then
          dist := dist.set! w depth
          next := w :: next
    frontier := next
  return dist

private def census (base : Graph) (choices : Array Nat) (limit : Nat) : Nat × Nat :=
  (List.range base.size).foldl (fun acc start =>
    let dist := distances base start limit
    (base[start]!.filter (start < ·)).foldl (fun acc first =>
      visit dist start first (limit - 2) start first [first] 2 0 acc) acc) (0, 1000)
where
  visit (dist : Array Nat) (start first : Nat) (fuel previous current : Nat)
      (seen : List Nat) (length cost : Nat) (acc : Nat × Nat) : Nat × Nat :=
    let acc :=
      if first < current && base[current]!.contains start then
        (acc.1 + 1, min acc.2 (cost + minimumTurn base choices previous current start +
          minimumTurn base choices current start first))
      else acc
    match fuel with
    | 0 => acc
    | fuel + 1 => base[current]!.foldl (fun acc w =>
      if start < w && !seen.contains w && length + dist[w]! ≤ limit then
        visit dist start first fuel current w (w :: seen) (length + 1)
          (cost + minimumTurn base choices previous current w) acc
      else acc) acc

private def cycle128 : List Nat :=
  [0, 1, 604, 592, 568, 520, 476, 287, 102, 34, 44, 45, 28, 115, 298, 488, 540,
   580, 600, 607, 3]

private def canExpand (base : Graph) (choices : Array Nat) (cycle : List Nat) (length : Nat) : Bool :=
  match cycle with
  | [] => false
  | first :: tail =>
    let previous := cycle.getLastD first :: cycle.dropLast
    let next := tail ++ [first]
    decide cycle.Nodup &&
      (cycle.zip next).all (fun (v, w) => base[v]!.contains w) &&
      ((previous.zip (cycle.zip next)).foldl (fun bits (u, v, w) =>
        (turn base choices u v w).foldl (fun acc n => acc ||| (bits <<< n)) 0) 1).testBit length

/-- The finite computation on the base of the 8,862-vertex graph in Section 5. -/
theorem base_census :
    base.size = 610 ∧ base.all (fun ns => ns.length == 3) = true ∧
    choices.size = 610 ∧ choices.all (fun c => 2 ≤ c && c ≤ 7) = true ∧
    (choices.toList.map fun c => if c ≥ 5 then 15 else 7).sum = 8862 ∧
    (spectrumTable.toList.drop 2).all (fun table =>
      (List.range 9).all fun i => i / 3 == i % 3 ||
        (!table[i]!.isEmpty && table[i]!.all (fun x => 3 ≤ x))) = true ∧
    census base choices 21 = (101634, 65) ∧ canExpand base choices cycle128 128 = true := by
  native_decide

private def cycle128_9076 : List Nat :=
  [0, 1, 614, 602, 578, 530, 486, 292, 105, 35, 46, 47, 29, 118, 303, 498, 550,
   590, 610, 617, 3]

/-- The corresponding finite computation for the 9,076-vertex certificate. -/
theorem base_census_9076 :
    base9076.size = 620 ∧ base9076.all (fun ns => ns.length == 3) = true ∧
    choices9076.size = 620 ∧ choices9076.all (fun c => 2 ≤ c && c ≤ 7) = true ∧
    (choices9076.toList.map fun c => if c ≥ 5 then 15 else 7).sum = 9076 ∧
    census base9076 choices9076 21 = (100037, 65) ∧
    canExpand base9076 choices9076 cycle128_9076 128 = true := by
  native_decide

private def orderedEdge (u v : Nat) : Nat × Nat := (min u v, max u v)

private def expandedEdges (base : Graph) (codes : Array Nat) : List (Nat × Nat) := Id.run do
  let mut offsets : Array Nat := #[]
  let mut order := 0
  let mut edges := []
  for v in [:base.size] do
    offsets := offsets.push order
    let large := codes[v]! ≥ 5
    for (u, w) in (if large then edges15 else edges7) do
      edges := orderedEdge (order + u) (order + w) :: edges
    order := order + if large then 15 else 7
  for v in [:base.size] do
    for (w, i) in base[v]!.zipIdx do
      if v < w then
        let j := base[w]!.idxOf v
        edges := orderedEdge (offsets[v]! + (ports codes[v]!)[i]!)
          (offsets[w]! + (ports codes[w]!)[j]!) :: edges
  return edges.mergeSort fun p q =>
    decide (p.1 < q.1) || (p.1 == q.1 && decide (p.2 ≤ q.2))

private def listedEdges370 : List (Nat × Nat) :=
  ((include_str "../data/erdos64_370_edges.txt").splitOn "\n").filterMap fun row =>
    match row.trim.splitOn " " with
    | [u, v] => Prod.mk <$> u.toNat? <*> v.toNat?
    | _ => none

/-- The short-cycle census of the 370-vertex construction and an exact
comparison between the expanded edges and the supplied edge list. -/
theorem base_census_370 :
    base370.all (fun ns => ns.length == 3) = true ∧
    (choices370.toList.map fun c => if c ≥ 5 then 15 else 7).sum = 370 ∧
    census base370 choices370 10 = (162, 33) ∧
    expandedEdges base370 choices370 = listedEdges370 := by
  native_decide

private def hasForbiddenInternalCycle (large : Bool) : Bool :=
  let g := blockGraph large
  let edges := if large then edges15 else edges7
  edges.any fun (u, v) => (paths g u v).any fun length => [4, 8, 16, 32, 64].contains length

/-- The two replacement blocks avoid the forbidden lengths internally. -/
theorem block_checks : hasForbiddenInternalCycle false = false ∧
    hasForbiddenInternalCycle true = false := by
  native_decide

end Erdos64.SpliceCertificate
