import Mathlib.Data.Fin.Basic

namespace Erdos64.TriangleHexagons

private abbrev Graph := Array (List Nat)

private def join (g : Graph) (u v : Nat) : Graph :=
  let g := if v == g.size then g.push [] else g
  (g.modify u fun ns => (v :: ns).mergeSort).modify v fun ns => (u :: ns).mergeSort

private def forbiddenAfterEdge (g : Graph) (u v : Nat) : Bool :=
  visit 15 u [u] 1
where
  visit (fuel atVertex : Nat) (seen : List Nat) (length : Nat) : Bool :=
    if atVertex == v then [4, 8, 16].contains length
    else match fuel with
      | 0 => false
      | fuel + 1 => g[atVertex]!.any fun w =>
        !seen.contains w && visit fuel w (w :: seen) (length + 1)

private def canJoin (g : Graph) (u v : Nat) : Bool :=
  decide (g[u]!.length < 3) &&
    (v == g.size || (decide (g[v]!.length < 3) && !forbiddenAfterEdge g u v))

private def countHexagons (g : Graph) (u v : Nat) : Nat :=
  visit 4 u [u]
where
  visit (remaining atVertex : Nat) (seen : List Nat) : Nat :=
    match remaining with
    | 0 => if g[atVertex]!.contains v then 1 else 0
    | n + 1 => (g[atVertex]!.map fun w =>
        if w == v || seen.contains w then 0 else visit n w (w :: seen)).sum

private def extraHexagons (g : Graph) (u v : Nat) : List Graph :=
  visit 4 g u [u] false
where
  visit (remaining : Nat) (g : Graph) (atVertex : Nat) (seen : List Nat)
      (added : Bool) : List Graph :=
    match remaining with
    | 0 =>
      if g[atVertex]!.contains v then (if added then [g] else [])
      else if canJoin g atVertex v then [join g atVertex v] else []
    | n + 1 => (List.range (g.size + 1)).flatMap fun w =>
      if w == v || seen.contains w then []
      else if g[atVertex]!.contains w then visit n g w (w :: seen) added
      else if canJoin g atVertex w then visit n (join g atVertex w) w (w :: seen) true
      else []

private def obligations (g : Graph) : List (List Graph) :=
  let near := ([0, 1, 2] ++ g[0]! ++ g[1]! ++ g[2]!).eraseDups.mergeSort
  let hexagons := (List.range g.size).flatMap fun u =>
    (g[u]!.filter fun v => decide (u < v) && (near.contains u || near.contains v) &&
      decide (countHexagons g u v < 2)).map fun v => extraHexagons g u v
  let cubic := (near.filter fun u => decide (g[u]!.length < 3)).map fun u =>
    ((List.range (g.size + 1)).filter fun v =>
      u != v && !g[u]!.contains v && canJoin g u v).map fun v => join g u v
  hexagons ++ cubic

private def smallest : List (List Graph) → Option (List Graph)
  | [] => none
  | group :: groups => some (groups.foldl
      (fun best candidates => if candidates.length < best.length then candidates else best) group)

private def explore : Nat → List Graph → List Graph → Option Nat
  | _, [], seen => some seen.length
  | 0, _ :: _, _ => none
  | fuel + 1, g :: rest, seen =>
    if seen.contains g then explore fuel rest seen
    else match smallest (obligations g) with
      | none => none
      | some next => explore fuel (next ++ rest) (g :: seen)

/-- Section 3.2, triangle branch. The bounded search exhausts its frontier
after visiting 50 partial graphs. A missing obligation or exhausted fuel
would return `none`. -/
theorem triangle_search :
    explore 256 [#[[1, 2], [0, 2], [0, 1]]] [] = some 50 := by
  native_decide

end Erdos64.TriangleHexagons
