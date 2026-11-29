import Mathlib.Data.Fin.Basic

namespace Erdos64.PentagonReturns

private abbrev Neighbors := Array (List Nat)

private def port (block offset : Nat) : Nat := 5 * block + offset % 5

private def step (phase block : Nat) : Nat := if (block + phase) % 3 == 2 then 2 else 1

private def join (graph : Neighbors) (u v : Nat) : Neighbors :=
  (graph.modify u (v :: ·)).modify v (u :: ·)

private def initial (phase : Nat) : Neighbors :=
  (List.range 7).foldl (fun graph block =>
    let graph := (List.range 5).foldl
      (fun g i => join g (port block i) (port block (i + 1))) graph
    if block < 6 then join graph (port block (step phase block)) (port (block + 1) 0)
    else graph) (Array.replicate 35 [])

private def createsPower (graph : Neighbors) (start finish : Nat) : Bool :=
  search 31 start [start] 1
where
  search (fuel atVertex : Nat) (seen : List Nat) (length : Nat) : Bool :=
    match fuel with
    | 0 => false
    | fuel + 1 => graph[atVertex]!.any fun w =>
      if w == finish then [4, 8, 16, 32].contains (length + 1)
      else !seen.contains w && search fuel w (w :: seen) (length + 1)

abbrev Return := Nat × Nat

private def targets : List Return :=
  [2, 3, 5].flatMap fun k => (List.range 5).map fun j => (k, j)

def survivors (phase : Nat) : List (Return × Return) :=
  let graph := initial phase
  let u := port 6 (step phase 6)
  let u' := port 6 (5 - step phase 6)
  let dest (r : Return) := port (7 - r.1) r.2
  targets.flatMap fun r =>
    let v := dest r
    if createsPower graph u v then [] else
      let graph := join graph u v
      (targets.filter fun s => !createsPower graph u' (dest s)).map (r, ·)

/-- Section 2, short returns of the disjoint pentagon factor.
The singleton is the configuration handled by the additional rerouting argument. -/
theorem short_returns :
    survivors 0 = [] ∧ survivors 1 = [] ∧ survivors 2 = [((3, 1), (3, 1))] := by
  native_decide

end Erdos64.PentagonReturns
