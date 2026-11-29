import Mathlib.Data.Fin.Basic

namespace Erdos64.PentagonClusters

inductive Turn where
  | A | B | R | M | D | E | K
  deriving DecidableEq, BEq

private def Turn.lengths : Turn → List Nat
  | .A => [2, 5]
  | .B => [3, 4]
  | .R => [3, 4, 6, 7]
  | .M => [2, 5, 6]
  | .D => [3, 5, 6]
  | .E => [4, 5, 7]
  | .K => [3, 4, 5, 6, 7]

private def addTurn (bits : Nat) (turn : Turn) : Nat :=
  turn.lengths.foldl (fun result length => result ||| (bits <<< length)) 0

private def missesPowers (possible : Nat) : Bool :=
  ![4, 8, 16, 32, 64, 128, 256, 512].any possible.testBit

private def misses (turns : List Turn) : Bool :=
  missesPowers (turns.foldl addTurn 1)

inductive Block where
  | pentagon | theta | subdividedK4
  deriving DecidableEq

private def kinds : List Block := [.pentagon, .theta, .subdividedK4]

private def Block.ports : Block → List Nat
  | .subdividedK4 => List.range 3
  | _ => List.range 5

private def Block.turn (block : Block) (i j : Nat) : Turn :=
  let a := min i j
  let b := max i j
  match block with
  | .subdividedK4 => .K
  | .pentagon => if b - a == 1 || b - a == 4 then .A else .B
  | .theta =>
    if a == 0 then .R
    else if (a, b) == (1, 2) || (a, b) == (3, 4) then .M
    else if (a, b) == (1, 3) || (a, b) == (2, 4) then .D
    else .E

private def Block.allows (block : Block) (phase i j : Nat) : Bool :=
  match block with
  | .subdividedK4 => true
  | .pentagon => block.turn i j == (if phase == 2 then .B else .A)
  | .theta => if i == 0 then j == 1 || j == 2 else [.R, .M].contains (block.turn i j)

private def Block.edges : Block → List (Nat × Nat)
  | .pentagon => [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]
  | .theta => [(5, 0), (0, 6), (5, 1), (1, 2), (2, 6), (5, 3), (3, 4), (4, 6)]
  | .subdividedK4 => [(6, 0), (0, 3), (6, 1), (1, 4), (6, 2), (2, 5), (3, 4), (4, 5), (5, 3)]

private def Block.pathLengths (block : Block) (start finish : Nat) : List Nat :=
  visit 7 start [start]
where
  visit (fuel atVertex : Nat) (seen : List Nat) : List Nat :=
    if atVertex == finish then [seen.length]
    else match fuel with
      | 0 => []
      | fuel + 1 =>
        block.edges.flatMap fun (u, v) =>
          let w := if u == atVertex then some v else if v == atVertex then some u else none
          match w with
          | some w => if seen.contains w then [] else visit fuel w (w :: seen)
          | none => []

/-- Port-to-port path lengths, including one cross edge, for the three cluster shapes. -/
theorem turn_spectra :
    kinds.all (fun block => block.ports.all fun u => block.ports.all fun v =>
      u == v || (
        let paths := block.pathLengths u v
        let lengths := (block.turn u v).lengths
        paths.all lengths.contains && lengths.all paths.contains)) = true := by
  native_decide

private def hasSingleFailure (k : Nat) : Bool :=
  let f := k - 1
  (List.range ((f + 3) / 4 + 1)).any fun b =>
    (List.range (f - b + 1)).any fun r =>
      (List.range (f - b - r + 1)).any fun m =>
        let seeds := b + r + m
        let a := f - seeds
        decide (f / 4 ≤ seeds) &&
          !(decide (2 ≤ seeds) && decide (14 + 2 * b ≤ a + r + 2 * m)) &&
          (let bits := (List.replicate a Turn.A ++ List.replicate b Turn.B ++
            List.replicate r Turn.R ++ List.replicate m Turn.M).foldl addTurn 1
           [Turn.A, .B, .R, .M, .D, .E, .K].any fun t => missesPowers (addTurn bits t))

/-- Lengths left after the single-return count filter and turn enumeration. -/
theorem single_return_failure_lengths :
    (((List.range 64).map (· + 2)).filter hasSingleFailure) = [2, 3, 4, 5, 6] := by
  native_decide

private structure Row where
  inner : List Turn
  near : List (Turn × Turn × Turn)
  terminal : List (Turn × Turn × Turn)
  same : List (Turn × Turn × Turn)
  closing : List Turn

private def row (block : Block) (phase : Nat) : Row :=
  let triples := block.ports.flatMap fun i =>
    block.ports.flatMap fun j =>
      (block.ports.filter fun c => i != j && j != c && c != i).map fun c =>
        (block.allows phase i j, block.allows phase i c,
          block.turn i j, block.turn i c, block.turn j c)
  let labels := fun (_, _, a, b, c) => (a, b, c)
  let admissible := triples.filter fun (x, _, _, _, _) => x
  ⟨(admissible.map fun (_, _, a, _, _) => a).eraseDups,
    (admissible.map labels).eraseDups,
    ((admissible.filter fun (_, y, _, _, _) => y).map labels).eraseDups,
    (triples.map labels).eraseDups,
    (triples.map fun (_, _, a, _, _) => a).eraseDups⟩

private def rows (phase : Nat) : List Block → List Row
  | [] => []
  | b :: bs => row b phase :: rows (if b = .pentagon then (phase + 1) % 4 else 0) bs

private def interiorWords : List Row → List (List Turn)
  | [] => [[]]
  | r :: rs => r.inner.flatMap fun t => (interiorWords rs).map (t :: ·)

private def words : Nat → List (List Block)
  | 0 => [[]]
  | n + 1 => kinds.flatMap fun b => (words n).map (b :: ·)

private def hasJointFailure (rs : List Row) : Bool :=
  match rs.head?, rs.getLast? with
  | some far, some last =>
    let middle := rs.dropLast.drop 1
    last.terminal.any fun (x, y, z) =>
      (far.same.any fun (a, b, c) =>
        misses [z, c] && (interiorWords middle).any fun fixed =>
          misses (fixed ++ [x, a]) && misses (fixed ++ [y, b])) ||
      (middle.zipIdx.any fun (r, j) =>
        r.near.any fun (forward, replace, close) =>
          (interiorWords (middle.drop (j + 1))).any fun suffix =>
            misses (suffix ++ [y, close]) &&
            (interiorWords (middle.take j)).any fun before =>
              far.closing.any fun a =>
                misses (before ++ [forward] ++ suffix ++ [x, a]) &&
                misses (before ++ [replace, z, a]))
  | _, _ => false

/-- Section 2, intersecting pentagons. The three closed turn sequences
cannot all miss the allowed powers in the short-return cases. -/
theorem no_joint_short_failure :
    (List.range 5).all (fun n => (words (n + 2)).all fun bs =>
      (List.range 4).all fun phase => !hasJointFailure (rows phase bs)) = true := by
  native_decide

end Erdos64.PentagonClusters
