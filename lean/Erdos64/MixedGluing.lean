import Mathlib.Data.Fin.Basic

namespace Erdos64.MixedGluing

inductive Block where
  | hexagon | theta
  deriving DecidableEq

structure Route where
  entry : Bool
  exit : Bool
  length : Nat
  usesUnusedEdge : Bool

def Block.routes : Block → List Route
  | .hexagon => [⟨false, false, 1, false⟩, ⟨true, true, 3, true⟩]
  | .theta => [⟨false, false, 2, false⟩, ⟨true, true, 2, false⟩,
      ⟨false, true, 5, true⟩, ⟨true, false, 5, true⟩]

def words : Nat → List (List Block)
  | 0 => [[]]
  | n + 1 => (words n).flatMap fun w => [.hexagon :: w, .theta :: w]

theorem mem_words {w : List Block} {n : Nat} : w ∈ words n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [words]
  | succ n ih =>
    cases w with
    | nil => simp [words]
    | cons b w => cases b <;> simp [words, ih]

def routeChoices : List Block → List (List Route)
  | [] => [[]]
  | b :: bs => b.routes.flatMap fun r => (routeChoices bs).map (r :: ·)

def allowed (doubleChord : Bool) (rs : List Route) : Bool :=
  let uses := fun i => (rs[i]?).any Route.usesUnusedEdge
  if doubleChord then !(uses 0 && uses 2) && !(uses 1 && uses 3)
  else !uses 0

def interfaces (rs : List Route) : List Bool :=
  (rs.zip (rs.drop 1 ++ rs.take 1)).map fun (r, s) => r.exit != s.entry

def balanced (w : List Block) (mask : Nat) : Bool :=
  (w.length + (w.filter (· == .theta)).length +
    ((List.range w.length).filter mask.testBit).length) % 2 == 0

def summary (rs : List Route) : Nat × List Bool :=
  ((rs.map Route.length).sum, interfaces rs)

def expandedLength (s : Nat × List Bool) (mask : Nat) : Nat :=
  s.1 + (s.2.zipIdx.filter fun (bit, i) => bit != mask.testBit i).length

private def hitsPower (n : Nat) : Bool :=
  -- At most seven routes, each of length at most five, plus seven interfaces.
  [4, 8, 16, 32].contains n

private def check (n : Nat) (doubleChord : Bool) : Bool :=
  (words n).all fun w =>
    let summaries := ((routeChoices w).filter (allowed doubleChord)).map summary
    (List.range (2 ^ n)).all fun mask =>
      !balanced w mask || summaries.any (fun s => hitsPower (expandedLength s mask))

/-- Section 3.4, one position fixed to a short route, for each base cycle length 3–7. -/
theorem shortCycleChecks : (List.range 5).all (fun n => check (n + 3) false) = true := by
  native_decide

/-- Section 3.4, four base positions with both opposite pairs constrained. -/
theorem doubleChordCheck : check 4 true = true := by
  native_decide

private theorem exists_routes {n mask : Nat} {doubleChord : Bool} {w : List Block}
    (hc : check n doubleChord = true) (hw : w.length = n) (hm : mask < 2 ^ n)
    (hb : balanced w mask = true) :
    ∃ rs ∈ routeChoices w, allowed doubleChord rs = true ∧
      ∃ k ≥ 2, expandedLength (summary rs) mask = 2 ^ k := by
  have h := List.all_eq_true.mp hc w (mem_words.mpr hw)
  have h := List.all_eq_true.mp h mask (List.mem_range.mpr hm)
  simp only [hb, Bool.not_true, Bool.false_or, List.any_eq_true] at h
  obtain ⟨s, hs, hpow⟩ := h
  obtain ⟨rs, hrs, rfl⟩ := List.mem_map.mp hs
  obtain ⟨hr, ha⟩ := List.mem_filter.mp hrs
  refine ⟨rs, hr, ha, ?_⟩
  simp [hitsPower] at hpow
  rcases hpow with h | h | h | h
  · exact ⟨2, by decide, h⟩
  · exact ⟨3, by decide, h⟩
  · exact ⟨4, by decide, h⟩
  · exact ⟨5, by decide, h⟩

theorem exists_short_routes {mask : Nat} {w : List Block}
    (hlo : 3 ≤ w.length) (hhi : w.length ≤ 7) (hm : mask < 2 ^ w.length)
    (hb : balanced w mask = true) :
    ∃ rs ∈ routeChoices w, allowed false rs = true ∧
      ∃ k ≥ 2, expandedLength (summary rs) mask = 2 ^ k := by
  have h := List.all_eq_true.mp shortCycleChecks (w.length - 3)
    (List.mem_range.mpr (by omega))
  exact exists_routes (by rwa [Nat.sub_add_cancel hlo] at h) rfl hm hb

theorem exists_double_chord_routes {mask : Nat} {w : List Block}
    (hw : w.length = 4) (hm : mask < 2 ^ 4) (hb : balanced w mask = true) :
    ∃ rs ∈ routeChoices w, allowed true rs = true ∧
      ∃ k ≥ 2, expandedLength (summary rs) mask = 2 ^ k :=
  exists_routes doubleChordCheck hw hm hb

/-- Balanced input count for the one-short-route cases and the double-chord case. -/
theorem configuration_counts :
    let count := fun n => ((words n).flatMap fun w =>
      (List.range (2 ^ n)).filter (balanced w)).length
    ((List.range 5).map (fun n => count (n + 3))).sum = 10912 ∧ count 4 = 128 := by
  native_decide

end Erdos64.MixedGluing
