import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Nat.Dist

/-! Finite cycle-label checks for the Schur boundary argument. -/

namespace Erdos64.SchurLabelCycles

/-- The shorter of the two distances around the numbered circle. -/
def cyclicDistance {n : Nat} (u v : Fin n) : Nat :=
  let d := Nat.dist u.val v.val
  min d (n - d)

/-- After forbidding distance two, distinct labels can still be adjacent at
any other distance. -/
def allowed (n : Nat) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ cyclicDistance u v ≠ 2
  symm := by
    intro u v h
    exact ⟨h.1.symm, by simpa [cyclicDistance, Nat.dist_comm] using h.2⟩
  loopless := fun _ h => h.1 rfl

instance (n : Nat) : DecidableRel (allowed n).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ≠ _ ∧ cyclicDistance _ _ ≠ 2))

/-- A triangle of still-allowed circle labels, with no extra apex label. -/
def HasTriangle (n : Nat) : Prop :=
  ∃ u v w : Fin n, (allowed n).Adj u v ∧ (allowed n).Adj v w ∧ (allowed n).Adj w u

instance (n : Nat) : Decidable (HasTriangle n) := by
  unfold HasTriangle
  infer_instance

theorem no_triangle_four : ¬ HasTriangle 4 := by decide +kernel

theorem no_triangle_five : ¬ HasTriangle 5 := by decide +kernel

theorem no_triangle_six : ¬ HasTriangle 6 := by decide +kernel

/-- The same finite test fails on seven labels, with cyclic distances 1, 3, 3. -/
theorem triangle_seven : HasTriangle 7 := ⟨0, 1, 4, by decide +kernel⟩

/-- With at most six row labels, a component list with all cycle sizes at least
four contains at most one cycle. The rest of the labels may be matching components. -/
theorem small_cycle_components {s matchingCount : Nat} {cycles : List Nat}
    (hs : s ≤ 6) (hcount : cycles.sum + matchingCount = s) (hmin : ∀ c ∈ cycles, 4 ≤ c) :
    cycles = [] ∨ ∃ c, cycles = [c] ∧ 4 ≤ c ∧ c ≤ 6 := by
  cases cycles with
  | nil => exact Or.inl rfl
  | cons c rest =>
    have hc := hmin c (by simp)
    cases rest with
    | nil =>
      simp at hcount
      exact Or.inr ⟨c, rfl, hc, by omega⟩
    | cons d tail =>
      have hd := hmin d (by simp)
      simp at hcount
      omega

end Erdos64.SchurLabelCycles
