import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.SymmDiff

/-! Finite obstruction for two complementary flips of five-coordinate labels. -/
namespace Erdos64.FiveBitLabels

abbrev Label := Finset (Fin 5)

def low (weight : Nat) : Prop := weight = 1 ∨ weight = 2

instance (weight : Nat) : Decidable (low weight) := by
  unfold low
  infer_instance

/-- The outside weight is fixed as the zero or two-coordinate mask varies. -/
def admissible (p d : Label) (r : Nat) : Prop :=
  ∀ a : Label, (a = ∅ ∨ a.card = 2) →
    low (symmDiff p a).card ∨ low ((symmDiff d a).card + r)

instance (p d : Label) (r : Nat) : Decidable (admissible p d r) := by
  unfold admissible
  infer_instance

private theorem low_add_min_three (w r : Nat) : low (w + min r 3) ↔ low (w + r) := by
  unfold low
  omega

theorem admissible_min_three (p d : Label) (r : Nat) :
    admissible p d (min r 3) ↔ admissible p d r := by
  simp only [admissible, low_add_min_three]

/-- The test covers all 32 labels on each side, all five flip coordinates, and
the four outside weight representatives 0, 1, 2, and 3. -/
private theorem no_paired_admissible_bounded : ∀ (p d : Label) (i : Fin 5) (r : Fin 4),
    ¬ (admissible p d r ∧
      admissible (symmDiff p {i}) (symmDiff d (Finset.univ.erase i)) r) := by
  set_option maxRecDepth 100000 in
  set_option maxHeartbeats 0 in
  decide +kernel

/-- Flipping one coordinate of the first label and the other four coordinates
of the second cannot preserve admissibility, for any outside weight. -/
theorem no_paired_admissible (p d : Label) (i : Fin 5) (r : Nat) :
    ¬ (admissible p d r ∧
      admissible (symmDiff p {i}) (symmDiff d (Finset.univ.erase i)) r) := by
  rintro ⟨hp, hd⟩
  let bounded : Fin 4 := ⟨min r 3, by omega⟩
  exact no_paired_admissible_bounded p d i bounded
    ⟨(admissible_min_three ..).mpr hp, (admissible_min_three ..).mpr hd⟩

end Erdos64.FiveBitLabels
