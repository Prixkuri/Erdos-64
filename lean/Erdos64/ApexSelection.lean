import Erdos64.EightNeighborApex
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace Erdos64.EightNeighborApex

open scoped Classical

variable {U I : Type*} [Fintype U] [Fintype I]

/-- The ordinary columns I each use one bit. The exceptional column uses a
separate bit for every neighbor in N. The last equation imposes even weight
on the marked columns S. -/
noncomputable def evenSelection (adj : U → I → Prop) (N : Finset U) (S : Finset I) :
    ((I ⊕ ↥N) → ZMod 2) →ₗ[ZMod 2] (Option U → ZMod 2) :=
  LinearMap.pi fun row =>
    match row with
    | none => ∑ i ∈ S, LinearMap.proj (R := ZMod 2) (φ := fun _ : I ⊕ ↥N => ZMod 2) (.inl i)
    | some u =>
      (∑ i ∈ Finset.univ.filter (adj u), LinearMap.proj (R := ZMod 2)
        (φ := fun _ : I ⊕ ↥N => ZMod 2) (.inl i)) +
      (if h : u ∈ N then LinearMap.proj (R := ZMod 2) (φ := fun _ : I ⊕ ↥N => ZMod 2)
        (.inr ⟨u,h⟩) else 0)

private theorem sum_eq_support_card {α : Type*} (s : Finset α) (v : α → ZMod 2) :
    ∑ i ∈ s, v i = ((s.filter fun i => v i ≠ 0).card : ZMod 2) := by
  classical
  calc
    _ = ∑ i ∈ s, (if v i ≠ 0 then (1 : ZMod 2) else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      exact (by decide : ∀ a : ZMod 2, a = if a ≠ 0 then 1 else 0) _
    _ = _ := by rw [← Finset.sum_filter]; simp

omit [Fintype U] in
theorem even_marked_support (adj : U → I → Prop) (N : Finset U) (S : Finset I)
    (v : LinearMap.ker (evenSelection adj N S)) :
    Even (S.filter fun i => v.val (.inl i) ≠ 0).card := by
  classical
  apply ZMod.natCast_eq_zero_iff_even.mp
  rw [← sum_eq_support_card]
  have h := congrFun (LinearMap.mem_ker.mp v.property) none
  simpa [evenSelection, LinearMap.sum_apply, Finset.sum_apply] using h

/-- The actual number of selected edges at a midpoint, including the
individually controlled edge from the free column when present. -/
noncomputable def rowCount (adj : U → I → Prop) (N : Finset U)
    (v : (I ⊕ ↥N) → ZMod 2) (u : U) : ℕ :=
  ((Finset.univ.filter (adj u)).filter fun i => v (.inl i) ≠ 0).card +
    if h : u ∈ N then (if v (.inr ⟨u,h⟩) ≠ 0 then 1 else 0) else 0

omit [Fintype U] in
theorem row_zero_or_two (adj : U → I → Prop) (N : Finset U) (S : Finset I)
    (v : LinearMap.ker (evenSelection adj N S)) (u : U)
    (degree : (Finset.univ.filter (adj u)).card + (if u ∈ N then 1 else 0) ≤ 3) :
    rowCount adj N v.val u = 0 ∨ rowCount adj N v.val u = 2 := by
  classical
  have h := congrFun (LinearMap.mem_ker.mp v.property) (some u)
  have he : Even (rowCount adj N v.val u) := by
    apply ZMod.natCast_eq_zero_iff_even.mp
    unfold rowCount
    rw [Nat.cast_add, ← sum_eq_support_card]
    by_cases hn : u ∈ N
    · have hx := (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (v.val (.inr ⟨u,hn⟩))
      rcases hx with hx|hx <;>
        simpa [evenSelection, hn, hx, LinearMap.sum_apply, Finset.sum_apply] using h
    · simpa [evenSelection, hn, LinearMap.sum_apply, Finset.sum_apply] using h
  have hc := Finset.card_filter_le (Finset.univ.filter (adj u)) (fun i => v.val (.inl i) ≠ 0)
  have bound : rowCount adj N v.val u ≤ 3 := by
    unfold rowCount
    apply le_trans (Nat.add_le_add hc _) degree
    by_cases hn : u ∈ N
    · simp only [dif_pos hn, if_pos hn]
      split <;> decide
    · simp [hn]
  obtain ⟨k,hk⟩ := he
  omega
/-- Rank-nullity directly on the even subspace; I omits the free column. -/
theorem evenSelection_dimension (adj : U → I → Prop) (N : Finset U) (S : Finset I)
    (hbal : Fintype.card I + 1 = Fintype.card U) :
    N.card ≤ Module.finrank (ZMod 2) (LinearMap.ker (evenSelection adj N S)) + 2 := by
  let L := evenSelection adj N S
  have h := L.finrank_range_add_finrank_ker
  have hr := (LinearMap.range L).finrank_le
  rw [Module.finrank_pi] at h hr
  simp only [Fintype.card_sum, Fintype.card_coe, Fintype.card_option] at h hr
  change N.card ≤ Module.finrank (ZMod 2) (LinearMap.ker L) + 2
  omega

/-- Distance of distinct restrictions follows by taking their difference in
the even selection kernel. The graph argument must rule out weights 0 and 2. -/
theorem selection_degree_eleven (adj : U → I → Prop) (N : Finset U) (S : Finset I)
    {n q : ℕ} (mark : Option (Fin n) ≃ ↥S)
    (hbal : Fintype.card I + 1 = Fintype.card U) (hq : 4 ≤ q) (hd : 4 ≤ N.card)
    (balance : N.card + q = (n+1) + 3)
    (weight : ∀ v : LinearMap.ker (evenSelection adj N S), v ≠ 0 →
      4 ≤ (Finset.univ.filter fun j => v.val (.inl (mark j).val) ≠ 0).card) :
    11 ≤ S.card + q := by
  classical
  let K := LinearMap.ker (evenSelection adj N S)
  letI : Fintype K := Fintype.ofFinite K
  let word (v : K) (j : Option (Fin n)) := decide (v.val (.inl (mark j).val) ≠ 0)
  have hp := punctured_packing word (by
    intro a b hab
    have hw := weight (a-b) (sub_ne_zero.mpr hab)
    convert hw using 1
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change (decide (_ ≠ 0) ≠ decide (_ ≠ 0)) ↔ (_ - _ : ZMod 2) ≠ 0
    exact (by decide : ∀ u v : ZMod 2,
      (decide (u ≠ 0) ≠ decide (v ≠ 0)) ↔ u-v ≠ 0) _ _)
  have hcard := Fintype.card_congr (Module.finBasis (ZMod 2) K).equivFun.toEquiv
  simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card] at hcard
  rw [hcard] at hp
  have hs : n + 1 = S.card := by simpa using Fintype.card_congr mark
  rw [← hs]
  apply two_high_degree_bound hq hd balance (evenSelection_dimension adj N S hbal)
  simpa using hp

end Erdos64.EightNeighborApex




