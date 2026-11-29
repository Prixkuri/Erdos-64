import Erdos64.ApexSelectedRoutes

namespace Erdos64.EightNeighborApex
open ShortCycleReductions
open scoped Classical
universe u
variable {U I V : Type u} [Fintype U] [Fintype I]
variable (adj : U → I → Prop) (N : Finset U)

private noncomputable def freeBit (v : (I ⊕ ↥N) → ZMod 2) (u : U) : Prop :=
  ∃ h : u ∈ N, v (.inr ⟨u,h⟩) ≠ 0

noncomputable def selectedEnds (v : (I ⊕ ↥N) → ZMod 2) (u : U) : Finset (Option I) :=
  let ordinary := (((Finset.univ.filter (adj u)).filter fun i => v (.inl i) ≠ 0).image some)
  if freeBit N v u then insert none ordinary else ordinary

omit [Fintype U] in
theorem some_mem (v : (I ⊕ ↥N) → ZMod 2) (u : U) (i : I) :
    some i ∈ selectedEnds adj N v u ↔ adj u i ∧ v (.inl i) ≠ 0 := by
  unfold selectedEnds
  split <;> simp

omit [Fintype U] in
theorem none_mem (v : (I ⊕ ↥N) → ZMod 2) (u : U) :
    none ∈ selectedEnds adj N v u ↔ freeBit N v u := by
  unfold selectedEnds
  split <;> simp_all

omit [Fintype U] in
theorem selectedEnds_card (v : (I ⊕ ↥N) → ZMod 2) (u : U) :
    (selectedEnds adj N v u).card = rowCount adj N v u := by
  classical
  by_cases h : u ∈ N
  · by_cases hv : v (.inr ⟨u,h⟩) = 0 <;>
      simp [selectedEnds, rowCount, freeBit, h, hv, Finset.card_image_of_injective _ (Option.some_injective I)]
  · simp [selectedEnds, rowCount, freeBit, h, Finset.card_image_of_injective _ (Option.some_injective I)]

theorem selectedEnds_uses (v : (I ⊕ ↥N) → ZMod 2) (i : I) :
    uses (selectedEnds adj N v) (some i) =
      if v (.inl i) ≠ 0 then (Finset.univ.filter fun u => adj u i).card else 0 := by
  classical
  by_cases h : v (.inl i) = 0 <;> simp [uses, some_mem, h]

/-- An ordinary selected column has a neighbor; a selected exceptional bit
already names its neighbor. Thus every nonzero solution uses a route. -/
theorem selectedEnds_active (v : (I ⊕ ↥N) → ZMod 2) (hv : v ≠ 0)
    (nbr : ∀ i, ∃ u, adj u i) : ∃ u, (selectedEnds adj N v u).Nonempty := by
  classical
  by_contra empty
  apply hv
  funext j
  cases j with
  | inl i =>
    obtain ⟨u,hu⟩ := nbr i
    by_contra hi
    have hm := (some_mem adj N v u i).2 ⟨hu,hi⟩
    exact empty ⟨u,_,hm⟩
  | inr i =>
    by_contra hi
    have hm := (none_mem adj N v i.val).2 ⟨i.property,hi⟩
    exact empty ⟨i.val,_,hm⟩

/-- In the coordinates of the two shores, minimality forces weight at least
four in every nonzero even solution. The free carrier and apex are both
represented by none, on opposite sides of the sum. -/
theorem kernel_route_weight (S : Finset I) {G : SimpleGraph V}
    (minimal : IsOrderMinimalCounterexample G)
    (vertex : Option I ⊕ Option U → V) (inj : Function.Injective vertex)
    (ordinary : ∀ u i, adj u i → G.Adj (vertex (.inl (some i))) (vertex (.inr (some u))))
    (exceptional : ∀ u ∈ N, G.Adj (vertex (.inl none)) (vertex (.inr (some u))))
    (spokes : ∀ i ∈ S, G.Adj (vertex (.inl (some i))) (vertex (.inr none)))
    (row : ∀ u, (Finset.univ.filter (adj u)).card + (if u ∈ N then 1 else 0) ≤ 3)
    (col : ∀ i, (if i ∈ S then 2 else 3) ≤ (Finset.univ.filter fun u => adj u i).card)
    (small : 2 * Nat.card (Option I) - 1 < Nat.card V)
    (v : LinearMap.ker (evenSelection adj N S)) (hv : v ≠ 0) :
    4 ≤ (S.filter fun i => v.val (.inl i) ≠ 0).card := by
  classical
  let D := S.filter fun i => v.val (.inl i) ≠ 0
  have nbr (i : I) : ∃ u, adj u i := by
    have hc := col i
    have hp : 0 < (Finset.univ.filter fun u => adj u i).card := by
      split at hc <;> omega
    obtain ⟨u,hu⟩ := Finset.card_pos.mp hp
    exact ⟨u,(Finset.mem_filter.mp hu).2⟩
  have low := exclude_zero_two_marks minimal vertex inj (selectedEnds adj N v.val)
    (D.image some) none
    (by
      intro u a ha
      cases a with
      | none => exact exceptional u ((none_mem adj N _ _).mp ha).choose
      | some i => exact ordinary u i ((some_mem adj N _ _ _).mp ha).1)
    (by
      intro a ha
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
      exact spokes i (Finset.mem_filter.mp hi).1)
    (fun u => by rw [selectedEnds_card]; exact row_zero_or_two adj N S v u (row u))
    (selectedEnds_active adj N _ (fun h => hv (Subtype.ext h)) nbr)
    (by
      rintro (_|i) hi
      · exact (hi rfl).elim
      · rw [selectedEnds_uses]
        have hc := col i
        by_cases hm : i ∈ S <;> by_cases hb : v.val (.inl i) = 0 <;>
          simp_all [D]) small
  rw [Finset.card_image_of_injective _ (Option.some_injective I)] at low
  have he := even_marked_support adj N S v
  change Even D.card at he
  change 4 ≤ D.card
  obtain ⟨k,hk⟩ := he
  omega

/-- Eleven incident edges from the balanced-shore presentation, without any
hypothesis about solutions of the parity equations or about their distance. -/
theorem degree_eleven_of_shores (S : Finset I) {G : SimpleGraph V}
    (minimal : IsOrderMinimalCounterexample G)
    (vertex : Option I ⊕ Option U → V) (inj : Function.Injective vertex)
    (ordinary : ∀ u i, adj u i → G.Adj (vertex (.inl (some i))) (vertex (.inr (some u))))
    (exceptional : ∀ u ∈ N, G.Adj (vertex (.inl none)) (vertex (.inr (some u))))
    (spokes : ∀ i ∈ S, G.Adj (vertex (.inl (some i))) (vertex (.inr none)))
    (row : ∀ u, (Finset.univ.filter (adj u)).card + (if u ∈ N then 1 else 0) ≤ 3)
    (col : ∀ i, (if i ∈ S then 2 else 3) ≤ (Finset.univ.filter fun u => adj u i).card)
    (small : 2 * Nat.card (Option I) - 1 < Nat.card V)
    (equalSides : Fintype.card I + 1 = Fintype.card U)
    {q : ℕ} (hq : 4 ≤ q) (hd : 4 ≤ N.card) (balance : N.card + q = S.card + 3) :
    11 ≤ S.card + q := by
  classical
  let n := S.card - 1
  have hs : n + 1 = S.card := by dsimp [n]; omega
  let mark : Option (Fin n) ≃ ↥S := Fintype.equivOfCardEq (by simpa using hs)
  apply selection_degree_eleven adj N S mark equalSides hq hd (by omega)
  intro v hv
  have hw := kernel_route_weight adj N S minimal vertex inj ordinary exceptional spokes
    row col small v hv
  let good := Finset.univ.filter fun j => v.val (.inl (mark j).val) ≠ 0
  let f := fun j => (mark j).val
  have hImage : good.image f = S.filter fun i => v.val (.inl i) ≠ 0 := by
    ext i
    constructor
    · intro hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_filter.mpr ⟨(mark j).property,(Finset.mem_filter.mp hj).2⟩
    · intro hi
      obtain ⟨hi,hv⟩ := Finset.mem_filter.mp hi
      let j := mark.symm ⟨i,hi⟩
      have hj : mark j = ⟨i,hi⟩ := mark.apply_symm_apply _
      exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [hj] using hv⟩,
        congrArg Subtype.val hj⟩
  have hf : Function.Injective f := Subtype.val_injective.comp mark.injective
  rw [← hImage, Finset.card_image_of_injective good hf] at hw
  exact hw

end Erdos64.EightNeighborApex



