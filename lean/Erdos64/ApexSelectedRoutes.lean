import Erdos64.ApexSelection

namespace Erdos64.EightNeighborApex

open SimpleGraph ShortCycleReductions
open scoped Classical

universe u
variable {A B V : Type u}

/-- A family of selected neighborhoods, oriented from midpoints to carriers. -/
private def incidence (ends : B → Finset A) : SimpleGraph (A ⊕ B) where
  Adj
    | .inl a, .inr b | .inr b, .inl a => a ∈ ends b
    | _, _ => False
  symm := by rintro (a|b) (c|d) h <;> exact h
  loopless := by rintro (a|b) <;> exact id

private def carrierNeighbors (ends : B → Finset A) (a : A) :
    (incidence ends).neighborSet (.inl a) ≃ {b // a ∈ ends b} where
  toFun
    | ⟨.inl _,h⟩ => False.elim h
    | ⟨.inr b,h⟩ => ⟨b,h⟩
  invFun b := ⟨.inr b.val,b.property⟩
  left_inv := by rintro ⟨c|b,h⟩; exact False.elim h; rfl
  right_inv := fun _ => rfl

private def midpointNeighbors (ends : B → Finset A) (b : B) :
    (incidence ends).neighborSet (.inr b) ≃ ↥(ends b) where
  toFun
    | ⟨.inr _,h⟩ => False.elim h
    | ⟨.inl a,h⟩ => ⟨a,h⟩
  invFun a := ⟨.inl a.val,a.property⟩
  left_inv := by rintro ⟨a|c,h⟩; rfl; exact False.elim h
  right_inv := fun _ => rfl

/-- A nonempty family of two-step routes in a minimal counterexample has an
ordinary active carrier of degree at most two, even with a free carrier. -/
theorem exists_low_active_carrier [Fintype A] [Fintype B] [Nonempty B]
    {G : SimpleGraph V} (minimal : IsOrderMinimalCounterexample G)
    (vertex : A ⊕ B → V) (injective : Function.Injective vertex)
    (ends : B → Finset A)
    (edges : ∀ b a, a ∈ ends b → G.Adj (vertex (.inl a)) (vertex (.inr b)))
    (two : ∀ b, (ends b).card = 2) (free : A)
    (small : 2 * Nat.card A - 1 < Nat.card V) :
    ∃ a ≠ free, 0 < Nat.card {b // a ∈ ends b} ∧ Nat.card {b // a ∈ ends b} < 3 := by
  classical
  by_contra! h
  let H := incidence ends
  let f : H →g G := {
    toFun := vertex
    map_rel' := by
      rintro (a|b) (c|d) hadj
      · exact False.elim hadj
      · exact edges d a hadj
      · exact (edges b c hadj).symm
      · exact False.elim hadj }
  have noPower : ¬ HasPowerCycle H := by
    rintro ⟨k,hk,v,p,hp,hl⟩
    exact minimal.2.1 ⟨k,hk,f v,p.map f,hp.map injective,by simpa using hl⟩
  obtain ⟨X,inst,J,hX,hJ,hm,hsize,_⟩ :=
    bounded_graph_from_selected_bipartite H free (fun _ _ => id) (fun _ _ => id)
      (fun b => by rw [Nat.card_congr (midpointNeighbors ends b), Nat.card_eq_fintype_card,
        Fintype.card_coe, two])
      (fun a ha => by
        rw [Nat.card_congr (carrierNeighbors ends a)]
        have := h a ha
        omega) noPower (le_refl (Nat.card B))
  letI := inst
  exact hJ (minimal.2.2.2 X J hX hm (lt_of_le_of_lt hsize small))

/-- Count the routes incident at a carrier, allowing unused midpoints. -/
noncomputable def uses [Fintype B] (ends : B → Finset A) (a : A) : ℕ :=
  ∑ b, if a ∈ ends b then 1 else 0

private theorem uses_card [Fintype B] (ends : B → Finset A) (a : A) :
    uses ends a = Nat.card {b // a ∈ ends b} := by
  classical
  simp [uses, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Discard unused midpoints before applying the order bound. -/
theorem exists_low_with_unused [Fintype A] [Fintype B]
    {G : SimpleGraph V} (minimal : IsOrderMinimalCounterexample G)
    (vertex : A ⊕ B → V) (inj : Function.Injective vertex) (ends : B → Finset A)
    (edges : ∀ b a, a ∈ ends b → G.Adj (vertex (.inl a)) (vertex (.inr b)))
    (two : ∀ b, (ends b).card = 0 ∨ (ends b).card = 2)
    (active : ∃ b, (ends b).Nonempty) (free : A)
    (small : 2 * Nat.card A - 1 < Nat.card V) :
    ∃ a ≠ free, 0 < uses ends a ∧ uses ends a < 3 := by
  classical
  let M := {b : B // (ends b).Nonempty}
  obtain ⟨b,hb⟩ := active
  letI : Nonempty M := ⟨⟨b,hb⟩⟩
  let inc : A ⊕ M → A ⊕ B := Sum.map id Subtype.val
  have hi : Function.Injective inc := Sum.map_injective.mpr ⟨Function.injective_id, Subtype.val_injective⟩
  obtain ⟨a,ha,hlo,hhi⟩ := exists_low_active_carrier minimal (vertex ∘ inc) (inj.comp hi)
    (fun m : M => ends m.val) (fun m => edges m.val)
    (fun m => (two m.val).resolve_left (Nat.ne_of_gt (Finset.card_pos.mpr m.property)))
    free small
  let e : {m : M // a ∈ ends m.val} ≃ {b : B // a ∈ ends b} :=
    { toFun := fun m => ⟨m.val.val,m.property⟩
      invFun := fun b => ⟨⟨b.val,⟨a,b.property⟩⟩,b.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, ← uses_card] at hlo hhi
  exact ⟨a,ha,hlo,hhi⟩

/-- Use the apex itself as an additional midpoint on the deficient columns.
If their cardinality is zero or two, every ordinary active carrier is repaired. -/
theorem exclude_zero_two_marks [Fintype A] [Fintype B]
    {G : SimpleGraph V} (minimal : IsOrderMinimalCounterexample G)
    (vertex : A ⊕ Option B → V) (inj : Function.Injective vertex)
    (ends : B → Finset A) (D : Finset A) (free : A)
    (edges : ∀ b a, a ∈ ends b → G.Adj (vertex (.inl a)) (vertex (.inr (some b))))
    (spokes : ∀ a ∈ D, G.Adj (vertex (.inl a)) (vertex (.inr none)))
    (two : ∀ b, (ends b).card = 0 ∨ (ends b).card = 2)
    (active : ∃ b, (ends b).Nonempty)
    (deficit : ∀ a ≠ free, if a ∈ D then 2 ≤ uses ends a
      else uses ends a = 0 ∨ 3 ≤ uses ends a)
    (small : 2 * Nat.card A - 1 < Nat.card V) : D.card ≠ 0 ∧ D.card ≠ 2 := by
  classical
  suffices h : ¬ (D.card = 0 ∨ D.card = 2) by tauto
  intro h
  let aug : Option B → Finset A := fun b => b.elim D ends
  obtain ⟨a,ha,hl,hu⟩ := exists_low_with_unused minimal vertex inj aug
    (by rintro (_|b); exact spokes; exact edges b)
    (by rintro (_|b); exact h; exact two b)
    (by obtain ⟨b,hb⟩ := active; exact ⟨some b,hb⟩) free small
  have count : uses aug a = (if a ∈ D then 1 else 0) + uses ends a := by
    unfold uses
    rw [Fintype.sum_option]
    rfl
  specialize deficit a ha
  by_cases hm : a ∈ D <;> simp [hm] at count deficit <;> omega

/-- Without a prescribed free carrier, as many as three marked carriers
could be repaired: pair two through the apex and leave one exceptional. -/
theorem four_marked_carriers [Fintype A] [Nonempty A] [Fintype B]
    {G : SimpleGraph V} (minimal : IsOrderMinimalCounterexample G)
    (vertex : A ⊕ Option B → V) (inj : Function.Injective vertex)
    (ends : B → Finset A) (D : Finset A)
    (edges : ∀ b a, a ∈ ends b → G.Adj (vertex (.inl a)) (vertex (.inr (some b))))
    (spokes : ∀ a ∈ D, G.Adj (vertex (.inl a)) (vertex (.inr none)))
    (two : ∀ b, (ends b).card = 0 ∨ (ends b).card = 2)
    (active : ∃ b, (ends b).Nonempty)
    (deficit : ∀ a, if a ∈ D then 2 ≤ uses ends a
      else uses ends a = 0 ∨ 3 ≤ uses ends a)
    (small : 2 * Nat.card A - 1 < Nat.card V) : 4 ≤ D.card := by
  classical
  obtain ⟨a⟩ := ‹Nonempty A›
  have base := exclude_zero_two_marks minimal vertex inj ends D a edges spokes two active
    (fun v _ => deficit v) small
  have pos : D.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero base.1)
  obtain ⟨z,hz⟩ := pos
  have rest := exclude_zero_two_marks minimal vertex inj ends (D.erase z) z edges
    (fun v h => spokes v (Finset.mem_of_mem_erase h)) two active
    (fun v hv => by by_cases hd : v ∈ D <;> simpa [hv,hd] using deficit v) small
  rw [Finset.card_erase_of_mem hz] at rest
  omega

end Erdos64.EightNeighborApex





