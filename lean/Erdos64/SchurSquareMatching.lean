import Erdos64.SchurCoordinateProjection

namespace Erdos64.EightNeighborApex
open scoped Classical

variable {M I C U : Type*} [Fintype I] [DecidableEq I]

/-- The two bits record the side of the cut and the color within that side.
The auxiliary vertex has both bits zero. -/
def squareMark : Fin 4 ⊕ M → ZMod 2 := Sum.elim (fun _ => 1) (fun _ => 0)
def squareColor : Fin 4 ⊕ M → ZMod 2 := Sum.elim (fun a => (a.val : ZMod 2)) (fun _ => 1)

private theorem square_steps : ∀ i j : Fin 4, i ≠ j → (i.val : ZMod 2) = j.val →
    ∃ k : Fin 4, k = i+1 ∧ j = k+1 ∧ i ≠ k := by decide +kernel

private theorem square_flip : ∀ i : Fin 4, (i.val : ZMod 2) + ((i+1 : Fin 4).val : ZMod 2) = 1 := by
  decide +kernel

private theorem eval_vertex (f : I → ZMod 2) (v : Option I) :
    dotProduct f (vertexCode v) = v.elim 0 f := by
  cases v <;> simp [vertexCode,dotProduct_single]

private theorem eval_edge (f : I → ZMod 2) (a b : Option I) :
    dotProduct f (edgeCode a b) = a.elim 0 f + b.elim 0 f := by
  simp [edgeCode,dotProduct_add,eval_vertex]

/-- Every actual column lies within one side and has opposite endpoint colors. -/
theorem square_matching_column_bits
    (idx : Fin 4 ⊕ M ≃ I) (col : Fin 4 ⊕ M ≃ C) (K : C → I → ZMod 2)
    (square : ∀ k, K (col (.inl k)) = edgeCode (some (idx (.inl k))) (some (idx (.inl (k+1)))))
    (matching : ∀ h, K (col (.inr h)) = edgeCode none (some (idx (.inr h)))) (w : C) :
    dotProduct (squareMark ∘ idx.symm) (K w) = 0 ∧
    dotProduct (squareColor ∘ idx.symm) (K w) = 1 := by
  obtain ⟨k,rfl⟩ := col.surjective w
  cases k with
  | inl k => simp [square,eval_edge,squareMark,squareColor,square_flip,show (1+1 : ZMod 2) = 0 by decide]
  | inr h => simp [matching,eval_edge,squareMark,squareColor]

/-- For distinct corners, having the same side and the same color would make
their edge the sum of two distinct columns. This includes all matching counts. -/
theorem square_matching_label_bits
    (idx : Fin 4 ⊕ M ≃ I) (col : Fin 4 ⊕ M ≃ C) (K : C → I → ZMod 2)
    (square : ∀ k, K (col (.inl k)) = edgeCode (some (idx (.inl k))) (some (idx (.inl (k+1)))))
    (matching : ∀ h, K (col (.inr h)) = edgeCode none (some (idx (.inr h))))
    (v : I → ZMod 2) (low : (bitSupport v).card = 1 ∨ (bitSupport v).card = 2)
    (exclude : ∀ a b, a ≠ b → K a + K b ≠ v) :
    dotProduct (squareMark ∘ idx.symm) v = 0 → dotProduct (squareColor ∘ idx.symm) v = 1 := by
  classical
  obtain ⟨a,b,ne,rfl⟩ := exists_edgeCode v low
  cases a with
  | none =>
    cases b with
    | none => exact (ne rfl).elim
    | some j =>
      obtain ⟨k,rfl⟩ := idx.surjective j
      cases k <;> simp [eval_edge,squareMark,squareColor]
  | some i =>
    obtain ⟨p,rfl⟩ := idx.surjective i
    cases b with
    | none => cases p <;> simp [eval_edge,squareMark,squareColor]
    | some j =>
      obtain ⟨q,rfl⟩ := idx.surjective j
      cases p with
      | inl p =>
        cases q with
        | inr q => simp [eval_edge,squareMark]
        | inl q =>
          have diff : p ≠ q := by intro h; subst q; exact ne rfl
          intro _
          simp only [eval_edge,Option.elim_some,Function.comp_apply,Equiv.symm_apply_apply,squareColor,Sum.elim_inl]
          by_contra bad
          have same : (p.val : ZMod 2) = q.val :=
            (by decide : ∀ a b : ZMod 2, a+b ≠ 1 → a=b) _ _ bad
          obtain ⟨k,rfl,rfl,distinct⟩ := square_steps p q diff same
          apply exclude (col (.inl p)) (col (.inl (p+1))) (col.injective.ne (Sum.inl_injective.ne distinct))
          rw [square,square]
          funext i
          exact (by decide : ∀ x y z : ZMod 2, (x+y)+(y+z)=x+z) _ _ _
      | inr p =>
        cases q with
        | inl q => simp [eval_edge,squareMark]
        | inr q =>
          have diff : p ≠ q := by intro h; subst q; exact ne rfl
          exfalso
          apply exclude (col (.inr p)) (col (.inr q)) (col.injective.ne (Sum.inr_injective.ne diff))
          simp [matching,edgeCode,vertexCode]

end Erdos64.EightNeighborApex
