import Erdos64.SchurTranspose

namespace Erdos64.EightNeighborApex
open scoped Classical
universe u
variable {U W : Type u} [Fintype U] [Fintype W]

/-- Fix boundary values d and a desired full row vector h. The ordinary
equations determine the remaining columns uniquely. Their extension
solves the full system exactly when the boundary equation is satisfied. -/
theorem schur_extension (adj : U → W → Prop) (T : U → Prop) (S : W → Prop)
    (inv : Function.Bijective (adjacencyMap fun (u : {u // ¬ T u}) (w : {w // ¬ S w}) => adj u.val w.val))
    (d : {w // S w} → ZMod 2) (h : U → ZMod 2) :
    let F := LinearEquiv.ofBijective _ inv
    let B := adjacencyMap fun (u : {u // T u}) (w : {w // ¬ S w}) => adj u.val w.val
    ∃! b : W → ZMod 2, (∀ s : {w // S w}, b s.val = d s) ∧
      (∀ u : {u // ¬ T u}, adjacencyMap adj b u.val = h u.val) ∧
      (adjacencyMap adj b = h ↔ boundarySchur adj T S inv d =
        (fun u : {u // T u} => h u.val) + B (F.symm (fun u : {u // ¬ T u} => h u.val))) := by
  classical
  intro F B
  let D := adjacencyMap fun (u : {u // ¬ T u}) (w : {w // S w}) => adj u.val w.val
  let C := adjacencyMap fun (u : {u // T u}) (w : {w // S w}) => adj u.val w.val
  let h₀ (u : {u // ¬ T u}) := h u.val
  let b₀ := F.symm (h₀ - D d)
  let b (w : W) := if hw : S w then d ⟨w,hw⟩ else b₀ ⟨w,hw⟩
  have eval {I J : Type u} [Fintype I] [Fintype J] (a : I → J → Prop) (v : J → ZMod 2) (i : I) :
      adjacencyMap a v i = ∑ j, if a i j then v j else 0 := by
    rw [← Finset.sum_filter]
    simp [adjacencyMap,LinearMap.sum_apply]
  have split (v : W → ZMod 2) (u : U) : adjacencyMap adj v u =
      (∑ w : {w // S w}, if adj u w.val then v w.val else 0) +
      ∑ w : {w // ¬ S w}, if adj u w.val then v w.val else 0 := by
    rw [eval]
    exact (Fintype.sum_subtype_add_sum_subtype S (fun w => if adj u w then v w else 0)).symm
  have ordinary (v : W → ZMod 2) (u : {u // ¬ T u}) : adjacencyMap adj v u.val =
      D (fun w => v w.val) u + F (fun w => v w.val) u := by
    change _ = adjacencyMap _ _ u + adjacencyMap _ _ u
    simpa only [eval] using split v u.val
  have marked (u : {u // T u}) : adjacencyMap adj b u.val = C d u + B b₀ u := by
    rw [split]
    simp only [C,B,eval]
    apply congrArg₂ (· + ·) <;> apply Finset.sum_congr rfl <;> intro w _
    · simp [b,w.property]
    · simp [b,w.property]
  have vals : ∀ w : {w // S w}, b w.val = d w := fun w => by simp [b,w.property]
  have rest : (fun w : {w // ¬ S w} => b w.val) = b₀ := by funext w; simp [b,w.property]
  have rows (u : {u // ¬ T u}) : adjacencyMap adj b u.val = h u.val := by
    rw [ordinary,funext vals,rest]
    simp [b₀,h₀]
  have bc (u : {u // T u}) : adjacencyMap adj b u.val =
      boundarySchur adj T S inv d u + B (F.symm h₀) u := by
    rw [marked]
    change C d u + B (F.symm (h₀ - D d)) u = (C d u + B (F.symm (D d)) u) + _
    simp [sub_eq_add_neg,add_comm,add_left_comm]
  refine ⟨b,⟨vals,rows,?_⟩,?_⟩
  · constructor
    · intro eq
      funext u
      have e := (bc u).symm.trans (congrFun eq u.val)
      change _ = h u.val + _
      rw [← e]
      have twice : ∀ q : ZMod 2, q + q = 0 := by decide
      simp [h₀,add_assoc,twice]
    · intro eq
      funext u
      by_cases hu : T u
      · have e := congrFun eq (⟨u,hu⟩ : {u // T u})
        have h' := bc ⟨u,hu⟩
        rw [e] at h'
        simpa [Pi.add_apply,add_assoc,show ∀ q : ZMod 2, q + q = 0 by decide,h₀] using h'
      · exact rows ⟨u,hu⟩
  · rintro v ⟨hs,hr,_⟩
    have eq : F (fun w => v w.val) = h₀ - D d := by
      funext u
      have e := hr u
      rw [ordinary,funext hs] at e
      change _ = h u.val - D d u
      exact eq_sub_of_add_eq (by simpa [add_comm] using e)
    have unique := F.injective (eq.trans (F.apply_symm_apply _).symm)
    funext w
    by_cases hw : S w
    · exact (hs ⟨w,hw⟩).trans (vals ⟨w,hw⟩).symm
    · exact (congrFun unique ⟨w,hw⟩).trans (congrFun rest ⟨w,hw⟩).symm

end Erdos64.EightNeighborApex
