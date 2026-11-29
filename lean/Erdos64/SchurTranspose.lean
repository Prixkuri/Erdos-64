import Erdos64.SchurRowWeight
import Mathlib.LinearAlgebra.Matrix.DotProduct

namespace Erdos64.EightNeighborApex
open scoped Classical
universe u
variable {U W V : Type u} [Fintype U] [Fintype W]

/-- The binary boundary operator on prescribed marked-column values. -/
noncomputable def boundarySchur (adj : U → W → Prop) (T : U → Prop) (S : W → Prop)
    (inv : Function.Bijective (adjacencyMap fun (u : {u // ¬ T u}) (w : {w // ¬ S w}) => adj u.val w.val)) :
    ({w // S w} → ZMod 2) →ₗ[ZMod 2] ({u // T u} → ZMod 2) :=
  let F := LinearEquiv.ofBijective _ inv
  let B := adjacencyMap fun (u : {u // T u}) (w : {w // ¬ S w}) => adj u.val w.val
  let C := adjacencyMap fun (u : {u // T u}) (w : {w // S w}) => adj u.val w.val
  let D := adjacencyMap fun (u : {u // ¬ T u}) (w : {w // S w}) => adj u.val w.val
  C + B.comp (F.symm.toLinearMap.comp D)

private theorem adjacency_pairing (adj : U → W → Prop) (rev : W → U → Prop)
    (sym : ∀ u w, adj u w ↔ rev w u) (x : U → ZMod 2) (y : W → ZMod 2) :
    dotProduct x (adjacencyMap adj y) = dotProduct (adjacencyMap rev x) y := by
  classical
  have eval {I J : Type u} [Fintype I] [Fintype J] (a : I → J → Prop) (b : J → ZMod 2) (i : I) :
      adjacencyMap a b i = ∑ j, if a i j then b j else 0 := by
    rw [← Finset.sum_filter]
    simp [adjacencyMap,LinearMap.sum_apply]
  simp only [dotProduct,eval,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  apply Finset.sum_congr rfl
  intro u _
  by_cases h : adj u w
  · simp [h,(sym u w).mp h]
  · simp [h,mt (sym u w).mpr h]

/-- Reversing the two shores transposes the Schur complement, including
the contribution of the inverse ordinary block. -/
theorem boundarySchur_pairing (adj : U → W → Prop) (rev : W → U → Prop)
    (sym : ∀ u w, adj u w ↔ rev w u) (T : U → Prop) (S : W → Prop)
    (inv : Function.Bijective (adjacencyMap fun (u : {u // ¬ T u}) (w : {w // ¬ S w}) => adj u.val w.val))
    (rinv : Function.Bijective (adjacencyMap fun (w : {w // ¬ S w}) (u : {u // ¬ T u}) => rev w.val u.val))
    (x : {u // T u} → ZMod 2) (y : {w // S w} → ZMod 2) :
    dotProduct x (boundarySchur adj T S inv y) = dotProduct (boundarySchur rev S T rinv x) y := by
  classical
  let F := LinearEquiv.ofBijective _ inv
  let R := LinearEquiv.ofBijective _ rinv
  let b := F.symm (adjacencyMap (fun (u : {u // ¬ T u}) (w : {w // S w}) => adj u.val w.val) y)
  let c := R.symm (adjacencyMap (fun (w : {w // ¬ S w}) (u : {u // T u}) => rev w.val u.val) x)
  have mid : dotProduct (R c) b = dotProduct c (F b) :=
    (adjacency_pairing (fun (u : {u // ¬ T u}) (w : {w // ¬ S w}) => adj u.val w.val)
      (fun w u => rev w.val u.val) (fun u w => sym u.val w.val) c b).symm
  simp only [b,c,LinearEquiv.apply_symm_apply] at mid
  unfold boundarySchur
  simp only [LinearMap.add_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,dotProduct_add,add_dotProduct]
  apply congrArg₂ (· + ·)
  · exact adjacency_pairing (fun (u : {u // T u}) (w : {w // S w}) => adj u.val w.val)
      (fun w u => rev w.val u.val) (fun u w => sym u.val w.val) x y
  · exact (adjacency_pairing (fun (u : {u // T u}) (w : {w // ¬ S w}) => adj u.val w.val)
      (fun w u => rev w.val u.val) (fun u w => sym u.val w.val) x b).trans
      (mid.trans (adjacency_pairing (fun (u : {u // ¬ T u}) (w : {w // S w}) => adj u.val w.val)
      (fun w u => rev w.val u.val) (fun u w => sym u.val w.val) c y))

/-- Entrywise transpose identity in the actual graph on both orientations
of its bipartite deletion. -/
theorem apex_schur_transpose [Fintype V] (G : SimpleGraph V)
    (m : ShortCycleReductions.IsOrderMinimalCounterexample G) (x : V)
    (cubic : ∀ v, v ≠ x → Nat.card (G.neighborSet v) = 3)
    (W U : Set V) (hW : G.IsIndepSet W) (hU : G.IsIndepSet U)
    (dis : Disjoint W U) (cover : W ∪ U = ({x} : Set V)ᶜ) :
    let T := fun u : U => G.Adj u.val x
    let S := fun w : W => G.Adj w.val x
    let K := boundarySchur (fun (u : U) (w : W) => G.Adj u.val w.val) T S
      (ordinary_adjacency_bijective G m x cubic W U hW hU dis cover)
    let KT := boundarySchur (fun (w : W) (u : U) => G.Adj w.val u.val) S T
      (ordinary_adjacency_bijective G m x cubic U W hU hW dis.symm (by rwa [Set.union_comm]))
    ∀ (u : {u // T u}) (w : {w // S w}), K (Pi.single w 1) u = KT (Pi.single u 1) w := by
  classical
  intro T S K KT u w
  have h := boundarySchur_pairing (fun (u : U) (w : W) => G.Adj u.val w.val)
    (fun (w : W) (u : U) => G.Adj w.val u.val) (fun _ _ => G.adj_comm _ _) T S
    (ordinary_adjacency_bijective G m x cubic W U hW hU dis cover)
    (ordinary_adjacency_bijective G m x cubic U W hU hW dis.symm (by rwa [Set.union_comm]))
    (Pi.single u 1) (Pi.single w 1)
  simpa only [single_dotProduct,one_mul,dotProduct_single,mul_one] using h

end Erdos64.EightNeighborApex
