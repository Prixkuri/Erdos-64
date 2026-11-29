import Erdos64.SchurOrdinaryBlock

namespace Erdos64.EightNeighborApex
open scoped Classical
universe u
variable {U W : Type u} [Fintype U] [Fintype W]

/-- Eliminate the ordinary columns. The boundary operator is C + B F⁻¹ D.
The row labels are its incidence representation, with unit labels at
marked rows and zero column sum at every ordinary column. -/
def SchurLabelEquations (adj : U → W → Prop) (T : U → Prop) (S : W → Prop)
    (inv : Function.Bijective (adjacencyMap fun (u : {u // ¬ T u}) (w : {w // ¬ S w}) => adj u.val w.val)) : Prop :=
    let F := LinearEquiv.ofBijective _ inv
    let B := adjacencyMap fun (u : {u // T u}) (w : {w // ¬ S w}) => adj u.val w.val
    let C := adjacencyMap fun (u : {u // T u}) (w : {w // S w}) => adj u.val w.val
    let D := adjacencyMap fun (u : {u // ¬ T u}) (w : {w // S w}) => adj u.val w.val
    let K := C + B.comp (F.symm.toLinearMap.comp D)
    ∃ label : U → {u // T u} → ZMod 2,
      (∀ t : {u // T u}, label t.val = Pi.single t 1) ∧
      (∀ u : {u // ¬ T u}, label u.val = B (F.symm (Pi.single u 1))) ∧
      (∀ w : {w // ¬ S w}, ∑ u ∈ Finset.univ.filter (fun u => adj u w.val), label u = 0) ∧
      (∀ w : {w // S w}, ∑ u ∈ Finset.univ.filter (fun u => adj u w.val), label u = K (Pi.single w 1))

theorem schur_row_labels (adj : U → W → Prop) (T : U → Prop) (S : W → Prop)
    (inv : Function.Bijective (adjacencyMap fun (u : {u // ¬ T u}) (w : {w // ¬ S w}) => adj u.val w.val)) :
    SchurLabelEquations adj T S inv := by
  classical
  unfold SchurLabelEquations
  intro F B C D K
  let R (P : U → Prop) : (U → ZMod 2) →ₗ[ZMod 2] ({u // P u} → ZMod 2) :=
    LinearMap.pi fun u => LinearMap.proj u.val
  let P := R T + B.comp (F.symm.toLinearMap.comp (R fun u => ¬ T u))
  let label (u : U) := P (Pi.single u 1)
  have restrict (p : U → Prop) (t : {u // p u}) :
      R p (Pi.single t.val 1) = Pi.single t 1 := by
    funext j
    simp [R,Pi.single_apply,Subtype.ext_iff]
  have outside (p : U → Prop) (u : U) (h : ¬ p u) : R p (Pi.single u 1) = 0 := by
    funext j
    have ne : j.val ≠ u := fun eq => h (eq ▸ j.property)
    simp [R,ne]
  refine ⟨label,?_,?_,?_,?_⟩
  · intro t
    simp [label,P,restrict T t,outside (fun u => ¬ T u) t.val (not_not.mpr t.property)]
  · intro u
    simp [label,P,restrict (fun u => ¬ T u) u,outside T u.val u.property]
  all_goals
    intro w
    let v (u : U) : ZMod 2 := if adj u w.val then 1 else 0
    have vec : ∑ u ∈ Finset.univ.filter (fun u => adj u w.val), Pi.single u (1 : ZMod 2) = v := by
      funext j
      simp [v,Finset.sum_apply]
    change (∑ u ∈ Finset.univ.filter (fun u => adj u w.val), P (Pi.single u 1)) = _
    rw [← map_sum,vec]
  · have ordinary : R (fun u => ¬ T u) v = F (Pi.single w 1) := by
      funext j
      simp [R,v,F,adjacencyMap,LinearMap.sum_apply,Finset.sum_pi_single']
    have marked : R T v = B (Pi.single w 1) := by
      funext j
      simp [R,v,B,adjacencyMap,LinearMap.sum_apply,Finset.sum_pi_single']
    simp [P,ordinary,marked]
    funext t
    exact (by decide : ∀ a : ZMod 2, a + a = 0) _
  · have ordinary : R (fun u => ¬ T u) v = D (Pi.single w 1) := by
      funext j
      simp [R,v,D,adjacencyMap,LinearMap.sum_apply,Finset.sum_pi_single']
    have marked : R T v = C (Pi.single w 1) := by
      funext j
      simp [R,v,C,adjacencyMap,LinearMap.sum_apply,Finset.sum_pi_single']
    simp [P,K,ordinary,marked]

/-- Apply elimination directly to the two shores of the actual graph. -/
theorem apex_schur_row_labels {V : Type u} [Fintype V] (G : SimpleGraph V)
    (m : ShortCycleReductions.IsOrderMinimalCounterexample G) (x : V)
    (ordinary : ∀ v, v ≠ x → Nat.card (G.neighborSet v) = 3)
    (W U : Set V) (hW : G.IsIndepSet W) (hU : G.IsIndepSet U)
    (dis : Disjoint W U) (cover : W ∪ U = ({x} : Set V)ᶜ) :
    SchurLabelEquations (fun (u : U) (w : W) => G.Adj u.val w.val)
      (fun u => G.Adj u.val x) (fun w => G.Adj w.val x)
      (ordinary_adjacency_bijective G m x ordinary W U hW hU dis cover) :=
  schur_row_labels _ _ _ _

end Erdos64.EightNeighborApex
