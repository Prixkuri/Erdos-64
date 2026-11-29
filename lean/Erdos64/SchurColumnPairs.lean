import Erdos64.SchurLabelTriangle

namespace Erdos64.EightNeighborApex
open ShortCycleReductions
open scoped Classical

universe u
variable {U W : Type u} [Fintype U] [Fintype W] [DecidableEq U]

/-- The boundary image of the unit at a row, obtained by eliminating the
ordinary rows. This fixes the labels used in the two-column obstruction. -/
noncomputable def rowCode (adj : U → W → Prop) (T : U → Prop) (S : W → Prop)
    (inv : Function.Bijective (adjacencyMap fun (u : {u // ¬ T u}) (w : {w // ¬ S w}) => adj u.val w.val))
    (r : U) : {u // T u} → ZMod 2 :=
  let h : U → ZMod 2 := Pi.single r 1
  let F := LinearEquiv.ofBijective _ inv
  let B := adjacencyMap fun (u : {u // T u}) (w : {w // ¬ S w}) => adj u.val w.val
  (fun t => h t.val) + B (F.symm (fun u => h u.val))

private theorem restricted_unit (T : U → Prop) (r : {u // T u}) :
    (fun t : {u // T u} => (Pi.single r.val 1 : U → ZMod 2) t.val) = Pi.single r 1 := by
  classical
  funext t
  simp [Pi.single_apply,Subtype.ext_iff]

private theorem outside_unit (T : U → Prop) (r : U) (off : ¬ T r) :
    (fun t : {u // T u} => (Pi.single r 1 : U → ZMod 2) t.val) = 0 := by
  classical
  funext t
  have ne : t.val ≠ r := fun eq => off (eq ▸ t.property)
  simp [ne]

theorem marked_rowCode (adj : U → W → Prop) (T : U → Prop) (S : W → Prop) (inv)
    (r : {u // T u}) : rowCode adj T S inv r.val = Pi.single r 1 := by
  simp [rowCode,restricted_unit T r,outside_unit (fun u => ¬ T u) r.val (not_not.mpr r.property)]

theorem ordinary_rowCode (adj : U → W → Prop) (T : U → Prop) (S : W → Prop) (inv)
    (r : {u // ¬ T u}) : rowCode adj T S inv r.val =
    (adjacencyMap fun (u : {u // T u}) (w : {w // ¬ S w}) => adj u.val w.val)
      ((LinearEquiv.ofBijective _ inv).symm (Pi.single r 1)) := by
  simp [rowCode,restricted_unit (fun u => ¬ T u) r,outside_unit T r.val r.property]

/-- The explicit labels obey both column identities of Schur elimination. -/
theorem rowCode_column_sums [DecidableEq W] (adj : U → W → Prop) (T : U → Prop) (S : W → Prop) (inv) :
    let label := rowCode adj T S inv
    (∀ w : {w // ¬ S w}, ∑ u ∈ Finset.univ.filter (fun u => adj u w.val), label u = 0) ∧
    (∀ w : {w // S w}, ∑ u ∈ Finset.univ.filter (fun u => adj u w.val), label u =
      boundarySchur adj T S inv (Pi.single w 1)) := by
  classical
  intro L
  obtain ⟨label,marked,ordinary,zero,boundary⟩ := schur_row_labels adj T S inv
  have same : label = L := by
    funext r
    by_cases h : T r
    · let t : {u // T u} := ⟨r,h⟩
      change label t.val = rowCode adj T S inv t.val
      rw [marked t,marked_rowCode]
      funext i
      simp [Pi.single_apply]
    · let t : {u // ¬ T u} := ⟨r,h⟩
      change label t.val = rowCode adj T S inv t.val
      rw [ordinary t,ordinary_rowCode]
      congr 2
      funext i
      simp [Pi.single_apply]
  subst label
  refine ⟨zero,fun w => ?_⟩
  rw [boundary w]
  change boundarySchur adj T S inv _ = boundarySchur adj T S inv _
  congr 1
  funext i
  simp [Pi.single_apply]

/-- Two distinct columns never sum to any vertex label. -/
theorem apex_no_column_pair_label [Fintype V] (G : SimpleGraph V)
    (m : IsOrderMinimalCounterexample G) (x : V)
    (cubic : ∀ v, v ≠ x → Nat.card (G.neighborSet v) = 3)
    (W U : Set V) (hW : G.IsIndepSet W) (hU : G.IsIndepSet U)
    (dis : Disjoint W U) (cover : W ∪ U = ({x} : Set V)ᶜ) :
    let T := fun u : U => G.Adj u.val x
    let S := fun w : W => G.Adj w.val x
    let adj := fun (u : U) (w : W) => G.Adj u.val w.val
    let inv := ordinary_adjacency_bijective G m x cubic W U hW hU dis cover
    let K := boundarySchur adj T S inv
    ∀ (a b : {w // S w}), a ≠ b → ∀ r : U,
      K (Pi.single a 1) + K (Pi.single b 1) ≠ rowCode adj T S inv r := by
  classical
  intro T S adj inv K a b ab r
  let d : {w // S w} → ZMod 2 := Pi.single a 1 + Pi.single b 1
  have supp : bitSupport d = {a,b} := by
    ext i
    by_cases h : i = a <;> by_cases e : i = b <;> simp_all [bitSupport,d,Pi.single_apply]
  have two : (bitSupport d).card = 2 := by simp [supp,ab]
  have rule := apex_schur_no_two_preimage G m x cubic W U hW hU dis cover r d two
  change K d ≠ rowCode adj T S inv r at rule
  simpa only [d,map_add] using rule

/-- Two consecutive column edges forbid the edge joining their outer ends.
The shared corner can also be the auxiliary vertex of two singleton columns. -/
theorem apex_no_two_step_label_edge [Fintype V] (G : SimpleGraph V)
    (m : IsOrderMinimalCounterexample G) (x : V)
    (cubic : ∀ v, v ≠ x → Nat.card (G.neighborSet v) = 3)
    (W U : Set V) (hW : G.IsIndepSet W) (hU : G.IsIndepSet U)
    (dis : Disjoint W U) (cover : W ∪ U = ({x} : Set V)ᶜ) :
    let T := fun u : U => G.Adj u.val x
    let S := fun w : W => G.Adj w.val x
    let adj := fun (u : U) (w : W) => G.Adj u.val w.val
    let inv := ordinary_adjacency_bijective G m x cubic W U hW hU dis cover
    let K := boundarySchur adj T S inv
    ∀ (a b : {w // S w}), a ≠ b → ∀ i j k : Option {u // T u},
      K (Pi.single a 1) = edgeCode i j → K (Pi.single b 1) = edgeCode j k →
      ∀ r : U, rowCode adj T S inv r ≠ edgeCode i k := by
  classical
  intro T S adj inv K a b ab i j k one two r eq
  apply apex_no_column_pair_label G m x cubic W U hW hU dis cover a b ab r
  change K (Pi.single a 1) + K (Pi.single b 1) = rowCode adj T S inv r
  rw [one,two,eq]
  funext t
  exact (by decide : ∀ p q s : ZMod 2, (p+q)+(q+s)=p+s) _ _ _

/-- In particular the boundary graph cannot consist entirely of isolated matching edges. -/
theorem apex_missing_unit_column [Fintype V] (G : SimpleGraph V)
    (m : IsOrderMinimalCounterexample G) (x : V)
    (cubic : ∀ v, v ≠ x → Nat.card (G.neighborSet v) = 3)
    (W U : Set V) (hW : G.IsIndepSet W) (hU : G.IsIndepSet U)
    (dis : Disjoint W U) (cover : W ∪ U = ({x} : Set V)ᶜ) :
    let T := fun u : U => G.Adj u.val x
    let S := fun w : W => G.Adj w.val x
    let adj := fun (u : U) (w : W) => G.Adj u.val w.val
    let inv := ordinary_adjacency_bijective G m x cubic W U hW hU dis cover
    let K := boundarySchur adj T S inv
    ∃ t : {u // T u}, ∀ c : {w // S w}, K (Pi.single c 1) ≠ Pi.single t 1 := by
  classical
  intro T S adj inv K
  by_contra! units
  let L := rowCode adj T S inv
  have single (r : U) : ∃ t : {u // T u}, L r = Pi.single t 1 := by
    by_cases h : T r
    · exact ⟨⟨r,h⟩,marked_rowCode adj T S inv ⟨r,h⟩⟩
    let u : {r // ¬ T r} := ⟨r,h⟩
    have low : (bitSupport (L r)).card = 1 ∨ (bitSupport (L r)).card = 2 := by
      change (bitSupport (rowCode adj T S inv u.val)).card = 1 ∨
        (bitSupport (rowCode adj T S inv u.val)).card = 2
      rw [ordinary_rowCode]
      exact apex_ordinary_label_weight G m x cubic W U hW hU dis cover u
    obtain ⟨a,b,ab,eq⟩ := exists_edgeCode (L r) low
    cases a with
    | none =>
      cases b with
      | none => exact (ab rfl).elim
      | some j => exact ⟨j,by simpa [edgeCode,vertexCode] using eq⟩
    | some i =>
      cases b with
      | none => exact ⟨i,by simpa [edgeCode,vertexCode] using eq⟩
      | some j =>
        obtain ⟨c,hc⟩ := units i
        obtain ⟨d,hd⟩ := units j
        have ij : i ≠ j := by simpa using ab
        have diff : c ≠ d := by
          rintro rfl
          have atI := congrFun (hc.symm.trans hd) i
          simp [ij] at atI
        have forbid := apex_no_column_pair_label G m x cubic W U hW hU dis cover c d diff r
        exact (forbid (hc ▸ hd ▸ eq.symm)).elim
  have fu := (four_cubic_neighbors_of_vertex_deletion G m x hW hU dis cover).2
  obtain ⟨v,hv⟩ := Set.nonempty_of_ncard_ne_zero (show
    {v ∈ G.neighborSet x ∩ U | Nat.card (G.neighborSet v) = 3}.ncard ≠ 0 by omega)
  let t : {u // T u} := ⟨⟨v,hv.1.2⟩,hv.1.1.symm⟩
  obtain ⟨w,col⟩ := units t
  let N := Finset.univ.filter fun u : U => adj u w.val
  have two : N.card = 2 := by
    have cnt := opposite_shore_count G x W U hW cover cubic w.val
    change N.card = if S w.val then 2 else 3 at cnt
    simpa [w.property] using cnt
  obtain ⟨a,b,ab,neigh⟩ := Finset.card_eq_two.mp two
  have total := (rowCode_column_sums adj T S inv).2 w
  change ∑ u ∈ N, L u = K (Pi.single w 1) at total
  obtain ⟨i,hi⟩ := single a
  obtain ⟨j,hj⟩ := single b
  have parity := congrArg (fun f : {u // T u} → ZMod 2 => ∑ k, f k) total
  simp [neigh,ab,col,hi,hj,Finset.sum_add_distrib,Pi.single_apply] at parity

end Erdos64.EightNeighborApex
