import Erdos64.SchurMatching

namespace Erdos64.EightNeighborApex
open scoped Classical
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Omitting the auxiliary vertex amounts to assigning it the zero vector. -/
noncomputable def vertexCode : Option I → I → ZMod 2
  | none => 0
  | some i => Pi.single i 1

noncomputable def edgeCode (a b : Option I) := vertexCode a + vertexCode b

/-- Each sparse nonzero label is an edge in the enlarged coordinate set. -/
theorem exists_edgeCode (v : I → ZMod 2)
    (low : (bitSupport v).card = 1 ∨ (bitSupport v).card = 2) :
    ∃ a b : Option I, a ≠ b ∧ v = edgeCode a b := by
  classical
  have val (i : I) : v i = if i ∈ bitSupport v then 1 else 0 := by
    have test : ∀ z : ZMod 2, z = if z ≠ 0 then 1 else 0 := by decide
    simpa [bitSupport] using test (v i)
  rcases low with one|two
  · obtain ⟨a,ha⟩ := Finset.card_eq_one.mp one
    refine ⟨none,some a,by simp,?_⟩
    funext i
    rw [val i,ha]
    simp [edgeCode,vertexCode,Pi.single_apply,eq_comm]
  · obtain ⟨a,b,ab,h⟩ := Finset.card_eq_two.mp two
    refine ⟨some a,some b,by simpa,?_⟩
    funext i
    rw [val i,h]
    by_cases ha : i = a
    · subst i; simp [edgeCode,vertexCode,Pi.single_apply,ab,Ne.symm ab]
    · by_cases hb : i = b
      · subst i; simp [edgeCode,vertexCode,Pi.single_apply,ab,Ne.symm ab]
      · simp [edgeCode,vertexCode,Pi.single_apply,ha,hb,Ne.symm ha,Ne.symm hb]

private def restore (v : I → ZMod 2) : Option I → ZMod 2
  | none => ∑ i, v i
  | some i => v i

private theorem restore_edge (a b : Option I) :
    restore (edgeCode a b) = Pi.single a 1 + Pi.single b 1 := by
  classical
  funext t
  cases t with
  | some i =>
    cases a <;> cases b <;> simp [restore,edgeCode,vertexCode,Pi.single_apply]
  | none =>
    cases a <;> cases b <;>
      simp [restore,edgeCode,vertexCode,Finset.sum_add_distrib,Pi.single_apply,Pi.add_apply] <;> decide

omit [DecidableEq I] in
private theorem restore_add (x y : I → ZMod 2) : restore (x+y) = restore x + restore y := by
  funext t
  cases t <;> simp [restore,Finset.sum_add_distrib]

/-- A pair of edges with disjoint endpoints cannot sum to an edge. -/
private theorem common_end {a b c d e f : Option I}
    (ab : a ≠ b) (cd : c ≠ d) (sum : edgeCode a b + edgeCode c d = edgeCode e f) :
    a = c ∨ a = d ∨ b = c ∨ b = d := by
  classical
  by_contra! sep
  obtain ⟨ac,ad,bc,bd⟩ := sep
  have full := congrArg restore sum
  rw [restore_add,restore_edge,restore_edge,restore_edge] at full
  have atEnd (x : Option I) (h : x ∈ ({a,b,c,d} : Finset _)) : x = e ∨ x = f := by
    by_contra! off
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    have coord := congrFun full x
    rcases h with h|h|h|h <;> subst x <;>
      simp_all [Pi.single_apply, eq_comm]
  have incl : ({a,b,c,d} : Finset _) ⊆ {e,f} := by intro x hx; simpa using atEnd x hx
  have bound := Finset.card_le_card incl
  have four : ({a,b,c,d} : Finset _).card = 4 := by simp [ab,ac,ad,bc,bd,cd]
  have two : ({e,f} : Finset _).card ≤ 2 := Finset.card_insert_le _ _ |>.trans (by simp)
  omega

private theorem edge_swap (a b : Option I) : edgeCode a b = edgeCode b a := add_comm _ _

private theorem wedge (a b c : Option I) : edgeCode a b + edgeCode b c = edgeCode c a := by
  funext i
  exact (by decide : ∀ x y z : ZMod 2, (x+y)+(y+z)=z+x) _ _ _

/-- Ordered edges around three distinct corners, including the auxiliary vertex. -/
def IsLabelTriangle (x y z : I → ZMod 2) : Prop :=
  ∃ a b c : Option I, a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
    x = edgeCode a b ∧ y = edgeCode b c ∧ z = edgeCode c a
/-- Three weight-one or weight-two labels satisfying the column equation
are precisely the edges of a triangle, in the given label order. -/
theorem triangle_iff_sum (x y z : I → ZMod 2)
    (low : ∀ v ∈ [x,y,z], (bitSupport v).card = 1 ∨ (bitSupport v).card = 2) :
    x + y = z ↔ IsLabelTriangle x y z := by
  classical
  constructor
  · intro eq
    obtain ⟨a,b,ab,hx⟩ := exists_edgeCode x (low x (by simp))
    obtain ⟨c,d,cd,hy⟩ := exists_edgeCode y (low y (by simp))
    obtain ⟨e,f,ef,hz⟩ := exists_edgeCode z (low z (by simp))
    have nonzero : z ≠ 0 := by
      intro zero
      have := low z (by simp)
      simp [zero,bitSupport] at this
    have finish (i j k : Option I) (ij : i ≠ j) (jk : j ≠ k)
        (one : x = edgeCode i j) (two : y = edgeCode j k) :
        ∃ a b c : Option I, a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
          x = edgeCode a b ∧ y = edgeCode b c ∧ z = edgeCode c a := by
      have three : z = edgeCode k i := eq.symm.trans (by rw [one,two,wedge])
      refine ⟨i,j,k,ij,jk,?_,one,two,three⟩
      rintro rfl
      apply nonzero
      rw [three]
      funext t
      exact (by decide : ∀ n : ZMod 2, n+n=0) _
    have joint := common_end ab cd (hx ▸ hy ▸ hz ▸ eq)
    rcases joint with h|h|h|h
    · subst c; exact finish b a d ab.symm cd (hx.trans (edge_swap ..)) hy
    · subst d; exact finish b a c ab.symm cd.symm (hx.trans (edge_swap ..)) (hy.trans (edge_swap ..))
    · subst c; exact finish a b d ab cd hx hy
    · subst d; exact finish a b c ab cd.symm hx (hy.trans (edge_swap ..))
  · rintro ⟨a,b,c,_,_,_,rfl,rfl,rfl⟩
    exact wedge a b c

open ShortCycleReductions

/-- One labeling realizes all ordinary and marked column triangles simultaneously. -/
theorem apex_schur_label_triangles [Fintype V] (G : SimpleGraph V)
    (m : IsOrderMinimalCounterexample G) (x : V)
    (cubic : ∀ v, v ≠ x → Nat.card (G.neighborSet v) = 3)
    (W U : Set V) (hW : G.IsIndepSet W) (hU : G.IsIndepSet U)
    (dis : Disjoint W U) (cover : W ∪ U = ({x} : Set V)ᶜ) :
    let T := fun u : U => G.Adj u.val x
    let S := fun w : W => G.Adj w.val x
    let adj := fun (u : U) (w : W) => G.Adj u.val w.val
    let K := boundarySchur adj T S (ordinary_adjacency_bijective G m x cubic W U hW hU dis cover)
    let N := fun w : W => Finset.univ.filter fun u : U => adj u w
    ∃ label : ↥U → {u // T u} → ZMod 2,
      (∀ w : {w // ¬ S w}, ∃ i j k, N w.val = {i,j,k} ∧
        IsLabelTriangle (label i) (label j) (label k)) ∧
      (∀ w : {w // S w}, ∃ i j, N w.val = {i,j} ∧
        IsLabelTriangle (label i) (label j) (K (Pi.single w 1))) := by
  classical
  intro T S adj K N
  obtain ⟨label,low,_,ord,marked⟩ := apex_sparse_schur_labels G m x cubic W U hW hU dis cover
  have small u : (bitSupport (label u)).card = 1 ∨ (bitSupport (label u)).card = 2 := low u
  have count (w : W) : (N w).card = if S w then 2 else 3 :=
    opposite_shore_count G x W U hW cover cubic w
  refine ⟨label,?_,?_⟩
  · intro w
    have three : (N w.val).card = 3 := by simpa [w.property] using count w.val
    obtain ⟨i,j,k,ij,ik,jk,neighbors⟩ := Finset.card_eq_three.mp three
    refine ⟨i,j,k,neighbors,(triangle_iff_sum _ _ _ ?_).mp ?_⟩
    · intro t ht
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with rfl|rfl|rfl <;> apply small
    · have total := ord w
      change ∑ u ∈ N w.val, label u = 0 at total
      rw [neighbors] at total
      simp [ij,ik,jk] at total
      funext t
      have h := congrFun total t
      exact (by decide : ∀ a b c : ZMod 2, a+(b+c)=0 → a+b=c) _ _ _ h
  · intro w
    have two : (N w.val).card = 2 := by simpa [w.property] using count w.val
    obtain ⟨i,j,ij,neighbors⟩ := Finset.card_eq_two.mp two
    refine ⟨i,j,neighbors,(triangle_iff_sum _ _ _ ?_).mp ?_⟩
    · intro t ht
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with rfl|rfl|rfl
      · exact small i
      · exact small j
      · exact apex_schur_column_weight G m x cubic W U hW hU dis cover w
    · have total := marked w
      change ∑ u ∈ N w.val, label u = K (Pi.single w 1) at total
      simpa [neighbors,ij] using total

end Erdos64.EightNeighborApex
