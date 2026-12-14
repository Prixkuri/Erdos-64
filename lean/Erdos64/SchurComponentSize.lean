import Erdos64.SchurComponents

namespace Erdos64.EightNeighborApex
open SimpleGraph
open scoped Classical

variable {R C : Type*} [Fintype R] [Fintype C]

/-- The columns of positive residual degree in one component form an even
incidence set in the original matrix, including at deleted matching rows. -/
theorem component_even_columns (E : R → C → Prop)
    (agree : WeightAgreement E)
    (D : (incidenceGraph (cycleIncidence E)).ConnectedComponent)
    (v) (hv : v ∈ D.supp) (hn : ((incidenceGraph (cycleIncidence E)).neighborSet v).Nonempty) :
    ∃ s : Finset C, s.Nonempty ∧ (∀ c ∈ s, Sum.inr c ∈ D.supp) ∧
      ∀ r, Even (s.filter (E r)).card := by
  classical
  let H := incidenceGraph (cycleIncidence E)
  let s := Finset.univ.filter fun c => Sum.inr c ∈ D.supp ∧
    (Finset.univ.filter fun r => E r c).card = 2
  have member (c : C) : c ∈ s ↔ Sum.inr c ∈ D.supp ∧
      (Finset.univ.filter fun r => E r c).card = 2 := by simp [s]
  refine ⟨s, ?_, fun c h => ((member c).mp h).1, ?_⟩
  · obtain ⟨w, hw⟩ := hn

    have ww := D.mem_supp_of_adj_mem_supp hv hw
    cases v with
    | inl r =>
      cases w with
      | inl t => exact False.elim hw
      | inr c =>
        change cycleIncidence E r c at hw
        exact ⟨c,(member c).mpr ⟨ww,(agree r c hw.1).mp hw.2⟩⟩
    | inr c =>
      cases w with
      | inr d => exact False.elim hw
      | inl r =>
        change cycleIncidence E r c at hw
        exact ⟨c,(member c).mpr ⟨hv,(agree r c hw.1).mp hw.2⟩⟩
  · intro r
    by_cases hits : (s.filter (E r)).Nonempty
    · obtain ⟨c,hc⟩ := hits
      obtain ⟨sc,rc⟩ := Finset.mem_filter.mp hc
      obtain ⟨dc,cc⟩ := (member c).mp sc
      have rr := (agree r c rc).mpr cc
      have dr := D.mem_supp_of_adj_mem_supp dc
        (show H.Adj (.inr c) (.inl r) from ⟨rc,rr⟩)
      have allCols : s.filter (E r) = Finset.univ.filter (E r) := by
        ext j
        simp only [Finset.mem_filter,Finset.mem_univ,true_and]
        refine ⟨And.right,fun h => ⟨(member j).mpr ⟨?_,(agree r j h).mp rr⟩,h⟩⟩
        exact D.mem_supp_of_adj_mem_supp dr (show H.Adj (.inl r) (.inr j) from ⟨h,rr⟩)
      rw [allCols,rr]
      decide
    · simp [Finset.not_nonempty_iff_eq_empty.mp hits]

private def readColumn : R ⊕ C → Option C := Sum.elim (fun _ => none) some

private def side : R ⊕ C → Nat := Sum.elim (fun _ => 0) (fun _ => 1)

private theorem alternating_length (E : R → C → Prop) {v w}
    (p : (incidenceGraph E).Walk v w) :
    2 * (p.support.tail.filterMap readColumn).length + side v = p.length + side w := by
  induction p with
  | nil => simp
  | @cons u v w h p ih =>
    rw [Walk.support_cons, List.tail_cons, p.support_eq_cons, Walk.length_cons]
    cases u <;> cases v <;> try exact False.elim h
    all_goals simp [readColumn,side] at ih ⊢ <;> omega

/-- In a closed alternating walk, the distinct columns it visits occupy at
most half its steps. Repeated visits are permitted. -/
theorem twice_columns_le_length (E : R → C → Prop) {v}
    (p : (incidenceGraph E).Walk v v) (hn : ¬p.Nil)
    (s : Finset C) (mem : ∀ c ∈ s, Sum.inr c ∈ p.toSubgraph.verts) :
    2*s.card ≤ p.length := by
  classical
  let visits := p.support.tail.filterMap readColumn
  have subset : s ⊆ visits.toFinset := by
    intro c hc
    have seen := p.mem_verts_toSubgraph.mp (mem c hc)
    rw [p.support_eq_cons, List.mem_cons] at seen
    have tail : Sum.inr c ∈ p.support.tail := seen.elim
      (fun h => h ▸ p.end_mem_tail_support hn) id
    exact List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨Sum.inr c,tail,rfl⟩)
  have cap := (Finset.card_le_card subset).trans visits.toFinset_card_le
  have steps := alternating_length E p
  change 2*visits.length + side v = p.length + side v at steps
  omega

/-- A residual alternating cycle gives consecutive row and column coordinates.
The two displayed entries are the entire support of each cycle column. -/
theorem alternating_cycle_coordinates (E : R → C → Prop) (agree : WeightAgreement E)
    {r : R} {n : ℕ} [NeZero n] (large : 2 ≤ n)
    (p : (incidenceGraph (cycleIncidence E)).Walk (.inl r) (.inl r))
    (simple : p.IsCycle) (len : p.length = 2*n) :
    ∃ (row : Fin n ↪ R) (col : Fin n ↪ C),
      (∀ i a, E a (col i) ↔ a = row i ∨ a = row (i+1)) ∧
      (∀ r', Sum.inl r' ∈ p.toSubgraph.verts ↔ ∃ i, row i = r') ∧
      (∀ c', Sum.inr c' ∈ p.toSubgraph.verts ↔ ∃ i, col i = c') := by
  classical
  have parity (k : ℕ) (hk : k ≤ p.length) : side (p.getVert k) = k % 2 := by
    induction k with
    | zero => simp [side]
    | succ k ih =>
      have edge := p.adj_getVert_succ (by omega : k < p.length)
      have prev := ih (by omega)
      rcases h₁ : p.getVert k with a|b <;>
        rcases h₂ : p.getVert (k+1) with c|d <;> rw [h₁,h₂] at edge
      · exact False.elim edge
      · rw [h₁] at prev
        simp only [side,Sum.elim_inl,Sum.elim_inr] at prev ⊢
        omega
      · rw [h₁] at prev
        simp only [side,Sum.elim_inl,Sum.elim_inr] at prev ⊢
        omega
      · exact False.elim edge
  have rowVert (i : Fin n) : ∃ a, p.getVert (2*i.val) = Sum.inl a := by
    have h := parity (2*i.val) (by have := i.isLt; omega)
    rcases eq : p.getVert (2*i.val) with a|b
    · exact ⟨a,rfl⟩
    · simp [eq,side] at h
  have colVert (i : Fin n) : ∃ b, p.getVert (2*i.val+1) = Sum.inr b := by
    have h := parity (2*i.val+1) (by have := i.isLt; omega)
    rcases eq : p.getVert (2*i.val+1) with a|b
    · simp [eq,side] at h
    · exact ⟨b,rfl⟩
  choose row hr using rowVert
  choose col hc using colVert
  have rowInj : Function.Injective row := by
    intro i j eq
    have same := simple.getVert_injOn' (show 2*i.val ≤ p.length-1 from by have := i.isLt; omega)
      (show 2*j.val ≤ p.length-1 from by have := j.isLt; omega)
      ((hr i).trans (eq ▸ (hr j).symm))
    exact Fin.ext (by omega)
  have colInj : Function.Injective col := by
    intro i j eq
    have same := simple.getVert_injOn' (show 2*i.val+1 ≤ p.length-1 from by have := i.isLt; omega)
      (show 2*j.val+1 ≤ p.length-1 from by have := j.isLt; omega)
      ((hc i).trans (eq ▸ (hc j).symm))
    exact Fin.ext (by omega)
  refine ⟨⟨row,rowInj⟩,⟨col,colInj⟩,?_,?_,?_⟩
  · intro i a
    have h₀ := p.adj_getVert_succ (by have := i.isLt; omega : 2*i.val < p.length)
    rw [hr i,hc i] at h₀
    change cycleIncidence E (row i) (col i) at h₀
    have next : p.getVert (2*i.val+1+1) = Sum.inl (row (i+1)) := by
      by_cases h : i.val+1 < n
      · convert hr (i+1) using 2
        rw [Fin.val_add_one_of_lt' h]
        omega
      · have endIndex : 2*i.val+1+1 = p.length := by have := i.isLt; omega
        have wrap : i + 1 = 0 := by
          have last : i.val+1 = n := by have := i.isLt; omega
          apply Fin.ext
          simp [Fin.val_add, Fin.coe_ofNat_eq_mod, Nat.add_mod_mod, last]
        rw [endIndex,p.getVert_length,wrap,← hr 0]
        simp
    have h₁ := p.adj_getVert_succ (by have := i.isLt; omega : 2*i.val+1 < p.length)
    rw [hc i,next] at h₁
    change cycleIncidence E (row (i+1)) (col i) at h₁
    have distinct : row i ≠ row (i+1) := by
      intro eq
      have zero : (0 : Fin n) = 1 := by
        have h := congrArg (fun j : Fin n => j-i) (rowInj eq)
        simpa using h
      have h := congrArg Fin.val zero
      simp [Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt (show 1 < n by omega)] at h
    have size := (agree (row i) (col i) h₀.1).mp h₀.2
    have support : (Finset.univ.filter fun a => E a (col i)) = {row i,row (i+1)} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro a ha
        simp only [Finset.mem_insert,Finset.mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h₀.1⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h₁.1⟩
      · simp [size,distinct]
    change E a (col i) ↔ a = row i ∨ a = row (i+1)
    simpa using Finset.ext_iff.mp support a
  · intro a
    constructor
    · intro h
      obtain ⟨k,hk,cap⟩ := Walk.mem_support_iff_exists_getVert.mp (p.mem_verts_toSubgraph.mp h)
      by_cases last : k = p.length
      · subst k
        have first : p.getVert (2 * (0 : Fin n).val) = p.getVert p.length := by simp
        exact ⟨0,Sum.inl.inj ((hr 0).symm.trans (first.trans hk))⟩
      · have even := parity k cap
        rw [hk] at even
        change 0 = k % 2 at even
        let i : Fin n := ⟨k/2,by omega⟩
        have eq : 2*i.val = k := by dsimp [i]; omega
        exact ⟨i,Sum.inl.inj ((hr i).symm.trans (eq ▸ hk))⟩
    · rintro ⟨i,rfl⟩
      exact p.mem_verts_toSubgraph.mpr ((hr i) ▸ p.getVert_mem_support (2*i.val))
  · intro b
    constructor
    · intro h
      obtain ⟨k,hk,cap⟩ := Walk.mem_support_iff_exists_getVert.mp (p.mem_verts_toSubgraph.mp h)
      have odd := parity k cap
      rw [hk] at odd
      change 1 = k % 2 at odd
      let i : Fin n := ⟨k/2,by omega⟩
      have eq : 2*i.val+1 = k := by dsimp [i]; omega
      exact ⟨i,Sum.inr.inj ((hc i).symm.trans (eq ▸ hk))⟩
    · rintro ⟨i,rfl⟩
      exact p.mem_verts_toSubgraph.mpr ((hc i) ▸ p.getVert_mem_support (2*i.val+1))

open ShortCycleReductions

set_option maxHeartbeats 1200000 in
/-- Every nontrivial residual boundary component is spanned by a cycle of length at least eight. -/
theorem apex_schur_long_cycle_components [Fintype V] (G : SimpleGraph V)
    (m : IsOrderMinimalCounterexample G) (x : V)
    (cubic : ∀ v, v ≠ x → Nat.card (G.neighborSet v) = 3)
    (W U : Set V) (hW : G.IsIndepSet W) (hU : G.IsIndepSet U)
    (dis : Disjoint W U) (cover : W ∪ U = ({x} : Set V)ᶜ) :
    let T := fun u : U => G.Adj u.val x
    let S := fun w : W => G.Adj w.val x
    let adj := fun (u : U) (w : W) => G.Adj u.val w.val
    let K := boundarySchur adj T S (ordinary_adjacency_bijective G m x cubic W U hW hU dis cover)
    let E := fun (r : {u // T u}) (c : {w // S w}) => K (Pi.single c 1) r ≠ 0
    let H := incidenceGraph (cycleIncidence E)
    ∀ (D : H.ConnectedComponent) (v), v ∈ D.supp → (H.neighborSet v).Nonempty →
      ∃ p : H.Walk v v, p.IsCycle ∧ p.toSubgraph.verts = D.supp ∧ 8 ≤ p.length := by
  classical
  intro T S adj K E H D v hv hn
  obtain ⟨p,hp,verts⟩ := apex_schur_cycle_components G m x cubic W U hW hU dis cover D v hv hn
  obtain ⟨s,used,inside,parity⟩ := component_even_columns E
    (apex_schur_weight_agreement G m x cubic W U hW hU dis cover) D v hv hn
  have four := apex_schur_four_columns G m x cubic W U hW hU dis cover s used
  have cap := twice_columns_le_length (cycleIncidence E) p hp.not_nil s
    (fun c hc => verts.symm ▸ inside c hc)
  have bound : 4 ≤ s.card := four (by
    intro r
    let b := @Finset.filter _ (E r) (fun j => Classical.propDecidable (E r j)) s
    apply (show ∀ a : Finset {w // S w}, a = b → Even a.card from fun _ eq => eq ▸ parity r)
    ext j
    simp only [b, Finset.mem_filter]
    rfl)
  exact ⟨p,hp,verts,by omega⟩

/-- A boundary with at most seven columns has room for at most one cyclic
component. Outside its coordinates, all columns are singleton columns. -/
theorem small_boundary_cycle_coordinates (E : R → C → Prop) (agree : WeightAgreement E)
    (width : ∀ c, (Finset.univ.filter fun r => E r c).card = 1 ∨
      (Finset.univ.filter fun r => E r c).card = 2)
    (few : Fintype.card C ≤ 7)
    (long : ∀ (D : (incidenceGraph (cycleIncidence E)).ConnectedComponent) v,
      v ∈ D.supp → ((incidenceGraph (cycleIncidence E)).neighborSet v).Nonempty →
      ∃ p : (incidenceGraph (cycleIncidence E)).Walk v v,
        p.IsCycle ∧ p.toSubgraph.verts = D.supp ∧ 8 ≤ p.length)
    (c : C) (two : (Finset.univ.filter fun r => E r c).card = 2) :
    ∃ (n : ℕ) (_ : NeZero n) (row : Fin n ↪ R) (col : Fin n ↪ C),
      4 ≤ n ∧
      (∀ i a, E a (col i) ↔ a = row i ∨ a = row (i+1)) ∧
      (∀ d, d ∉ Set.range col → (Finset.univ.filter fun a => E a d).card = 1) := by
  classical
  let H := incidenceGraph (cycleIncidence E)
  have coords (d : C) (hd : (Finset.univ.filter fun r => E r d).card = 2) :
      ∃ (n : ℕ) (_ : NeZero n) (row : Fin n ↪ R) (col : Fin n ↪ C),
        4 ≤ n ∧
        (∀ i a, E a (col i) ↔ a = row i ∨ a = row (i+1)) ∧
        (∀ j, j ∈ Set.range col ↔ Sum.inr j ∈ (H.connectedComponentMk (Sum.inr d)).supp) := by
    obtain ⟨r,hr⟩ := Finset.card_pos.mp (show 0 < (Finset.univ.filter fun r => E r d).card by omega)
    have rd := (Finset.mem_filter.mp hr).2
    have edge : H.Adj (.inl r) (.inr d) := ⟨rd,(agree r d rd).mpr hd⟩
    let D := H.connectedComponentMk (.inr d)
    have mem : Sum.inl r ∈ D.supp := D.mem_supp_of_adj_mem_supp rfl edge.symm
    obtain ⟨p,hp,cover,length⟩ := long D (.inl r) mem ⟨.inr d,edge⟩
    let n := (p.support.tail.filterMap readColumn).length
    have len : p.length = 2*n := by simpa only [side,Sum.elim_inl,Nat.add_zero,n] using
      (alternating_length (cycleIncidence E) p).symm
    have hn : 4 ≤ n := by omega
    letI : NeZero n := ⟨by omega⟩
    obtain ⟨row,col,entries,_,columns⟩ :=
      alternating_cycle_coordinates E agree (show 2 ≤ n by omega) p hp len
    exact ⟨n,inferInstance,row,col,hn,entries,fun j => (columns j).symm.trans (by rw [cover])⟩
  obtain ⟨n,hn,row,col,large,entries,inside⟩ := coords c two
  letI : NeZero n := hn
  refine ⟨n,hn,row,col,large,entries,fun d outside => ?_⟩
  rcases width d with one|two
  · exact one
  · obtain ⟨k,hk,row',col',large',_,inside'⟩ := coords d two
    let P := Finset.univ.map col
    let Q := Finset.univ.map col'
    have disjoint : Disjoint P Q := by
      refine Finset.disjoint_left.mpr fun j hj hj' => outside ((inside d).mpr ?_)
      have mem := (inside j).mp (by simpa [P] using hj)
      have mem' := (inside' j).mp (by simpa [Q] using hj')
      have same : H.connectedComponentMk (Sum.inr c) = H.connectedComponentMk (Sum.inr d) :=
        mem.symm.trans mem'
      rw [same]
      rfl
    have cap := Finset.card_le_univ (P ∪ Q)
    rw [Finset.card_union_of_disjoint disjoint] at cap
    have cardP : P.card = n := by simp [P]
    have cardQ : Q.card = k := by simp [Q]
    omega

end Erdos64.EightNeighborApex
