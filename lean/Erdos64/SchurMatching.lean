import Erdos64.SchurPreimage

namespace Erdos64.EightNeighborApex
open ShortCycleReductions
open scoped Classical
universe u
variable {R C V : Type u} [Fintype R] [Fintype C]

noncomputable def bitSupport {I : Type*} [Fintype I] (v : I → ZMod 2) : Finset I :=
  Finset.univ.filter fun i => v i ≠ 0

private theorem bit_eq {a b : ZMod 2} (h : a ≠ 0 ↔ b ≠ 0) : a = b :=
  (by decide : ∀ a b : ZMod 2, (a ≠ 0 ↔ b ≠ 0) → a = b) a b h

/-- The support of a singleton column has no incidence with another column.
If it did, their sum would be zero or the unit at the other endpoint. -/
theorem singleton_column_isolated [DecidableEq C] [DecidableEq R]
    (K : (C → ZMod 2) →ₗ[ZMod 2] (R → ZMod 2))
    (width : ∀ c, (bitSupport (K (Pi.single c 1))).card ≤ 2)
    (distance : ∀ d, d ≠ 0 → K d = 0 → 4 ≤ (bitSupport d).card)
    (units : ∀ r d, (bitSupport d).card = 2 → K d ≠ Pi.single r 1)
    (c : C) (r : R) (single : bitSupport (K (Pi.single c 1)) = {r}) :
    (Finset.univ.filter fun j : C => K (Pi.single j 1) r ≠ 0) = {c} := by
  classical
  let col (j : C) := K (Pi.single j 1)
  have char (s : R) : col c s ≠ 0 ↔ s = r := by
    have eq : s ∈ bitSupport (K (Pi.single c 1)) ↔ s = r := by rw [single,Finset.mem_singleton]
    simpa [bitSupport,col] using eq
  ext j
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
  constructor
  · intro hit
    by_contra diff
    let d : C → ZMod 2 := Pi.single c 1 + Pi.single j 1
    have pair : bitSupport d = {c,j} := by
      ext i
      by_cases h : i = c <;> by_cases e : i = j <;> simp_all [bitSupport,d,Pi.single_apply]
    have two : (bitSupport d).card = 2 := by rw [pair,Finset.card_insert_of_notMem (by simpa using Ne.symm diff)]; simp
    have ne : d ≠ 0 := by intro eq; simp [eq,bitSupport] at two
    have sum : K d = col c + col j := map_add K _ _
    have supp : bitSupport (K d) = (bitSupport (col j)).erase r := by
      ext s
      have iff := char s
      by_cases e : s = r
      · subst s
        have same := bit_eq (a := col c r) (b := col j r) (iff_of_true ((char r).2 rfl) hit)
        simp [bitSupport,sum,Pi.add_apply,same,show ∀ x : ZMod 2, x+x=0 by decide]
      · have off : col c s = 0 := by by_contra h; exact e (iff.mp h)
        simp [bitSupport,sum,Pi.add_apply,off,e]
    have mem : r ∈ bitSupport (col j) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hit⟩
    have cap : (bitSupport (K d)).card ≤ 1 := by
      rw [supp,Finset.card_erase_of_mem mem]
      have := width j
      change (bitSupport (col j)).card ≤ 2 at this
      omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp cap with empty|one
    · have zero : K d = 0 := by
        funext s
        by_contra hs
        have h : s ∈ bitSupport (K d) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩
        rw [Finset.card_eq_zero.mp empty] at h
        exact Finset.notMem_empty _ h
      have := distance d ne zero
      omega
    · obtain ⟨s,eq⟩ := Finset.card_eq_one.mp one
      apply units s d two
      funext i
      apply bit_eq
      have iff : i ∈ bitSupport (K d) ↔ i = s := by rw [eq,Finset.mem_singleton]
      simpa [bitSupport,Pi.single_apply] using iff
  · rintro rfl
    exact (char r).2 rfl

/-- Singleton columns of the actual boundary matrix are isolated matching
edges. The same theorem for reversed shores applies to singleton rows. -/
theorem apex_schur_singleton_isolated [Fintype V] (G : SimpleGraph V)
    (m : IsOrderMinimalCounterexample G) (x : V)
    (cubic : ∀ v, v ≠ x → Nat.card (G.neighborSet v) = 3)
    (W U : Set V) (hW : G.IsIndepSet W) (hU : G.IsIndepSet U)
    (dis : Disjoint W U) (cover : W ∪ U = ({x} : Set V)ᶜ) :
    let T := fun u : U => G.Adj u.val x
    let S := fun w : W => G.Adj w.val x
    let adj := fun (u : U) (w : W) => G.Adj u.val w.val
    let K := boundarySchur adj T S (ordinary_adjacency_bijective G m x cubic W U hW hU dis cover)
    ∀ (c : {w // S w}) (r : {u // T u}), bitSupport (K (Pi.single c 1)) = {r} →
      (Finset.univ.filter fun j : {w // S w} => K (Pi.single j 1) r ≠ 0) = {c} := by
  classical
  intro T S adj K
  apply singleton_column_isolated
  · intro c
    have hw := apex_schur_column_weight G m x cubic W U hW hU dis cover c
    change (bitSupport (K (Pi.single c 1))).card = 1 ∨ (bitSupport (K (Pi.single c 1))).card = 2 at hw
    omega
  · exact apex_schur_kernel_distance G m x cubic W U hW hU dis cover
  · intro r d two
    have rule := apex_schur_no_two_preimage G m x cubic W U hW hU dis cover r.val d two
    let h : ↥U → ZMod 2 := Pi.single r.val 1
    have marked : (fun t : {u // T u} => h t.val) = Pi.single r 1 := by
      funext t
      simp [h,Pi.single_apply,Subtype.ext_iff]
    have ordinary : (fun u : {u // ¬ T u} => h u.val) = 0 := by
      funext u
      have ne : u.val ≠ r.val := fun e => u.property (e ▸ r.property)
      simp [h,ne]
    dsimp only at rule
    rw [ordinary,marked,map_zero,map_zero,add_zero] at rule
    exact rule

/-- The unique entry of a singleton row also occupies a singleton column. -/
theorem apex_schur_singleton_row_isolated [Fintype V] (G : SimpleGraph V)
    (m : IsOrderMinimalCounterexample G) (x : V)
    (cubic : ∀ v, v ≠ x → Nat.card (G.neighborSet v) = 3)
    (W U : Set V) (hW : G.IsIndepSet W) (hU : G.IsIndepSet U)
    (dis : Disjoint W U) (cover : W ∪ U = ({x} : Set V)ᶜ) :
    let T := fun u : U => G.Adj u.val x
    let S := fun w : W => G.Adj w.val x
    let adj := fun (u : U) (w : W) => G.Adj u.val w.val
    let K := boundarySchur adj T S (ordinary_adjacency_bijective G m x cubic W U hW hU dis cover)
    ∀ (r : {u // T u}) (c : {w // S w}),
      (Finset.univ.filter fun j : {w // S w} => K (Pi.single j 1) r ≠ 0) = {c} →
      bitSupport (K (Pi.single c 1)) = {r} := by
  classical
  intro T S adj K r c row
  have cov : U ∪ W = ({x} : Set V)ᶜ := by rwa [Set.union_comm]
  have flip := apex_schur_transpose G m x cubic W U hW hU dis cover
  have iso := apex_schur_singleton_isolated G m x cubic U W hU hW dis.symm cov r c
  dsimp only at flip iso
  change (Finset.univ.filter fun j : {w // S w} => K (Pi.single j 1) r ≠ 0) = {c} at row
  dsimp only [K,adj,T,S] at row ⊢
  simpa only [bitSupport, ← flip] using
    (iso (by simpa only [bitSupport, ← flip] using row))

omit [Fintype R] in
/-- In particular the column set of a closed alternating component, whose
columns sum to zero, has at least four elements. -/
theorem four_le_zero_sum_columns [DecidableEq C]
    (K : (C → ZMod 2) →ₗ[ZMod 2] (R → ZMod 2))
    (distance : ∀ d, d ≠ 0 → K d = 0 → 4 ≤ (bitSupport d).card)
    (s : Finset C) (used : s.Nonempty)
    (cancel : ∑ c ∈ s, K (Pi.single c 1) = 0) : 4 ≤ s.card := by
  classical
  let d : C → ZMod 2 := ∑ c ∈ s, Pi.single c 1
  have value (i : C) : d i = if i ∈ s then 1 else 0 := by
    simp [d, Finset.sum_apply, Pi.single_apply]
  have supp : bitSupport d = s := by ext i; simp [bitSupport, value]
  have ne : d ≠ 0 := by
    obtain ⟨i, hi⟩ := used
    intro zero
    have := value i
    simp [zero, hi] at this
  simpa only [supp] using distance d ne (by simpa [d] using cancel)

/-- Any nonempty collection of boundary columns meeting each row evenly contains at least four columns. -/
theorem apex_schur_four_columns [Fintype V] (G : SimpleGraph V)
    (m : IsOrderMinimalCounterexample G) (x : V)
    (cubic : ∀ v, v ≠ x → Nat.card (G.neighborSet v) = 3)
    (W U : Set V) (hW : G.IsIndepSet W) (hU : G.IsIndepSet U)
    (dis : Disjoint W U) (cover : W ∪ U = ({x} : Set V)ᶜ) :
    let T := fun u : U => G.Adj u.val x
    let S := fun w : W => G.Adj w.val x
    let adj := fun (u : U) (w : W) => G.Adj u.val w.val
    let K := boundarySchur adj T S (ordinary_adjacency_bijective G m x cubic W U hW hU dis cover)
    ∀ (s : Finset {w // S w}), s.Nonempty →
      (∀ r : {u // T u}, Even (s.filter fun c => K (Pi.single c 1) r ≠ 0).card) →
      4 ≤ s.card := by
  classical
  intro T S adj K s used parity
  apply four_le_zero_sum_columns K (apex_schur_kernel_distance G m x cubic W U hW hU dis cover) s used
  funext r
  have bit : ∀ b : ZMod 2, b = if b ≠ 0 then 1 else 0 := by decide
  simp only [Finset.sum_apply, Pi.zero_apply]
  calc
    _ = ∑ c ∈ s, (if K (Pi.single c 1) r ≠ 0 then (1 : ZMod 2) else 0) :=
      Finset.sum_congr rfl fun c _ => bit _
    _ = _ := Finset.sum_boole _ _
    _ = 0 := by
      obtain ⟨k, hk⟩ := parity r
      rw [hk, Nat.cast_add]
      exact (by decide : ∀ z : ZMod 2, z + z = 0) _

end Erdos64.EightNeighborApex
