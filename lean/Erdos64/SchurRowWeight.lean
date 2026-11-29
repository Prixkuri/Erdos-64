import Erdos64.SchurRowLabels

namespace Erdos64.EightNeighborApex
open ShortCycleReductions
open scoped Classical
universe u
variable {U W V : Type u} [Fintype U] [Fintype W]

/-- Erase one selected incidence at the unique odd ordinary row.
The only possible low carriers are the apex and the erased column.
Consequently the number of marked rows requiring a spoke is one or two. -/
theorem schur_unit_weight (adj : U → W → Prop) (mark : U → Prop)
    (G : SimpleGraph V) (m : IsOrderMinimalCounterexample G)
    (f : Option W ⊕ U → V) (inj : Function.Injective f)
    (edge : ∀ u w, adj u w → G.Adj (f (.inl (some w))) (f (.inr u)))
    (spoke : ∀ u, mark u → G.Adj (f (.inl none)) (f (.inr u)))
    (row : ∀ u, (Finset.univ.filter (adj u)).card ≤ if mark u then 2 else 3)
    (col : ∀ w, (Finset.univ.filter fun u => adj u w).card = 3)
    (small : 2 * Nat.card (Option W) - 1 < Nat.card V)
    (b : W → ZMod 2) (r : {u // ¬ mark u})
    (unit : adjacencyMap (fun (u : {u // ¬ mark u}) w => adj u.val w) b = Pi.single r 1) :
    let g := adjacencyMap (fun (u : {u // mark u}) w => adj u.val w) b
    let k := (Finset.univ.filter fun t => g t ≠ 0).card
    k = 1 ∨ k = 2 := by
  classical
  intro g k
  let F (u : U) := (Finset.univ.filter (adj u)).filter fun w => b w ≠ 0
  have parity (u : U) : (∑ w ∈ Finset.univ.filter (adj u), b w) = ((F u).card : ZMod 2) := binary_sum _ _
  have rows (u : {u // ¬ mark u}) : ((F u.val).card : ZMod 2) = if u = r then 1 else 0 := by
    rw [← parity]
    have h := congrFun unit u
    change (adjacencyMap _ b) u = _ at h
    simpa [adjacencyMap,LinearMap.sum_apply,Pi.single_apply,eq_comm] using h
  have odd : Odd (F r.val).card := by
    apply Nat.not_even_iff_odd.mp
    intro ev
    have h := rows r
    rw [ZMod.natCast_eq_zero_iff_even.mpr ev,if_pos rfl] at h
    exact zero_ne_one h
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < (F r.val).card by obtain ⟨n,hn⟩ := odd; omega)
  let H (u : U) := if u = r.val then (F u).erase z else F u
  let ends (u : U) := if Odd (H u).card then insert none ((H u).image some) else (H u).image some
  have sub (u : U) : H u ⊆ F u := by
    unfold H
    split
    · exact Finset.erase_subset _ _
    · exact fun _ h => h
  have endsSome (u : U) (w : W) : some w ∈ ends u ↔ w ∈ H u := by unfold ends; split <;> simp
  have endsNone (u : U) : none ∈ ends u ↔ Odd (H u).card := by unfold ends; split <;> simp_all
  have ev (u : U) (hu : ¬ mark u) : Even (H u).card := by
    by_cases h : u = r.val
    · subst u
      simp only [H,if_pos rfl,Finset.card_erase_of_mem hz]
      obtain ⟨n,hn⟩ := odd
      exact ⟨n,by omega⟩
    · have d : (⟨u,hu⟩ : {u // ¬ mark u}) ≠ r := fun e => h (congrArg Subtype.val e)
      simpa [H,h] using ZMod.natCast_eq_zero_iff_even.mp ((rows ⟨u,hu⟩).trans (if_neg d))
  have two (u : U) : (ends u).card = 0 ∨ (ends u).card = 2 := by
    have cap := (Finset.card_le_card (sub u)).trans ((Finset.card_filter_le _ (fun w => b w ≠ 0)).trans (row u))
    have sz := Finset.card_image_of_injective (H u) (Option.some_injective W)
    unfold ends
    split_ifs with o
    · have mu : mark u := by by_contra h; exact (Nat.not_even_iff_odd.mpr o) (ev u h)
      rw [if_pos mu] at cap
      rw [Finset.card_insert_of_notMem (by simp),sz]
      obtain ⟨n,hn⟩ := o
      omega
    · rw [sz]
      obtain ⟨n,hn⟩ := Nat.not_odd_iff_even.mp o
      split_ifs at cap <;> omega
  have active : ∃ u, (ends u).Nonempty := by
    let N := Finset.univ.filter fun u => adj u z
    have mem : r.val ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2⟩
    have count : (N.erase r.val).card = 2 := by rw [Finset.card_erase_of_mem mem,col z]
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < (N.erase r.val).card by omega)
    have h := Finset.mem_erase.mp hv
    refine ⟨v,some z,(endsSome _ _).2 ?_⟩
    simpa [H,h.1,F] using And.intro (Finset.mem_filter.mp h.2).2 (Finset.mem_filter.mp hz).2
  obtain ⟨a,d,pos,low⟩ := exists_low_with_unused m f inj ends (by
    rintro u (_|w) h
    · apply spoke; by_contra hu
      exact (Nat.not_even_iff_odd.mpr ((endsNone u).1 h)) (ev u hu)
    · exact edge u w (Finset.mem_filter.mp (Finset.mem_filter.mp (sub u ((endsSome u w).1 h))).1).2)
    two active (some z) small
  cases a with
  | some w =>
    have diff : w ≠ z := fun h => d (congrArg some h)
    have member (u : U) : some w ∈ ends u ↔ adj u w ∧ b w ≠ 0 := by
      rw [endsSome]
      by_cases e : u = r.val <;> simp [H,e,F,diff]
    have count : uses ends (some w) = if b w ≠ 0 then 3 else 0 := by
      by_cases h : b w = 0
      · simp [uses,member,h]
      · rw [if_pos h,← col w,Finset.card_filter]
        unfold uses
        apply Finset.sum_congr rfl
        intro u _
        by_cases e : adj u w <;> simp [member,e,h]
    split_ifs at count <;> omega
  | none =>
    let D := Finset.univ.filter fun u => Odd (H u).card
    have count : uses ends none = D.card := by simp only [uses,endsNone,D,Finset.card_filter]
    have card : k = D.card := by
      apply Finset.card_bij (fun t _ => t.val)
      · intro t ht
        have val : g t = ((F t.val).card : ZMod 2) := by simpa [g,adjacencyMap,LinearMap.sum_apply] using parity t.val
        have diff : t.val ≠ r.val := fun e => r.property (e ▸ t.property)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
          simpa [H,diff,← Nat.not_even_iff_odd,← ZMod.natCast_eq_zero_iff_even,← val] using (Finset.mem_filter.mp ht).2⟩
      · exact fun _ _ _ _ h => Subtype.ext h
      · intro u hu
        have o := (Finset.mem_filter.mp hu).2
        have mu : mark u := by by_contra h; exact (Nat.not_even_iff_odd.mpr o) (ev u h)
        have diff : u ≠ r.val := fun eq => r.property (eq ▸ mu)
        refine ⟨⟨u,mu⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩
        change (adjacencyMap _ b) _ ≠ 0
        simp only [adjacencyMap,LinearMap.pi_apply,LinearMap.sum_apply,LinearMap.proj_apply]
        rw [parity]
        intro eq
        exact (Nat.not_even_iff_odd.mpr (by simpa [H,diff] using o)) (ZMod.natCast_eq_zero_iff_even.mp eq)
    omega

/-- Every ordinary row label BF⁻¹eᵣ of the actual deletion has one or
two nonzero boundary coordinates. -/
theorem apex_ordinary_label_weight [Fintype V] (G : SimpleGraph V)
    (m : IsOrderMinimalCounterexample G) (x : V)
    (cubic : ∀ v, v ≠ x → Nat.card (G.neighborSet v) = 3)
    (W U : Set V) (hW : G.IsIndepSet W) (hU : G.IsIndepSet U)
    (dis : Disjoint W U) (cover : W ∪ U = ({x} : Set V)ᶜ) :
    let I := {w : W // ¬ G.Adj w.val x}
    let T := fun u : U => G.Adj u.val x
    let adj := fun (u : U) (w : I) => G.Adj u.val w.val.val
    let F := LinearEquiv.ofBijective _ (ordinary_adjacency_bijective G m x cubic W U hW hU dis cover)
    ∀ r : {u // ¬ T u}, let b := F.symm (Pi.single r 1)
      let g := adjacencyMap (fun (t : {u // T u}) w => adj t.val w) b
      let k := (Finset.univ.filter fun t => g t ≠ 0).card
      k = 1 ∨ k = 2 := by
  classical
  intro I T adj F r b
  obtain ⟨f,inj,edge,spoke,row,col,small⟩ := ordinary_column_routes G m x cubic W U hW hU dis cover
  have unit : adjacencyMap (fun (u : {u // ¬ T u}) w => adj u.val w) b = Pi.single r 1 :=
    F.apply_symm_apply _
  apply schur_unit_weight adj T G m f inj edge spoke row col small b r
  rw [unit]
  funext t
  by_cases eq : t = r <;> simp [Pi.single_apply,eq]

/-- Simultaneous low-weight labels and column-sum identities for the graph.
The same labeling is used at every incidence. -/
theorem apex_sparse_schur_labels [Fintype V] (G : SimpleGraph V)
    (m : IsOrderMinimalCounterexample G) (x : V)
    (cubic : ∀ v, v ≠ x → Nat.card (G.neighborSet v) = 3)
    (W U : Set V) (hW : G.IsIndepSet W) (hU : G.IsIndepSet U)
    (dis : Disjoint W U) (cover : W ∪ U = ({x} : Set V)ᶜ) :
    let T := fun u : U => G.Adj u.val x
    let S := fun w : W => G.Adj w.val x
    let adj := fun (u : U) (w : W) => G.Adj u.val w.val
    let F := LinearEquiv.ofBijective _ (ordinary_adjacency_bijective G m x cubic W U hW hU dis cover)
    let B := adjacencyMap fun (u : {u // T u}) (w : {w // ¬ S w}) => adj u.val w.val
    let C := adjacencyMap fun (u : {u // T u}) (w : {w // S w}) => adj u.val w.val
    let D := adjacencyMap fun (u : {u // ¬ T u}) (w : {w // S w}) => adj u.val w.val
    let K := C + B.comp (F.symm.toLinearMap.comp D)
    ∃ label : ↥U → {u // T u} → ZMod 2,
      (∀ u, let k := (Finset.univ.filter fun t => label u t ≠ 0).card
            k = 1 ∨ k = 2) ∧
      (∀ t : {u // T u}, label t.val = Pi.single t 1) ∧
      (∀ w : {w // ¬ S w}, ∑ u ∈ Finset.univ.filter (fun u => adj u w.val), label u = 0) ∧
      (∀ w : {w // S w}, ∑ u ∈ Finset.univ.filter (fun u => adj u w.val), label u = K (Pi.single w 1)) := by
  classical
  intro T S adj F B C D K
  obtain ⟨label,marked,ordinary,zero,boundary⟩ := apex_schur_row_labels G m x cubic W U hW hU dis cover
  refine ⟨label,?_,?_,zero,?_⟩
  · intro u
    by_cases h : T u
    · let t : {u // T u} := ⟨u,h⟩
      have eq := marked t
      change label u = _ at eq
      dsimp only
      rw [eq]
      left
      convert Finset.card_singleton t using 1
      congr 1
      ext j
      by_cases h : t = j <;> simp [Pi.single_apply,h,eq_comm]
    · let r : {u // ¬ T u} := ⟨u,h⟩
      have eq := ordinary r
      have form : label u = B (F.symm (Pi.single r 1)) := by
        rw [eq]
        apply congrArg B
        apply congrArg F.symm
        funext j
        by_cases h : r = j <;> simp [Pi.single_apply,h]
      dsimp only
      rw [form]
      exact apex_ordinary_label_weight G m x cubic W U hW hU dis cover r
  · intro t
    rw [marked]
    funext j
    by_cases eq : t = j <;> simp [Pi.single_apply,eq]
  · intro w
    rw [boundary]
    congr 1
    funext j
    by_cases eq : w = j <;> simp [Pi.single_apply,eq]

end Erdos64.EightNeighborApex
