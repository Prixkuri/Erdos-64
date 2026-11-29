import Erdos64.ApexBlockReduction

namespace Erdos64.EightNeighborApex
open ShortCycleReductions
open scoped Classical
universe u
variable {U W V : Type u} [Fintype U] [Fintype W]

/-- A kernel vector selects ordinary columns in full. At marked rows
with an odd selection add the spoke to the apex. This makes every
active row a two-step route, while every active ordinary column still
has degree three. The only possible low carrier is the apex. -/
theorem ordinary_block_injective_of_routes (adj : U → W → Prop) (mark : U → Prop)
    (G : SimpleGraph V) (m : IsOrderMinimalCounterexample G)
    (f : Option W ⊕ U → V) (inj : Function.Injective f)
    (edge : ∀ u w, adj u w → G.Adj (f (.inl (some w))) (f (.inr u)))
    (spoke : ∀ u, mark u → G.Adj (f (.inl none)) (f (.inr u)))
    (row : ∀ u, (Finset.univ.filter (adj u)).card ≤ if mark u then 2 else 3)
    (col : ∀ w, (Finset.univ.filter fun u => adj u w).card = 3)
    (small : 2 * Nat.card (Option W) - 1 < Nat.card V) :
    Function.Injective (adjacencyMap fun (u : {u // ¬ mark u}) w => adj u.val w) := by
  classical
  apply (injective_iff_map_eq_zero _).2
  intro b zero
  by_contra ne
  let F (u : U) := (Finset.univ.filter (adj u)).filter fun w => b w ≠ 0
  let ends (u : U) := if Odd (F u).card then insert none ((F u).image some) else (F u).image some
  have selected (u : U) (w : W) : some w ∈ ends u ↔ adj u w ∧ b w ≠ 0 := by
    unfold ends
    split <;> simp [F]
  have evenRow (u : U) (hu : ¬ mark u) : Even (F u).card := by
    have h := congrFun zero (⟨u,hu⟩ : {u // ¬ mark u})
    change (adjacencyMap _ b) _ = 0 at h
    have eq : ∑ w ∈ Finset.univ.filter (adj u), b w = 0 := by
      simpa [adjacencyMap,LinearMap.sum_apply] using h
    rw [binary_sum] at eq
    exact ZMod.natCast_eq_zero_iff_even.mp eq
  have two (u : U) : (ends u).card = 0 ∨ (ends u).card = 2 := by
    have bound := (Finset.card_filter_le (Finset.univ.filter (adj u)) (fun w => b w ≠ 0)).trans (row u)
    change (F u).card ≤ _ at bound
    have sz : ((F u).image some).card = (F u).card :=
      Finset.card_image_of_injective _ (Option.some_injective W)
    unfold ends
    split_ifs with odd
    · have marked : mark u := by by_contra h; exact (Nat.not_even_iff_odd.mpr odd) (evenRow u h)
      rw [if_pos marked] at bound
      rw [Finset.card_insert_of_notMem (by simp),sz]
      obtain ⟨k,hk⟩ := odd
      omega
    · rw [sz]
      have ev := Nat.not_odd_iff_even.mp odd
      obtain ⟨k,hk⟩ := ev
      split_ifs at bound <;> omega
  have active : ∃ u, (ends u).Nonempty := by
    obtain ⟨w,hw⟩ : ∃ w, b w ≠ 0 := by
      by_contra! all
      exact ne (funext all)
    obtain ⟨u,hu⟩ := Finset.card_pos.mp (show 0 < (Finset.univ.filter fun u => adj u w).card by rw [col]; decide)
    exact ⟨u,some w,(selected u w).2 ⟨(Finset.mem_filter.mp hu).2,hw⟩⟩
  obtain ⟨a,an,pos,low⟩ := exists_low_with_unused m f inj ends (by
    rintro u (_|w) h
    · apply spoke
      by_contra hm
      have ev := evenRow u hm
      simp [ends,Nat.not_odd_iff_even.mpr ev] at h
    · exact edge _ _ ((selected u w).1 h).1) two active none small
  cases a with
  | none => exact an rfl
  | some w =>
    have count : uses ends (some w) = if b w ≠ 0 then 3 else 0 := by
      by_cases h : b w = 0
      · simp [uses,selected,h]
      · rw [if_pos h,← col w,Finset.card_filter]
        unfold uses
        apply Finset.sum_congr rfl
        intro u _
        by_cases a : adj u w <;> simp [selected,a,h]
    split_ifs at count <;> omega

/-- Incidence embedding and degree bounds for the unmarked columns. -/
theorem ordinary_column_routes [Fintype V] (G : SimpleGraph V)
    (m : IsOrderMinimalCounterexample G) (x : V)
    (ordinary : ∀ v, v ≠ x → Nat.card (G.neighborSet v) = 3)
    (P Q : Set V) (hp : G.IsIndepSet P) (hq : G.IsIndepSet Q)
    (apart : Disjoint P Q) (cov : P ∪ Q = ({x} : Set V)ᶜ) :
    let I := {w : P // ¬ G.Adj w.val x}
    let adj := fun (u : Q) (w : I) => G.Adj u.val w.val.val
    ∃ f : Option I ⊕ ↥Q → V, Function.Injective f ∧
      (∀ u w, adj u w → G.Adj (f (.inl (some w))) (f (.inr u))) ∧
      (∀ u : Q, G.Adj u.val x → G.Adj (f (.inl none)) (f (.inr u))) ∧
      (∀ u, (Finset.univ.filter (adj u)).card ≤ if G.Adj u.val x then 2 else 3) ∧
      (∀ w, (Finset.univ.filter fun u => adj u w).card = 3) ∧
      2 * Nat.card (Option I) - 1 < Nat.card V := by
  classical
  intro I adj
  let out (a : Option I) : V := a.elim x (fun w => w.val.val)
  have outside {v : V} (h : v ∈ P ∪ Q) : v ≠ x := by rwa [cov] at h
  have dst (p : P) (q : Q) : p.val ≠ q.val := fun e => Set.disjoint_left.mp apart p.property (e ▸ q.property)
  have io : Function.Injective out := by
    rintro (_|a) (_|b) h
    · rfl
    · exact (outside (Or.inl b.val.property) h.symm).elim
    · exact (outside (Or.inl a.val.property) h).elim
    · exact congrArg some (Subtype.ext (Subtype.ext h))
  have fi : Function.Injective (Sum.elim out (Subtype.val : ↥Q → V)) := by
    apply Sum.elim_injective.mpr
    refine ⟨io,Subtype.val_injective,?_⟩
    rintro (_|a) q
    · exact (outside (Or.inr q.property)).symm
    · exact dst a.val q
  have ff := four_cubic_neighbors_of_vertex_deletion G m x hp hq apart cov
  have nonempty (S : Set V) (h : 4 ≤ {w ∈ G.neighborSet x ∩ S | Nat.card (G.neighborSet w) = 3}.ncard) :
      ∃ w : S, G.Adj w.val x := by
    obtain ⟨v,hv⟩ := Set.nonempty_of_ncard_ne_zero (show {w ∈ G.neighborSet x ∩ S | Nat.card (G.neighborSet w) = 3}.ncard ≠ 0 by omega)
    exact ⟨⟨v,hv.1.2⟩,hv.1.1.symm⟩
  obtain ⟨p,px⟩ := nonempty P ff.1
  obtain ⟨q,_⟩ := nonempty Q ff.2
  have bal := (equal_shores_of_vertex_deletion G m hp hq ⟨_,p.property⟩ ⟨_,q.property⟩ apart cov).1
  have ev := Fintype.card_congr (shoreEquiv x P Q p apart cov)
  have pv := Fintype.card_congr (Equiv.optionSubtypeNe p)
  have lt : Fintype.card I < Fintype.card P := Fintype.card_subtype_lt (not_not.mpr px)
  change Nat.card P = Nat.card Q at bal
  simp only [Fintype.card_sum,Fintype.card_option,Nat.card_eq_fintype_card] at bal ev pv
  refine ⟨_,fi,fun _ _ h => h.symm,fun _ h => h.symm,?_,?_,?_⟩
  · intro u
    let F := Finset.univ.filter fun w : I => G.Adj u.val w.val.val
    have size : F.card ≤ (G.neighborSet u.val \ {x}).ncard := by
      let f (w : ↥F) : ↥(G.neighborSet u.val \ {x}) :=
        ⟨w.val.val.val,(Finset.mem_filter.mp w.property).2,outside (Or.inl w.val.val.property)⟩
      have h := Nat.card_le_card_of_injective f (fun _ _ eq => Subtype.ext (Subtype.ext
        (Subtype.ext (congrArg (fun v : ↥(G.neighborSet u.val \ {x}) => v.val) eq))))
      change F.card ≤ Nat.card ↥(G.neighborSet u.val \ {x})
      simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using h
    have deg := ordinary u.val (outside (Or.inr u.property))
    change (G.neighborSet u.val).ncard = 3 at deg
    by_cases ux : G.Adj u.val x
    · rw [if_pos ux]
      rw [Set.ncard_diff_singleton_of_mem (show x ∈ G.neighborSet u.val from ux),deg] at size
      exact size
    · rw [if_neg ux]
      exact size.trans ((Set.ncard_diff_singleton_le _ _).trans deg.le)
  · intro w
    let F := Finset.univ.filter fun u : Q => G.Adj u.val w.val.val
    let e : ↥F ≃ G.neighborSet w.val.val :=
      { toFun := fun u => ⟨u.val.val,(Finset.mem_filter.mp u.property).2.symm⟩
        invFun := fun v => by
          have vx : v.val ≠ x := fun eq => w.property ((congrArg (G.Adj w.val.val) eq).mp v.property)
          have mem : v.val ∈ P ∪ Q := by rwa [cov]
          have vq := mem.resolve_left (fun h => hp w.val.property h v.property.ne v.property)
          exact ⟨⟨v.val,vq⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,v.property.symm⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have card := (Nat.card_congr e).trans (ordinary _ (outside (Or.inl w.val.property)))
    simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using card
  · simp only [Nat.card_eq_fintype_card,Fintype.card_option]
    omega

/-- The ordinary-to-ordinary block in the actual deletion is invertible,
with no restriction on the number of marks. -/
theorem ordinary_adjacency_bijective [Fintype V] (G : SimpleGraph V)
    (m : IsOrderMinimalCounterexample G) (x : V)
    (ordinary : ∀ v, v ≠ x → Nat.card (G.neighborSet v) = 3)
    (W U : Set V) (hW : G.IsIndepSet W) (hU : G.IsIndepSet U)
    (dis : Disjoint W U) (cover : W ∪ U = ({x} : Set V)ᶜ) :
    Function.Bijective (adjacencyMap fun (u : {u : U // ¬ G.Adj u.val x})
      (w : {w : W // ¬ G.Adj w.val x}) => G.Adj u.val.val w.val.val) := by
  classical
  have inj (P Q : Set V) (hp : G.IsIndepSet P) (hq : G.IsIndepSet Q)
      (apart : Disjoint P Q) (cov : P ∪ Q = ({x} : Set V)ᶜ) :
      Function.Injective (adjacencyMap fun (u : {u : Q // ¬ G.Adj u.val x})
        (w : {w : P // ¬ G.Adj w.val x}) => G.Adj u.val.val w.val.val) := by
    obtain ⟨f,fi,edge,spoke,row,col,small⟩ := ordinary_column_routes G m x ordinary P Q hp hq apart cov
    exact ordinary_block_injective_of_routes
      (fun (u : Q) (w : {w : P // ¬ G.Adj w.val x}) => G.Adj u.val w.val.val)
      (fun u : Q => G.Adj u.val x) G m f fi edge spoke row col small
  have fw := inj W U hW hU dis cover
  have rv := inj U W hU hW dis.symm (by rwa [Set.union_comm])
  exact (Fintype.bijective_iff_injective_and_card _).2
    ⟨fw,le_antisymm (Fintype.card_le_of_injective _ fw) (Fintype.card_le_of_injective _ rv)⟩

end Erdos64.EightNeighborApex
