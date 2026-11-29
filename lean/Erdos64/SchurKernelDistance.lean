import Erdos64.SchurExtension

namespace Erdos64.EightNeighborApex
open ShortCycleReductions
open scoped Classical
universe u
variable {U W V : Type u} [Fintype U] [Fintype W]

/-- A null word on all columns must activate at least four marked
columns. Otherwise repair at most two of the deficient carriers and
leave one free, contradicting order minimality. -/
theorem full_kernel_four_marks (adj : U → W → Prop) (S : W → Prop)
    (G : SimpleGraph V) (m : IsOrderMinimalCounterexample G)
    (f : W ⊕ Option U → V) (inj : Function.Injective f)
    (edges : ∀ u w, adj u w → G.Adj (f (.inl w)) (f (.inr (some u))))
    (spokes : ∀ w, S w → G.Adj (f (.inl w)) (f (.inr none)))
    (row : ∀ u, (Finset.univ.filter (adj u)).card ≤ 3)
    (col : ∀ w, (if S w then 2 else 3) ≤ (Finset.univ.filter fun u => adj u w).card)
    (small : 2 * Nat.card W - 1 < Nat.card V)
    (b : W → ZMod 2) (ne : b ≠ 0) (zero : adjacencyMap adj b = 0) :
    4 ≤ (Finset.univ.filter fun w => S w ∧ b w ≠ 0).card := by
  classical
  let ends (u : U) := (Finset.univ.filter (adj u)).filter fun w => b w ≠ 0
  obtain ⟨w,hw⟩ : ∃ w, b w ≠ 0 := by by_contra! h; exact ne (funext h)
  letI : Nonempty W := ⟨w⟩
  apply four_marked_carriers m f inj ends _ (fun u w h => edges u w (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2)
    (fun w h => spokes w (Finset.mem_filter.mp h).2.1) _ _ _ small
  · intro u
    have h := congrFun zero u
    change adjacencyMap adj b u = 0 at h
    have eq : ∑ w ∈ Finset.univ.filter (adj u), b w = 0 := by simpa [adjacencyMap,LinearMap.sum_apply] using h
    rw [binary_sum] at eq
    obtain ⟨k,hk⟩ := ZMod.natCast_eq_zero_iff_even.mp eq
    have cap := (Finset.card_filter_le (Finset.univ.filter (adj u)) (fun w => b w ≠ 0)).trans (row u)
    change (ends u).card = k + k at hk
    change (ends u).card ≤ 3 at cap
    omega
  · have h := col w
    obtain ⟨u,hu⟩ := Finset.card_pos.mp (show 0 < (Finset.univ.filter fun u => adj u w).card by split_ifs at h <;> omega)
    exact ⟨u,w,by simpa [ends,hw] using (Finset.mem_filter.mp hu).2⟩
  · intro w
    have count : uses ends w = if b w ≠ 0 then (Finset.univ.filter fun u => adj u w).card else 0 := by
      by_cases h : b w = 0
      · simp [uses,ends,h]
      · simp only [uses,ends,Finset.mem_filter,Finset.mem_univ,true_and,if_pos h,Finset.card_filter]
        apply Finset.sum_congr rfl
        intro u _
        by_cases e : adj u w <;> simp [e,h]
    rw [count]
    have h := col w
    by_cases s : S w <;> by_cases z : b w = 0 <;> simp_all

/-- Every boundary null word lifts to a full null word. Its prescribed
marked values survive the extension, transferring the distance bound. -/
theorem schur_kernel_four_marks (adj : U → W → Prop) (T : U → Prop) (S : W → Prop)
    (inv : Function.Bijective (adjacencyMap fun (u : {u // ¬ T u}) (w : {w // ¬ S w}) => adj u.val w.val))
    (distance : ∀ b : W → ZMod 2, b ≠ 0 → adjacencyMap adj b = 0 →
      4 ≤ (Finset.univ.filter fun w => S w ∧ b w ≠ 0).card)
    (d : {w // S w} → ZMod 2) (ne : d ≠ 0) (ker : boundarySchur adj T S inv d = 0) :
    4 ≤ (Finset.univ.filter fun s => d s ≠ 0).card := by
  classical
  obtain ⟨b,⟨hs,_,test⟩,_⟩ := schur_extension adj T S inv d 0
  have full := test.mpr (by
    simpa only [Pi.zero_apply,Pi.zero_def.symm,map_zero,add_zero] using ker)
  have pos : b ≠ 0 := by
    intro eq
    apply ne
    funext s
    simpa [eq] using (hs s).symm
  have size := distance b pos full
  have eq : (Finset.univ.filter fun s => d s ≠ 0).card =
      (Finset.univ.filter fun w => S w ∧ b w ≠ 0).card := by
    apply Finset.card_bij (fun s _ => s.val)
    · intro s h
      simpa [s.property,hs s] using (Finset.mem_filter.mp h).2
    · exact fun _ _ _ _ h => Subtype.ext h
    · intro w h
      obtain ⟨sw,bw⟩ := (Finset.mem_filter.mp h).2
      refine ⟨⟨w,sw⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩
      rwa [← hs]
  exact eq.symm ▸ size

/-- In the vertex deletion the opposite shore contains all neighbors
except the apex, accounting for the two- and three-valent columns. -/
theorem opposite_shore_count [Fintype V] (G : SimpleGraph V) (x : V)
    (P Q : Set V) (hP : G.IsIndepSet P) (cover : P ∪ Q = ({x} : Set V)ᶜ)
    (cubic : ∀ v, v ≠ x → Nat.card (G.neighborSet v) = 3) (p : P) :
    (Finset.univ.filter fun q : Q => G.Adj q.val p.val).card = if G.Adj p.val x then 2 else 3 := by
  classical
  let N := Finset.univ.filter fun q : Q => G.Adj q.val p.val
  have outside {v : V} (h : v ∈ P ∪ Q) : v ≠ x := by rwa [cover] at h
  have im : Subtype.val '' (↑N : Set ↥Q) = G.neighborSet p.val \ {x} := by
    ext v
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact ⟨(Finset.mem_filter.mp hq).2.symm,outside (Or.inr q.property)⟩
    · rintro ⟨edge,vx⟩
      have h : v ∈ P ∪ Q := by rwa [cover]
      have vq := h.resolve_left (fun hp => hP p.property hp edge.ne edge)
      exact ⟨⟨v,vq⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,edge.symm⟩,rfl⟩
  have deg := cubic _ (outside (Or.inl p.property))
  change (G.neighborSet p.val).ncard = 3 at deg
  change N.card = _
  rw [← Set.ncard_coe_finset,← Set.ncard_image_of_injective _ Subtype.val_injective,im]
  by_cases edge : G.Adj p.val x
  · rw [if_pos edge,Set.ncard_diff_singleton_of_mem (show x ∈ G.neighborSet p.val from edge),deg]
  · have he : G.neighborSet p.val \ {x} = G.neighborSet p.val := by
      ext v
      exact ⟨And.left,fun h => ⟨h,fun eq => edge (eq ▸ h)⟩⟩
    rw [he,if_neg edge,deg]

/-- In the actual graph the kernel of the Schur complement has no
nonzero word of weight one, two or three. Interchanging the shores
gives the same statement for its transpose. -/
theorem apex_schur_kernel_distance [Fintype V] (G : SimpleGraph V) (m : IsOrderMinimalCounterexample G)
    (x : V) (cubic : ∀ v, v ≠ x → Nat.card (G.neighborSet v) = 3)
    (W U : Set V) (hW : G.IsIndepSet W) (hU : G.IsIndepSet U)
    (dis : Disjoint W U) (cover : W ∪ U = ({x} : Set V)ᶜ) :
    let T := fun u : U => G.Adj u.val x
    let S := fun w : W => G.Adj w.val x
    let adj := fun (u : U) (w : W) => G.Adj u.val w.val
    let K := boundarySchur adj T S (ordinary_adjacency_bijective G m x cubic W U hW hU dis cover)
    ∀ d, d ≠ 0 → K d = 0 → 4 ≤ (Finset.univ.filter fun s => d s ≠ 0).card := by
  classical
  intro T S adj K d ne zero
  apply schur_kernel_four_marks adj T S _ _ d ne zero
  have fw := (four_cubic_neighbors_of_vertex_deletion G m x hW hU dis cover).1
  obtain ⟨z,hz⟩ := Set.nonempty_of_ncard_ne_zero (show
    {w ∈ G.neighborSet x ∩ W | Nat.card (G.neighborSet w) = 3}.ncard ≠ 0 by omega)
  let w : W := ⟨z,hz.1.2⟩
  let e := shoreEquiv x W U w dis cover
  let f : ↥W ⊕ Option ↥U → V := Sum.elim Subtype.val (fun o => o.elim x Subtype.val)
  have outside {v : V} (h : v ∈ W ∪ U) : v ≠ x := by rwa [cover] at h
  have inj : Function.Injective f := by
    rintro (a|(_|a)) (b|(_|b)) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact (outside (Or.inl a.property) h).elim
    · exact (Set.disjoint_left.mp dis a.property ((show a.val = b.val from h).symm ▸ b.property)).elim
    · exact (outside (Or.inl b.property) h.symm).elim
    · rfl
    · exact (outside (Or.inr b.property) h.symm).elim
    · exact (Set.disjoint_right.mp dis a.property ((show a.val = b.val from h).symm ▸ b.property)).elim
    · exact (outside (Or.inr a.property) h).elim
    · exact congrArg (fun a : U => Sum.inr (some a)) (Subtype.ext h)
  apply full_kernel_four_marks adj S G m f inj (fun _ _ h => h.symm) (fun _ h => h)
  · intro u
    have h := opposite_shore_count G x U W hU (by rwa [Set.union_comm]) cubic u
    have bound : (Finset.univ.filter fun w : W => G.Adj w.val u.val).card ≤ 3 := by
      rw [h]; split <;> decide
    simpa [adj,G.adj_comm] using bound
  · exact fun w => (opposite_shore_count G x W U hW cover cubic w).ge
  · have fu := (four_cubic_neighbors_of_vertex_deletion G m x hW hU dis cover).2
    obtain ⟨u,hu⟩ := Set.nonempty_of_ncard_ne_zero (show
      {v ∈ G.neighborSet x ∩ U | Nat.card (G.neighborSet v) = 3}.ncard ≠ 0 by omega)
    have bal := (equal_shores_of_vertex_deletion G m hW hU ⟨_,w.property⟩ ⟨_,hu.1.2⟩ dis cover).1
    change Nat.card W = Nat.card U at bal
    have total := Fintype.card_congr e
    have size := Fintype.card_congr (Equiv.optionSubtypeNe w)
    simp only [Nat.card_eq_fintype_card,Fintype.card_sum,Fintype.card_option] at bal total size ⊢
    omega

end Erdos64.EightNeighborApex
