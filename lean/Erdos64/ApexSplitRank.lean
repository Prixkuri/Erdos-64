import Erdos64.ApexKernelRoutes

namespace Erdos64.EightNeighborApex
open ShortCycleReductions
open scoped Classical
universe u
variable {U I V : Type u} [Fintype U] [Fintype I]

/-- Dropping the marked-parity equation gives the matrix with one column
split into individual incidences. -/
noncomputable def splitSelection (adj : U → I → Prop) (N : Finset U) :
    ((I ⊕ ↥N) → ZMod 2) →ₗ[ZMod 2] (U → ZMod 2) :=
  LinearMap.pi fun u => (LinearMap.proj (some u)).comp (evenSelection adj N ∅)

private theorem full_rank_from_weight (adj : U → I → Prop) (N : Finset U) (S : Finset I)
    (bal : Fintype.card I + 1 = Fintype.card U)
    (sizes : (S.card = 3 ∧ N.card = 2) ∨ (S.card = 4 ∧ N.card = 3))
    (weight : ∀ v : LinearMap.ker (evenSelection adj N S), v ≠ 0 →
      4 ≤ (S.filter fun i => v.val (.inl i) ≠ 0).card) :
    Function.Surjective (evenSelection adj N S) := by
  classical
  let L := evenSelection adj N S
  let K := LinearMap.ker L
  have smax : S.card ≤ 4 := by rcases sizes with h|h <;> omega
  have mem (v : K) (hv : v ≠ 0) (i : I) (hi : i ∈ S) : v.val (.inl i) ≠ 0 := by
    have hw := weight v hv
    have eq := Finset.eq_of_subset_of_card_le (Finset.filter_subset (fun i => v.val (.inl i) ≠ 0) S)
      (smax.trans hw)
    have hit : i ∈ S.filter (fun j => v.val (.inl j) ≠ 0) := eq.symm ▸ hi
    exact (Finset.mem_filter.mp hit).2
  have null : Module.finrank (ZMod 2) K + 2 ≤ N.card := by
    rcases sizes with ⟨hs,hn⟩|⟨hs,hn⟩
    · have bot : K = ⊥ := by
        apply le_antisymm _ bot_le
        intro v hv
        change v = 0
        by_contra ne
        have hw := weight ⟨v,hv⟩ (fun eq => ne (congrArg Subtype.val eq))
        change 4 ≤ (S.filter fun i => v (.inl i) ≠ 0).card at hw
        have := Finset.card_filter_le S (fun i => v (.inl i) ≠ 0)
        omega
      simp [bot,hn]
    · obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
      let f : K →ₗ[ZMod 2] ZMod 2 := (LinearMap.proj (.inl i)).comp K.subtype
      have hf : Function.Injective f := (LinearMap.ker_eq_bot.mp
        (le_antisymm (fun v hv => by
          change v = 0
          by_contra ne
          exact mem v ne i hi (LinearMap.mem_ker.mp hv)) bot_le))
      have h := LinearMap.finrank_le_finrank_of_injective hf
      simpa [hn] using h
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  have hr := L.finrank_range_add_finrank_ker
  have hu := (LinearMap.range L).finrank_le
  rw [Module.finrank_pi] at hr hu ⊢
  simp only [Fintype.card_sum, Fintype.card_coe,Fintype.card_option] at hr hu ⊢
  change Module.finrank (ZMod 2) (LinearMap.range L) = _
  change Module.finrank (ZMod 2) (LinearMap.ker L) + 2 ≤ N.card at null
  omega

/-- Both the augmented parity matrix and the split adjacency matrix have
full row rank. The split kernel has dimension d(z)-1. -/
theorem split_rank_of_routes (adj : U → I → Prop) (N : Finset U) (S : Finset I)
    {G : SimpleGraph V} (minimal : IsOrderMinimalCounterexample G)
    (vertex : Option I ⊕ Option U → V) (inj : Function.Injective vertex)
    (ordinary : ∀ u i, adj u i → G.Adj (vertex (.inl (some i))) (vertex (.inr (some u))))
    (exceptional : ∀ u ∈ N, G.Adj (vertex (.inl none)) (vertex (.inr (some u))))
    (spokes : ∀ i ∈ S, G.Adj (vertex (.inl (some i))) (vertex (.inr none)))
    (row : ∀ u, (Finset.univ.filter (adj u)).card + (if u ∈ N then 1 else 0) ≤ 3)
    (col : ∀ i, (if i ∈ S then 2 else 3) ≤ (Finset.univ.filter fun u => adj u i).card)
    (small : 2 * Nat.card (Option I) - 1 < Nat.card V)
    (bal : Fintype.card I + 1 = Fintype.card U)
    (sizes : (S.card = 3 ∧ N.card = 2) ∨ (S.card = 4 ∧ N.card = 3)) :
    Function.Surjective (evenSelection adj N S) ∧ Function.Surjective (splitSelection adj N) ∧
      Module.finrank (ZMod 2) (LinearMap.ker (splitSelection adj N)) + 1 = N.card := by
  have full := full_rank_from_weight adj N S bal sizes
    (kernel_route_weight adj N S minimal vertex inj ordinary exceptional spokes row col small)
  have split : Function.Surjective (splitSelection adj N) := by
    intro w
    obtain ⟨v,hv⟩ := full (fun o => o.elim 0 w)
    exact ⟨v,funext fun u => congrFun hv (some u)⟩
  refine ⟨full,split,?_⟩
  have h := (splitSelection adj N).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr split,finrank_top,Module.finrank_pi,Module.finrank_pi] at h
  simp only [Fintype.card_sum,Fintype.card_coe] at h
  omega

/-- A nonempty left-kernel support has exactly two neighbors in the split
column. Counts on the other columns are taken before splitting. -/
theorem two_neighbors_in_left_kernel (adj : U → I → Prop) (N L : Finset U)
    (nonempty : L.Nonempty) (degree : N.card ≤ 3)
    (ordinaryEven : ∀ i, Even ((L.filter fun u => adj u i).card))
    (freeEven : Even ((L.filter fun u => u ∈ N).card))
    (full : Function.Surjective (splitSelection adj N)) :
    (L.filter fun u => u ∈ N).card = 2 := by
  classical
  let F := L.filter fun u => u ∈ N
  have sub : F ⊆ N := fun _ h => (Finset.mem_filter.mp h).2
  have bound := (Finset.card_le_card sub).trans degree
  change Even F.card at freeEven
  change F.card = 2
  suffices F.Nonempty by
    have := Finset.card_pos.mpr this
    obtain ⟨k,hk⟩ := freeEven
    omega
  by_contra empty
  have dis (u : U) (hu : u ∈ L) : u ∉ N := fun hn =>
    empty ⟨u, Finset.mem_filter.mpr ⟨hu,hn⟩⟩
  obtain ⟨r,hr⟩ := nonempty
  obtain ⟨v,hv⟩ := full (Pi.single r 1)
  have row (u : U) (hu : u ∈ L) :
      (splitSelection adj N v) u = ∑ i : I, if adj u i then v (.inl i) else 0 := by
    simp [splitSelection, evenSelection, dis u hu, LinearMap.sum_apply, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases ha : adj u i <;> simp [ha]
  have total : ∑ u ∈ L, (splitSelection adj N v) u = 0 := by
    rw [Finset.sum_congr rfl row, Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      ZMod.natCast_eq_zero_iff_even.mpr (ordinaryEven i), zero_mul]
  rw [hv, Finset.sum_pi_single'] at total
  simp [hr] at total

/-- Before splitting, all incidences at the free column use its single bit. -/
noncomputable def repeatColumn (N : Finset U) :
    (Option I → ZMod 2) →ₗ[ZMod 2] ((I ⊕ ↥N) → ZMod 2) :=
  LinearMap.pi fun j => LinearMap.proj (j.elim some (fun _ => none))

/-- Repeating the bit at a two-valent column embeds the original nullspace
in the one-dimensional split nullspace. -/
theorem unsplit_nullity_le_one (adj : U → I → Prop) (N : Finset U) (two : N.card = 2)
    (rank : Module.finrank (ZMod 2) (LinearMap.ker (splitSelection adj N)) + 1 = N.card) :
    Module.finrank (ZMod 2) (LinearMap.ker ((splitSelection adj N).comp (repeatColumn N))) ≤ 1 := by
  classical
  let A := (splitSelection adj N).comp (repeatColumn N)
  let f : LinearMap.ker A →ₗ[ZMod 2] LinearMap.ker (splitSelection adj N) :=
    ((repeatColumn N).comp (LinearMap.ker A).subtype).codRestrict _ (fun v => v.property)
  have inj : Function.Injective f := by
    intro v w eq
    have h := congrArg Subtype.val eq
    apply Subtype.ext
    funext j
    cases j with
    | some i => exact congrFun h (.inl i)
    | none =>
      obtain ⟨u,hu⟩ := Finset.card_pos.mp (show 0 < N.card by omega)
      exact congrFun h (.inr ⟨u,hu⟩)
  have h := LinearMap.finrank_le_finrank_of_injective inj
  change Module.finrank (ZMod 2) (LinearMap.ker A) ≤ 1
  omega

end Erdos64.EightNeighborApex






