import Erdos64.TutteMatchingDeficit
import Erdos64.SpanningFactors
import Erdos64.PathComponentDeficit
import Erdos64.OddCycles

namespace Erdos64.ShortCycleReductions
open SimpleGraph
open scoped Classical

universe u
variable {V : Type u} {G : SimpleGraph V}

private abbrev K (G : SimpleGraph V) := factorMatchingGraph G

private abbrev port (v w : V) (h : G.Adj v w) : FactorMatchingVertex G :=
  .inl ⟨v, ⟨w, h⟩⟩

private abbrev filler (v : V) (i : Fin ((G.neighborSet v).ncard - 2)) :
    FactorMatchingVertex G := .inr ⟨v, i⟩

private def group : FactorMatchingVertex G → V
  | .inl p => p.1
  | .inr f => f.1

private def target : FactorMatchingVertex G → V
  | .inl p => p.2.val
  | .inr f => f.1

private def originalEdge (x : FactorMatchingVertex G) : Sym2 V := s(group x, target x)

private def opposite (p : FactorPort G) : FactorPort G :=
  ⟨p.2.val, ⟨p.1, p.2.property.symm⟩⟩

private theorem opposite_injective : Function.Injective (opposite (G := G)) := by
  intro p q h
  have undo (r : FactorPort G) : opposite (opposite r) = r := by cases r; rfl
  simpa only [undo] using congrArg opposite h

/-- Surviving vertices whose entire neighborhood lies in the deleted set. -/
def factorBarrierIsolates (G : SimpleGraph V) (D : Set (FactorMatchingVertex G)) :
    Set (FactorMatchingVertex G) :=
  {x | x ∉ D ∧ ∀ y, (K G).Adj x y → y ∈ D}

private theorem group_port_filler (v w : V) (h : G.Adj v w)
    (i : Fin ((G.neighborSet v).ncard - 2)) : (K G).Adj (port v w h) (filler v i) := rfl

private theorem port_cross (v w : V) (h : G.Adj v w) :
    (K G).Adj (port v w h) (port w v h.symm) := rfl

private theorem ncard_grouped [Fintype V] {W : V → Type*} [∀ v, Finite (W v)]
    (S : Set (Σ v, W v)) :
    S.ncard = ∑ v, {w : W v | (⟨v, w⟩ : Σ v, W v) ∈ S}.ncard := by
  classical
  let e : S ≃ (Σ v, {w : W v // (⟨v, w⟩ : Σ v, W v) ∈ S}) :=
    ⟨fun ⟨⟨v, w⟩, h⟩ ↦ ⟨v, ⟨w, h⟩⟩, fun ⟨v, ⟨w, h⟩⟩ ↦ ⟨⟨v, w⟩, h⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  exact (Nat.card_congr e).trans Nat.card_sigma

private theorem port_ncard_in [Finite V] (v : V) (A : Set V) :
    {p : G.neighborSet v | p.val ∈ A}.ncard = (G.neighborSet v ∩ A).ncard := by
  apply Nat.card_congr
  exact ⟨fun p ↦ ⟨p.val.val, p.val.property, p.property⟩,
    fun p ↦ ⟨⟨p.val, p.property.1⟩, p.property.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

private theorem isolate_budget [Fintype V] (m : IsOrderMinimalCounterexample G)
    (D : Set (FactorMatchingVertex G)) :
    let I := factorBarrierIsolates G D
    let A : Set V := {v | ∃ i, filler v i ∈ I}
    let B : Set V := {v | ∃ p : G.neighborSet v, port v p.val p.property ∈ I}
    (2 : ℤ) * A.ncard + ∑ v ∈ B.toFinset, (((G.neighborSet v ∩ Aᶜ).ncard : ℤ) - 2) ≤
      (D.ncard : ℤ) - I.ncard := by
  classical
  intro I A B
  have filterA : A.toFinset = Finset.univ.filter (fun v ↦ v ∈ A) := by
    ext v; simp
  have filterB : B.toFinset = Finset.univ.filter (fun v ↦ v ∈ B) := by
    ext v; simp
  let F : Set (Σ v, Fin ((G.neighborSet v).ncard - 2)) := Sum.inr ⁻¹' I
  let P : Set (FactorPort G) := Sum.inl ⁻¹' I
  let Pout : Set (FactorPort G) := {p ∈ P | p.2.val ∉ A}
  let Pin : Set (FactorPort G) := {p ∈ P | p.2.val ∈ A}
  let DA : Set (FactorMatchingVertex G) := Sum.inl '' {p : FactorPort G | p.1 ∈ A}
  let DB : Set (FactorMatchingVertex G) := Sum.inr ''
    {f : (Σ v, Fin ((G.neighborSet v).ncard - 2)) | f.1 ∈ B}
  let DP : Set (FactorMatchingVertex G) := (Sum.inl ∘ opposite) '' Pout
  have splitI : I.ncard = P.ncard + F.ncard := by
    let e : I ≃ P ⊕ F :=
      { toFun := fun ⟨x, hx⟩ ↦ match x with
          | .inl p => .inl ⟨p, hx⟩
          | .inr f => .inr ⟨f, hx⟩
        invFun := fun x ↦ x.elim (fun p ↦ ⟨.inl p.val, p.property⟩)
          (fun f ↦ ⟨.inr f.val, f.property⟩)
        left_inv := by rintro ⟨p | f, h⟩ <;> rfl
        right_inv := by rintro (p | f) <;> rfl }
    exact (Nat.card_congr e).trans Nat.card_sum
  have splitP : Pout.ncard + Pin.ncard = P.ncard := by
    have s := Set.ncard_inter_add_ncard_diff_eq_ncard P {p : FactorPort G | p.2.val ∈ A}
    exact (Nat.add_comm _ _).trans s
  have hDA : DA ⊆ D := by
    rintro _ ⟨⟨v, p⟩, hv, rfl⟩
    obtain ⟨i, hi⟩ := hv
    exact hi.2 _ (group_port_filler v p.val p.property i).symm
  have hDB : DB ⊆ D := by
    rintro _ ⟨⟨v, i⟩, hv, rfl⟩
    obtain ⟨p, hp⟩ := hv
    exact hp.2 _ (group_port_filler v p.val p.property i)
  have hDP : DP ⊆ D := by
    rintro _ ⟨⟨v, p⟩, hp, rfl⟩
    exact hp.1.2 _ (port_cross v p.val p.property)
  have dAB : Disjoint DA DB := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨f, hf, eq⟩
    exact Sum.noConfusion eq
  have dP : Disjoint (DA ∪ DB) DP := by
    refine Set.disjoint_left.mpr ?_
    rintro _ (⟨p, hp, eq⟩ | ⟨f, hf, eq⟩) ⟨q, hq, rfl⟩
    · exact hq.2 (show (opposite q).1 ∈ A from Sum.inl.inj eq ▸ hp)
    · exact Sum.noConfusion eq
  have lower : DA.ncard + DB.ncard + DP.ncard ≤ D.ncard := by
    rw [← Set.ncard_union_eq dAB, ← Set.ncard_union_eq dP]
    exact Set.ncard_le_ncard (Set.union_subset (Set.union_subset hDA hDB) hDP)
  have cardDA : DA.ncard = ∑ v ∈ A.toFinset, (G.neighborSet v).ncard := by
    unfold DA
    rw [Set.ncard_image_of_injective _ Sum.inl_injective, ncard_grouped]
    rw [filterA, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro v _
    by_cases h : v ∈ A
    · have eq : {w : G.neighborSet v | (⟨v,w⟩ : FactorPort G) ∈
          {p : FactorPort G | p.1 ∈ A}} = Set.univ := by ext w; exact iff_true_intro h
      rw [eq, if_pos h, Set.ncard_univ]
      rfl
    · simp [h]
  have cardDB : DB.ncard = ∑ v ∈ B.toFinset, ((G.neighborSet v).ncard - 2) := by
    unfold DB
    rw [Set.ncard_image_of_injective _ Sum.inr_injective, ncard_grouped]
    rw [filterB, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro v _
    by_cases h : v ∈ B <;> simp [h]
  have cardDP : DP.ncard = Pout.ncard :=
    Set.ncard_image_of_injective _ (Sum.inl_injective.comp opposite_injective)
  have capF : F.ncard ≤ ∑ v ∈ A.toFinset, ((G.neighborSet v).ncard - 2) := by
    rw [ncard_grouped, filterA, Finset.sum_filter]
    apply Finset.sum_le_sum
    intro v _
    by_cases h : v ∈ A
    · simp only [if_pos h]
      exact (Set.ncard_le_card _).trans_eq (Nat.card_fin _)
    · have empty : {w : Fin ((G.neighborSet v).ncard - 2) | (⟨v, w⟩ : Σ v,
          Fin ((G.neighborSet v).ncard - 2)) ∈ F} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun i hi ↦ h ⟨i, hi⟩
      simp [h, empty]
  have capPin : Pin.ncard ≤ ∑ v ∈ B.toFinset, (G.neighborSet v ∩ A).ncard := by
    rw [ncard_grouped, filterB, Finset.sum_filter]
    apply Finset.sum_le_sum
    intro v _
    by_cases h : v ∈ B
    · simp only [if_pos h, ← port_ncard_in v A]
      exact Set.ncard_le_ncard (fun _ hw ↦ hw.2)
    · have empty : {w : G.neighborSet v | (⟨v, w⟩ : FactorPort G) ∈ Pin} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun p hp ↦ h ⟨p, hp.1⟩
      simp [h, empty]
  have amin : (∑ v ∈ A.toFinset, ((G.neighborSet v).ncard - 2)) + 2 * A.ncard =
      ∑ v ∈ A.toFinset, (G.neighborSet v).ncard := by
    rw [Set.ncard_eq_toFinset_card']
    have sumTwo : (∑ _ ∈ A.toFinset, (2 : ℕ)) = 2 * A.toFinset.card := by
      simp [Nat.mul_comm]
    rw [← sumTwo]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ Nat.sub_add_cancel ((by decide : 2 ≤ 3).trans (m.2.2.1 v))
  have bmin : (∑ v ∈ B.toFinset, (((G.neighborSet v ∩ Aᶜ).ncard : ℤ) - 2)) +
      (↑(∑ v ∈ B.toFinset, (G.neighborSet v ∩ A).ncard) : ℤ) = DB.ncard := by
    rw [cardDB, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    have sum := Set.ncard_inter_add_ncard_diff_eq_ncard (G.neighborSet v) A
    rw [Set.diff_eq] at sum
    have min := m.2.2.1 v
    change 3 ≤ (G.neighborSet v).ncard at min
    omega
  rw [cardDA, cardDP] at lower
  omega

private theorem no_single_edge_cut [Fintype V] (m : IsOrderMinimalCounterexample G)
    (S : Set V) {a b : V} (ha : a ∈ S) (hb : b ∉ S)
    (cross : ∀ x ∈ S, ∀ y ∉ S, G.Adj x y → x = a ∧ y = b) : False := by
  classical
  have small (T : Set V) (r s : V) (hr : r ∈ T)
      (hs : ∀ x ∈ T, ∀ y ∉ T, G.Adj x y → x = r ∧ y = s)
      (size : 2 * T.ncard ≤ Nat.card V) : False := by
    let H := G.induce T
    have no : ¬ HasPowerCycle H := by
      rintro ⟨k, hk, v, p, hp, len⟩
      let f : H →g G := ⟨Subtype.val, id⟩
      exact m.2.1 ⟨k, hk, v.val, p.map f, hp.map Subtype.val_injective, by simpa using len⟩
    have internal (v : T) (U : Set V) (keep : U ⊆ T) (adj : U ⊆ G.neighborSet v.val) :
        U.ncard ≤ (H.neighborSet v).ncard := by
      let f : U → H.neighborSet v := fun x ↦ ⟨⟨x.val, keep x.property⟩, adj x.property⟩
      exact Nat.card_le_card_of_injective f (fun x y e ↦
        Subtype.ext (congrArg (fun z : H.neighborSet v ↦ z.val.val) e))
    have rootDegree : 2 ≤ (H.neighborSet ⟨r, hr⟩).ncard := by
      let U := G.neighborSet r \ {s}
      have c := internal ⟨r, hr⟩ U
        (fun x hx ↦ by
          by_contra h
          exact hx.2 ((hs r hr x h hx.1).2 ▸ Set.mem_singleton s)) (fun _ h ↦ h.1)
      have split := Set.ncard_inter_add_ncard_diff_eq_ncard (G.neighborSet r) {s}
      have one := Set.ncard_le_ncard (Set.inter_subset_right (s := G.neighborSet r) (t := {s}))
      rw [Set.ncard_singleton] at one
      have degree := m.2.2.1 r
      change 3 ≤ (G.neighborSet r).ncard at degree
      change _ + U.ncard = _ at split
      omega
    have other (v : T) (ne : v ≠ ⟨r, hr⟩) : 3 ≤ (H.neighborSet v).ncard :=
      (m.2.2.1 v.val).trans (internal v (G.neighborSet v.val)
        (fun x hx ↦ by
          by_contra h
          exact ne (Subtype.ext (hs v.val v.property x h hx).1)) Set.Subset.rfl)
    obtain ⟨W, inst, J, noj, deg, card⟩ := repair_one_degree_two H ⟨r, hr⟩ no rootDegree other
    letI := inst
    have pos : 0 < T.ncard := (Set.ncard_pos).mpr ⟨r, hr⟩
    have hpos : 0 < Nat.card W := by
      change Nat.card W = 2 * T.ncard - 1 at card
      omega
    haveI : Nonempty W := Nat.card_pos_iff.mp hpos |>.1
    exact noj (m.2.2.2 W J inferInstance deg (by
      change Nat.card W = 2 * T.ncard - 1 at card
      omega))
  have count := Set.ncard_add_ncard_compl S
  by_cases h : 2 * S.ncard ≤ Nat.card V
  · exact small S a b ha cross h
  · apply small Sᶜ b a hb _ (by omega)
    intro x hx y hy e
    have p := cross y (by simpa using hy) x hx e.symm
    exact ⟨p.2, p.1⟩

private theorem minimal_preconnected [Fintype V] (m : IsOrderMinimalCounterexample G) :
    G.Preconnected := by
  intro a b
  by_contra h
  let S : Set V := {x | G.Reachable a x}
  exact no_single_edge_cut m S (Reachable.refl a) h
    (fun x hx y hy e ↦ (hy (hx.trans e.reachable)).elim)

private theorem minimal_delete_edge_preconnected [Fintype V] (m : IsOrderMinimalCounterexample G)
    (a b : V) : (G.deleteEdges {s(a, b)}).Preconnected := by
  let H := G.deleteEdges {s(a, b)}
  have reachable : H.Reachable a b := by
    by_contra h
    let S : Set V := {x | H.Reachable a x}
    apply no_single_edge_cut m S (Reachable.refl a) h
    intro x hx y hy e
    have same : s(x, y) = s(a, b) := by
      by_contra ne
      exact hy (hx.trans ((SimpleGraph.deleteEdges_adj.mpr ⟨e, ne⟩).reachable))
    rw [Sym2.eq_iff] at same
    rcases same with hab | ⟨rfl, rfl⟩
    · exact hab
    · exact (h hx).elim
  intro x y
  obtain ⟨p⟩ := minimal_preconnected m x y
  induction p with
  | nil => exact Reachable.refl _
  | @cons u v w e p ih =>
    apply Reachable.trans _ ih
    by_cases edge : s(u, v) ∈ ({s(a, b)} : Set (Sym2 V))
    · rw [Set.mem_singleton_iff, Sym2.eq_iff] at edge
      rcases edge with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact reachable
      · exact reachable.symm
    · exact (SimpleGraph.deleteEdges_adj.mpr ⟨e, edge⟩).reachable

private theorem minimal_delete_cubic_preconnected [Fintype V] (m : IsOrderMinimalCounterexample G)
    (v : V) (cubic : (G.neighborSet v).ncard = 3) :
    (G.induce ({v}ᶜ : Set V)).Preconnected := by
  classical
  let H := G.induce ({v}ᶜ : Set V)
  have twoNeighbors (S : Set V) (hne : S.Nonempty) (out : v ∉ S)
      (cross : ∀ x ∈ S, ∀ y ∉ S, G.Adj x y → y = v) :
      2 ≤ (G.neighborSet v ∩ S).ncard := by
    by_contra! bound
    have one := (Set.ncard_le_one (s := G.neighborSet v ∩ S) (Set.toFinite _)).mp
      (show (G.neighborSet v ∩ S).ncard ≤ 1 by omega)
    by_cases nonempty : (G.neighborSet v ∩ S).Nonempty
    · obtain ⟨a, ha⟩ := nonempty
      apply no_single_edge_cut m S ha.2 out
      intro x hx y hy e
      have eq := cross x hx y hy e
      subst y
      exact ⟨one x ⟨e.symm, hx⟩ a ha, rfl⟩
    · obtain ⟨a, ha⟩ := hne
      apply no_single_edge_cut m S ha out
      intro x hx y hy e
      have eq := cross x hx y hy e
      subst y
      exact (nonempty ⟨x, e.symm, hx⟩).elim
  intro a b
  by_contra notReach
  let S : Set V := {x | ∃ hx : x ≠ v, H.Reachable a ⟨x, hx⟩}
  let T : Set V := {x | x ≠ v ∧ x ∉ S}
  have aS : a.val ∈ S := ⟨a.property, Reachable.refl a⟩
  have bT : b.val ∈ T := ⟨b.property, fun ⟨_, h⟩ ↦ notReach h⟩
  have closedS (x : V) (hx : x ∈ S) (y : V) (hy : y ∉ S) (e : G.Adj x y) : y = v := by
    by_contra ne
    obtain ⟨off, path⟩ := hx
    exact hy ⟨ne, path.trans (show H.Adj ⟨x, off⟩ ⟨y, ne⟩ from e).reachable⟩
  have closedT (x : V) (hx : x ∈ T) (y : V) (hy : y ∉ T) (e : G.Adj x y) : y = v := by
    by_contra ne
    have yin : y ∈ S := by
      by_contra h
      exact hy ⟨ne, h⟩
    exact hx.1 (closedS y yin x hx.2 e.symm)
  have sumS := twoNeighbors S ⟨_, aS⟩ (fun ⟨h, _⟩ ↦ h rfl) closedS
  have sumT := twoNeighbors T ⟨_, bT⟩ (fun h ↦ h.1 rfl) closedT
  have dis : Disjoint (G.neighborSet v ∩ S) (G.neighborSet v ∩ T) :=
    Set.disjoint_left.mpr fun _ hs ht ↦ ht.2.2 hs.2
  have cap := Set.ncard_le_ncard (Set.union_subset
    (Set.inter_subset_left (s := G.neighborSet v) (t := S))
    (Set.inter_subset_left (s := G.neighborSet v) (t := T)))
  rw [Set.ncard_union_eq dis, cubic] at cap
  omega

private abbrev Remaining (G : SimpleGraph V) (D : Set (FactorMatchingVertex G)) :=
  ((⊤ : (K G).Subgraph).deleteVerts D).verts

private abbrev remainingGraph (G : SimpleGraph V) (D : Set (FactorMatchingVertex G)) :=
  ((⊤ : (K G).Subgraph).deleteVerts D).coe

private def remaining {D : Set (FactorMatchingVertex G)} (x : FactorMatchingVertex G)
    (hx : x ∉ D) : Remaining G D := ⟨x, ⟨Set.mem_univ _, hx⟩⟩

private theorem surviving_adj {D : Set (FactorMatchingVertex G)} {x y : Remaining G D}
    (e : (K G).Adj x.val y.val) : (remainingGraph G D).Adj x y :=
  ⟨x.property, y.property, e⟩

private theorem group_reach_filler {D : Set (FactorMatchingVertex G)}
    (v : V) (i : Fin ((G.neighborSet v).ncard - 2)) (hi : filler v i ∉ D)
    (p : G.neighborSet v) (hp : port v p.val p.property ∉ D)
    (x : Remaining G D) (hx : group x.val = v) :
    (remainingGraph G D).Reachable x (remaining (filler v i) hi) := by
  rcases x with ⟨⟨w, q⟩ | ⟨w, j⟩, h⟩
  · change w = v at hx
    subst w
    exact (surviving_adj (group_port_filler v q.val q.property i)).reachable
  · change w = v at hx
    subst w
    let a := remaining (port v p.val p.property) hp
    have edge : (remainingGraph G D).Adj ⟨filler v j, h⟩ a :=
      surviving_adj (group_port_filler v p.val p.property j).symm
    have edge' : (remainingGraph G D).Adj a (remaining (filler v i) hi) :=
      surviving_adj (group_port_filler v p.val p.property i)
    exact edge.reachable.trans edge'.reachable

private theorem core_reachable {W : Type*} (D : Set (FactorMatchingVertex G))
    (L : SimpleGraph W) (orig : W → V) (conn : L.Preconnected)
    (good : ∀ w, (∃ i, filler (orig w) i ∉ D) ∧
      (∃ p : G.neighborSet (orig w), port (orig w) p.val p.property ∉ D))
    (lift : ∀ {v w}, L.Adj v w → ∃ e : G.Adj (orig v) (orig w),
      port (orig v) (orig w) e ∉ D ∧ port (orig w) (orig v) e.symm ∉ D)
    {a b : W} (x y : Remaining G D) (hx : group x.val = orig a) (hy : group y.val = orig b) :
    (remainingGraph G D).Reachable x y := by
  choose fi hf using fun w ↦ (good w).1
  choose pi hp using fun w ↦ (good w).2
  let r (w : W) := remaining (filler (orig w) (fi w)) (hf w)
  have within (w : W) (z : Remaining G D) (hz : group z.val = orig w) :
      (remainingGraph G D).Reachable z (r w) :=
    group_reach_filler _ _ (hf w) (pi w) (hp w) z hz
  have step {v w : W} (e : L.Adj v w) : (remainingGraph G D).Reachable (r v) (r w) := by
    obtain ⟨h, left, right⟩ := lift e
    let p := remaining (port (orig v) (orig w) h) left
    let q := remaining (port (orig w) (orig v) h.symm) right
    have edge : (remainingGraph G D).Adj p q := surviving_adj (port_cross _ _ h)
    exact (within v p rfl).symm.trans (edge.reachable.trans (within w q rfl))
  have along {v w : W} (p : L.Walk v w) : (remainingGraph G D).Reachable (r v) (r w) := by
    induction p with
    | nil => exact Reachable.refl _
    | cons e _ ih => exact (step e).trans ih
  obtain ⟨p⟩ := conn a b
  exact (within a x hx).trans ((along p).trans (within b y hy).symm)

private theorem odd_count_le_isolates_add_one [Finite V] (D : Set (FactorMatchingVertex G))
    (main : ∀ (x y : Remaining G D), x.val ∉ factorBarrierIsolates G D →
      y.val ∉ factorBarrierIsolates G D → (remainingGraph G D).Reachable x y) :
    (remainingGraph G D).oddComponents.ncard ≤ (factorBarrierIsolates G D).ncard + 1 := by
  classical
  let H := remainingGraph G D
  choose rep eq using fun C : H.ConnectedComponent ↦ C.exists_rep
  let f (C : H.ConnectedComponent) : Option (factorBarrierIsolates G D) :=
    if h : (rep C).val ∈ factorBarrierIsolates G D then some ⟨(rep C).val, h⟩ else none
  have inj : Function.Injective f := by
    intro C E same
    unfold f at same
    by_cases c : (rep C).val ∈ factorBarrierIsolates G D <;>
      by_cases e : (rep E).val ∈ factorBarrierIsolates G D <;> simp [c, e] at same
    · exact (eq C).symm.trans ((congrArg H.connectedComponentMk (Subtype.ext same)).trans (eq E))
    · exact (eq C).symm.trans ((ConnectedComponent.sound (main (rep C) (rep E) c e)).trans (eq E))
  letI : Fintype ↑(factorBarrierIsolates G D) := Fintype.ofFinite _
  exact (Set.ncard_le_card _).trans ((Nat.card_le_card_of_injective f inj).trans_eq (by
    simp [Nat.card_eq_fintype_card]
    exact Nat.card_eq_fintype_card.symm))

private theorem cubic_group_removed_main [Fintype V] (m : IsOrderMinimalCounterexample G)
    (D : Set (FactorMatchingVertex G)) (v : V) (cubic : (G.neighborSet v).ncard = 3)
    (allFillers : ∀ i, filler v i ∈ D)
    (shape : ∀ x ∈ D, (∃ i, x = filler v i) ∨ ∃ (w : V) (e : G.Adj w v), x = port w v e) :
    ∀ (x y : Remaining G D), x.val ∉ factorBarrierIsolates G D →
      y.val ∉ factorBarrierIsolates G D → (remainingGraph G D).Reachable x y := by
  let L := G.induce ({v}ᶜ : Set V)
  have noFiller {w : V} (hw : w ≠ v) (i : Fin ((G.neighborSet w).ncard - 2)) :
      filler w i ∉ D := by
    intro h
    rcases shape _ h with ⟨j, eq⟩ | ⟨a, e, eq⟩
    · exact hw (congrArg group eq)
    · exact Sum.noConfusion eq
  have noPort {w z : V} (hz : z ≠ v) (e : G.Adj w z) : port w z e ∉ D := by
    intro h
    rcases shape _ h with ⟨j, eq⟩ | ⟨a, f, eq⟩
    · exact Sum.noConfusion eq
    · exact hz (congrArg target eq)
  have good (w : ↥({v}ᶜ : Set V)) : (∃ i, filler w.val i ∉ D) ∧
      (∃ p : G.neighborSet w.val, port w.val p.val p.property ∉ D) := by
    have deg := m.2.2.1 w.val
    change 3 ≤ (G.neighborSet w.val).ncard at deg
    refine ⟨⟨⟨0, by omega⟩, noFiller w.property _⟩, ?_⟩
    have more : 1 < Fintype.card (G.neighborSet w.val) := by
      rw [← Nat.card_eq_fintype_card]
      exact (by decide : 1 < 3).trans_le deg
    obtain ⟨a, b, ne⟩ := Fintype.one_lt_card_iff.mp more
    by_cases ha : a.val = v
    · exact ⟨b, noPort (fun hb ↦ ne (Subtype.ext (ha.trans hb.symm))) b.property⟩
    · exact ⟨a, noPort ha a.property⟩
  have lift {a b : ↥({v}ᶜ : Set V)} (h : L.Adj a b) : ∃ e : G.Adj a.val b.val,
      port a.val b.val e ∉ D ∧ port b.val a.val e.symm ∉ D :=
    ⟨h, noPort b.property h, noPort a.property h.symm⟩
  have attach (x : Remaining G D) (notIso : x.val ∉ factorBarrierIsolates G D) :
      ∃ y : Remaining G D, group y.val ≠ v ∧ (remainingGraph G D).Reachable x y := by
    by_cases same : group x.val = v
    · rcases x with ⟨⟨w, p⟩ | ⟨w, i⟩, hx⟩
      · change w = v at same
        subst w
        let y := port p.val v p.property.symm
        have openY : y ∉ D := by
          intro cut
          apply notIso
          refine ⟨hx.2, ?_⟩
          rintro (q | ⟨u, j⟩) e
          · change opposite ⟨v, p⟩ = q at e
            subst q
            exact cut
          · change v = u at e
            subst u
            exact allFillers j
        exact ⟨remaining y openY, p.property.ne.symm,
          (surviving_adj (port_cross v p.val p.property)).reachable⟩
      · change w = v at same
        subst w
        exact (hx.2 (allFillers i)).elim
    · exact ⟨x, same, Reachable.refl x⟩
  intro x y hx hy
  obtain ⟨a, ha, pa⟩ := attach x hx
  obtain ⟨b, hb, pb⟩ := attach y hy
  have core := core_reachable D L Subtype.val (minimal_delete_cubic_preconnected m v cubic)
    good (fun {_ _} ↦ lift) (a := ⟨group a.val, ha⟩) (b := ⟨group b.val, hb⟩) a b rfl rfl
  exact pa.trans (core.trans pb.symm)

private theorem factor_even [Fintype V] (m : IsOrderMinimalCounterexample G) :
    Even (Nat.card (FactorMatchingVertex G)) := by
  classical
  change Even (Nat.card (FactorPort G ⊕ (Σ v, Fin ((G.neighborSet v).ncard - 2))))
  rw [Nat.card_sum, Nat.card_sigma, Nat.card_sigma, ← Finset.sum_add_distrib]
  refine ⟨∑ v, ((G.neighborSet v).ncard - 1), ?_⟩
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ ↦ by
    rw [Nat.card_fin]
    have min := m.2.2.1 v
    change 3 ≤ (G.neighborSet v).ncard at min
    change (G.neighborSet v).ncard + ((G.neighborSet v).ncard - 2) = _
    omega

private theorem small_deletion_nonpositive [Fintype V] (m : IsOrderMinimalCounterexample G)
    (D : Set (FactorMatchingVertex G)) (small : D.ncard ≤ 1)
    (noIso : (factorBarrierIsolates G D).ncard = 0) :
    tutteDeficit (K G) D ≤ 0 := by
  classical
  have mainOfCore (L : SimpleGraph V) (conn : L.Preconnected)
      (good : ∀ w, (∃ i, filler w i ∉ D) ∧
        (∃ p : G.neighborSet w, port w p.val p.property ∉ D))
      (lift : ∀ {v w}, L.Adj v w → ∃ e : G.Adj v w,
        port v w e ∉ D ∧ port w v e.symm ∉ D) :
      (remainingGraph G D).oddComponents.ncard ≤ 1 := by
    have h := odd_count_le_isolates_add_one D (fun x y _ _ ↦
      core_reachable D L id conn good (fun {_ _} ↦ lift)
        (a := group x.val) (b := group y.val) x y rfl rfl)
    omega
  have min (v : V) : 3 ≤ (G.neighborSet v).ncard := m.2.2.1 v
  have hasPort (v : V) : 1 < Fintype.card (G.neighborSet v) := by
    rw [← Nat.card_eq_fintype_card]
    exact (by decide : 1 < 3).trans_le (min v)
  have fillerIndex (v : V) : Fin ((G.neighborSet v).ncard - 2) := ⟨0, by have := min v; omega⟩
  by_cases empty : D = ∅
  · have bound := mainOfCore G (minimal_preconnected m)
      (fun w ↦ by
        obtain ⟨p, _, _⟩ := Fintype.one_lt_card_iff.mp (hasPort w)
        exact ⟨⟨fillerIndex w, by simp [empty]⟩, ⟨p, by simp [empty]⟩⟩)
      (fun e ↦ ⟨e, by simp [empty], by simp [empty]⟩)
    have card : (Remaining G D).ncard = Nat.card (FactorMatchingVertex G) := by
      simp [Remaining, Subgraph.verts_top, empty]
    have even := factor_even m
    have notOdd : ¬ Odd (remainingGraph G D).oddComponents.ncard := by
      intro odd
      have par : Odd (Remaining G D).ncard := (odd_ncard_oddComponents _).mp odd
      rw [card, Nat.odd_iff] at par
      rw [Nat.even_iff] at even
      omega
    change ((remainingGraph G D).oddComponents.ncard : ℤ) - D.ncard ≤ 0
    rw [Nat.odd_iff] at notOdd
    omega
  · obtain ⟨z, hz⟩ := Set.nonempty_iff_ne_empty.mpr empty
    have eq : D = {z} := Set.Subset.antisymm
      (fun x hx ↦ (Set.ncard_le_one (Set.toFinite _)).mp small x hx z hz)
      (Set.singleton_subset_iff.mpr hz)
    have bound : (remainingGraph G D).oddComponents.ncard ≤ 1 := by
      rcases z with ⟨a, p⟩ | ⟨a, i⟩
      · let L := G.deleteEdges {s(a, p.val)}
        apply mainOfCore L (minimal_delete_edge_preconnected m a p.val)
        · intro w
          refine ⟨⟨fillerIndex w, by rw [eq]; exact fun h ↦ Sum.noConfusion h⟩, ?_⟩
          obtain ⟨q, r, ne⟩ := Fintype.one_lt_card_iff.mp (hasPort w)
          by_cases hq : port w q.val q.property ∈ D
          · refine ⟨r, fun hr ↦ ne ?_⟩
            have h : port w q.val q.property = port w r.val r.property := by
              rw [eq] at hq hr
              exact hq.trans hr.symm
            exact Subtype.ext (congrArg target h)
          · exact ⟨q, hq⟩
        · intro v w h
          obtain ⟨e, keep⟩ := SimpleGraph.deleteEdges_adj.mp h
          rw [eq]
          refine ⟨e, ?_, ?_⟩
          · intro hh
            exact keep (Set.mem_singleton_iff.mpr (congrArg originalEdge hh))
          · intro hh
            exact keep (Set.mem_singleton_iff.mpr (Sym2.eq_swap.trans (congrArg originalEdge hh)))
      · by_cases cubic : (G.neighborSet a).ncard = 3
        · have all (j : Fin ((G.neighborSet a).ncard - 2)) : filler a j ∈ D := by
            have same : i = j := Fin.ext (by have := i.isLt; have := j.isLt; omega)
            rw [← same]
            exact hz
          have count := odd_count_le_isolates_add_one D
            (cubic_group_removed_main m D a cubic all
              (fun x hx ↦ Or.inl ⟨i, by simpa only [eq, Set.mem_singleton_iff] using hx⟩))
          omega
        · apply mainOfCore G (minimal_preconnected m)
          · intro w
            obtain ⟨p, _, _⟩ := Fintype.one_lt_card_iff.mp (hasPort w)
            refine ⟨?_, ⟨p, by rw [eq]; exact fun h ↦ Sum.noConfusion h⟩⟩
            by_cases same : w = a
            · subst w
              have more : 1 < Fintype.card (Fin ((G.neighborSet a).ncard - 2)) := by
                rw [Fintype.card_fin]
                have := min a
                omega
              obtain ⟨j, hj⟩ := Fintype.exists_ne_of_one_lt_card more i
              refine ⟨j, ?_⟩
              rw [eq, Set.mem_singleton_iff]
              exact fun h ↦ hj (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)
            · refine ⟨fillerIndex w, ?_⟩
              rw [eq, Set.mem_singleton_iff]
              exact fun h ↦ same (congrArg group h)
          · intro v w e
            rw [eq]
            exact ⟨e, fun h ↦ Sum.noConfusion h, fun h ↦ Sum.noConfusion h⟩
    change ((remainingGraph G D).oddComponents.ncard : ℤ) - D.ncard ≤ 0
    have dcard : D.ncard = 1 := by rw [eq, Set.ncard_singleton]
    omega

/-- Every positive-deficiency deletion set in the port–filler graph of a
minimal counterexample has at least two more vertices than the remaining isolates. -/
theorem factor_tutte_positive_isolate_gap [Fintype V] (m : IsOrderMinimalCounterexample G)
    (D : Set (FactorMatchingVertex G)) (positive : 0 < tutteDeficit (factorMatchingGraph G) D) :
    (factorBarrierIsolates G D).ncard + 2 ≤ D.ncard := by
  classical
  by_contra! small
  let I := factorBarrierIsolates G D
  let A : Set V := {v | ∃ i, filler v i ∈ I}
  let B : Set V := {v | ∃ p : G.neighborSet v, port v p.val p.property ∈ I}
  have gap : (D.ncard : ℤ) - I.ncard ≤ 1 := by
    change D.ncard < I.ncard + 2 at small
    omega
  have budget := isolate_budget m D
  change (2 : ℤ) * A.ncard + ∑ v ∈ B.toFinset, (((G.neighborSet v ∩ Aᶜ).ncard : ℤ) - 2) ≤
    (D.ncard : ℤ) - I.ncard at budget
  have emptyA : A = ∅ := by
    by_contra h
    have apart : Disjoint A.toFinset B.toFinset := by
      apply Finset.disjoint_left.mpr
      intro v ha hb
      obtain ⟨i, hi⟩ := Set.mem_toFinset.mp ha
      obtain ⟨p, hp⟩ := Set.mem_toFinset.mp hb
      exact hi.1 (hp.2 _ (group_port_filler v p.val p.property i))
    have neA : A.toFinset.Nonempty := by
      obtain ⟨v, hv⟩ := Set.nonempty_iff_ne_empty.mpr h
      exact ⟨v, Set.mem_toFinset.mpr hv⟩
    have slack := fractional_two_factor_slack m A.toFinset B.toFinset neA apart
    rw [Set.coe_toFinset, ← Set.ncard_eq_toFinset_card'] at slack
    have eq : (∑ _ ∈ B.toFinset, (2 : ℤ)) = 2 * (B.toFinset.card : ℤ) := by
      simp [mul_comm]
    have sum := Finset.sum_sub_distrib (s := B.toFinset)
      (f := fun v ↦ ((G.neighborSet v ∩ Aᶜ).ncard : ℤ)) (g := fun _ ↦ (2 : ℤ))
    rw [eq] at sum
    omega
  by_cases emptyI : I = ∅
  · have zero : I.ncard = 0 := by rw [emptyI, Set.ncard_empty]
    exact (not_lt_of_ge (small_deletion_nonpositive m D (by omega) zero)) positive
  have noFillerIso (v : V) (i : Fin ((G.neighborSet v).ncard - 2)) : filler v i ∉ I :=
    fun h ↦ (show v ∉ A by simp [emptyA]) ⟨i, h⟩
  obtain ⟨v, hv⟩ : B.Nonempty := by
    obtain ⟨⟨v, p⟩ | ⟨v, i⟩, h⟩ := Set.nonempty_iff_ne_empty.mpr emptyI
    · exact ⟨v, p, h⟩
    · exact (noFillerIso v i h).elim
  rw [emptyA] at budget
  simp only [Set.ncard_empty, Nat.cast_zero, mul_zero, zero_add, Set.compl_empty,
    Set.inter_univ] at budget
  have unit (u : V) : (1 : ℤ) ≤ ((G.neighborSet u).ncard : ℤ) - 2 := by
    have h := m.2.2.1 u
    change 3 ≤ (G.neighborSet u).ncard at h
    omega
  have bound := Finset.sum_le_sum (s := B.toFinset) (fun u _ ↦ unit u)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, ← Set.ncard_eq_toFinset_card'] at bound
  have sizeB : B.ncard ≤ 1 := by omega
  have eqB : B = {v} :=
    Set.Subset.antisymm (fun u hu ↦ (Set.ncard_le_one (Set.toFinite _)).mp sizeB u hu v hv)
      (Set.singleton_subset_iff.mpr hv)
  have cubic : (G.neighborSet v).ncard = 3 := by
    have one : B.toFinset = {v} := by ext u; simp [eqB]
    rw [one, Finset.sum_singleton] at budget
    have := unit v
    omega
  let i : Fin ((G.neighborSet v).ncard - 2) := ⟨0, by omega⟩
  let P : Set (FactorPort G) := Sum.inl ⁻¹' I
  let cross : Set (FactorMatchingVertex G) := (Sum.inl ∘ opposite) '' P
  let forced := insert (filler v i) cross
  have imageI : Sum.inl '' P = I := by
    apply Set.Subset.antisymm
    · rintro _ ⟨p, hp, rfl⟩
      exact hp
    · rintro (p | ⟨w, j⟩) h
      · exact ⟨p, h, rfl⟩
      · exact (noFillerIso w j h).elim
  have cardP : P.ncard = I.ncard := by
    rw [← imageI, Set.ncard_image_of_injective _ Sum.inl_injective]
  have force : forced ⊆ D := by
    intro x hx
    rcases Set.mem_insert_iff.mp hx with eq | ⟨⟨w, p⟩, hp, eq⟩
    · subst x
      obtain ⟨p, hp⟩ := hv
      exact hp.2 _ (group_port_filler v p.val p.property i)
    · subst x
      exact hp.2 _ (port_cross w p.val p.property)
  have cardForced : forced.ncard = I.ncard + 1 := by
    change (insert (filler v i) cross).ncard = _
    rw [Set.ncard_insert_of_notMem, Set.ncard_image_of_injective _
      (Sum.inl_injective.comp opposite_injective), cardP]
    rintro ⟨p, hp, eq⟩
    exact Sum.noConfusion eq
  have same : forced = D :=
    Set.eq_of_subset_of_ncard_le force (by omega)
  have all (j : Fin ((G.neighborSet v).ncard - 2)) : filler v j ∈ D := by
    have sameIndex : j = i := Fin.ext (by have := j.isLt; have := i.isLt; omega)
    exact force (Set.mem_insert_iff.mpr (.inl (sameIndex ▸ rfl)))
  have shape (x : FactorMatchingVertex G) (hx : x ∈ D) :
      (∃ j, x = filler v j) ∨ ∃ (w : V) (e : G.Adj w v), x = port w v e := by
    rw [← same] at hx
    rcases Set.mem_insert_iff.mp hx with eq | ⟨⟨w, p⟩, hp, eq⟩
    · exact .inl ⟨i, eq⟩
    · have hw : w = v := Set.mem_singleton_iff.mp (eqB ▸ (show w ∈ B from ⟨p, hp⟩))
      subst w
      exact .inr ⟨p.val, p.property.symm, eq.symm⟩
  have count := odd_count_le_isolates_add_one D (cubic_group_removed_main m D v cubic all shape)
  change (remainingGraph G D).oddComponents.ncard ≤ I.ncard + 1 at count
  have dcard : D.ncard = I.ncard + 1 := same ▸ cardForced
  change 0 < ((remainingGraph G D).oddComponents.ncard : ℤ) - D.ncard at positive
  omega

/-- Choose a largest maximum-deficiency deletion set in the port–filler graph;
when the maximum matching leaves vertices unmatched, the isolate gap is at least two. -/
theorem exists_largest_positive_factor_tutte_barrier [Fintype V]
    (m : IsOrderMinimalCounterexample G)
    (M : (factorMatchingGraph G).Subgraph) (hm : M.IsMatching)
    (maximum : ∀ N : (factorMatchingGraph G).Subgraph, N.IsMatching →
      Nat.card N.coe.edgeSet ≤ Nat.card M.coe.edgeSet)
    (positive : 0 < Nat.card {z : FactorMatchingVertex G // z ∉ M.verts}) :
    ∃ D : Set (FactorMatchingVertex G),
      tutteDeficit (factorMatchingGraph G) D =
        (Nat.card {z : FactorMatchingVertex G // z ∉ M.verts} : ℤ) ∧
      (∀ T, tutteDeficit (factorMatchingGraph G) T ≤ tutteDeficit (factorMatchingGraph G) D) ∧
      (∀ T, tutteDeficit (factorMatchingGraph G) T = tutteDeficit (factorMatchingGraph G) D →
        T.ncard ≤ D.ncard) ∧
      (factorBarrierIsolates G D).ncard + 2 ≤ D.ncard := by
  letI : Fintype (FactorMatchingVertex G) := Fintype.ofFinite _
  obtain ⟨D, eq, best, largest⟩ := exists_largest_tutte_barrier M hm maximum
  refine ⟨D, eq, best, largest, factor_tutte_positive_isolate_gap m D ?_⟩
  rw [eq]
  exact_mod_cast positive

/-- A largest maximum-deficiency deletion set has the isolate gap and all of
its nonsingleton odd components are nonbipartite. -/
theorem exists_largest_positive_factor_tutte_barrier_with_nonbipartite_components [Fintype V]
    (m : IsOrderMinimalCounterexample G)
    (M : (factorMatchingGraph G).Subgraph) (hm : M.IsMatching)
    (maximum : ∀ N : (factorMatchingGraph G).Subgraph, N.IsMatching →
      Nat.card N.coe.edgeSet ≤ Nat.card M.coe.edgeSet)
    (positive : 0 < Nat.card {z : FactorMatchingVertex G // z ∉ M.verts}) :
    ∃ D : Set (FactorMatchingVertex G),
      tutteDeficit (factorMatchingGraph G) D =
        (Nat.card {z : FactorMatchingVertex G // z ∉ M.verts} : ℤ) ∧
      (∀ T, tutteDeficit (factorMatchingGraph G) T ≤ tutteDeficit (factorMatchingGraph G) D) ∧
      (∀ T, tutteDeficit (factorMatchingGraph G) T = tutteDeficit (factorMatchingGraph G) D →
        T.ncard ≤ D.ncard) ∧
      (factorBarrierIsolates G D).ncard + 2 ≤ D.ncard ∧
      ∀ C : ((⊤ : (factorMatchingGraph G).Subgraph).deleteVerts D).coe.ConnectedComponent,
        Odd C.supp.ncard → 1 < C.supp.ncard → ¬ C.toSimpleGraph.IsBipartite := by
  obtain ⟨D, eq, best, largest, gap⟩ :=
    exists_largest_positive_factor_tutte_barrier m M hm maximum positive
  exact ⟨D, eq, best, largest, gap, largest_tutte_barrier_odd_component_not_bipartite D best largest⟩

/-- A surviving isolated vertex corresponds to its singleton connected component. -/
noncomputable def factorBarrierIsolatesEquivSingletonComponents
    (G : SimpleGraph V) (D : Set (FactorMatchingVertex G)) :
    ↥(factorBarrierIsolates G D) ≃
      {C : ((⊤ : (factorMatchingGraph G).Subgraph).deleteVerts D).coe.ConnectedComponent //
        C.supp.ncard = 1} := by
  let H := remainingGraph G D
  let vertex (x : factorBarrierIsolates G D) := remaining x.val x.property.1
  have singleton (x : factorBarrierIsolates G D) :
      (H.connectedComponentMk (vertex x)).supp = {vertex x} := by
    ext y
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, Set.mem_singleton_iff]
    constructor
    · intro h
      obtain ⟨p⟩ := h.symm
      cases p with
      | nil => rfl
      | @cons _ z _ e _ => exact (z.property.2 (x.property.2 z.val e.2.2)).elim
    · rintro rfl
      exact Reachable.refl _
  let f (x : factorBarrierIsolates G D) :
      {C : H.ConnectedComponent // C.supp.ncard = 1} :=
    ⟨H.connectedComponentMk (vertex x), by rw [singleton, Set.ncard_singleton]⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro x y eq
    have supports := congrArg (fun c : {C : H.ConnectedComponent // C.supp.ncard = 1} ↦
      c.val.supp) eq
    change (H.connectedComponentMk (vertex x)).supp =
      (H.connectedComponentMk (vertex y)).supp at supports
    rw [singleton, singleton] at supports
    exact Subtype.ext (congrArg (fun z : Remaining G D ↦ z.val)
      (Set.singleton_injective supports))
  · intro C
    obtain ⟨x, sx⟩ := Set.ncard_eq_one.mp C.property
    have hx : x ∈ C.val.supp := sx.symm ▸ Set.mem_singleton x
    have iso : x.val ∈ factorBarrierIsolates G D := by
      refine ⟨x.property.2, fun y e ↦ ?_⟩
      by_contra hy
      let z := remaining y hy
      have hz := C.val.mem_supp_of_adj_mem_supp hx (show H.Adj x z from surviving_adj e)
      rw [sx, Set.mem_singleton_iff] at hz
      exact e.ne (congrArg Subtype.val hz.symm)
    exact ⟨⟨x.val, iso⟩, Subtype.ext ((C.val.mem_supp_iff x).mp hx)⟩

/-- The odd components split into singleton components (one per isolated vertex)
and odd components on more than one vertex. -/
theorem factorBarrier_oddComponents_ncard [Finite V]
    (G : SimpleGraph V) (D : Set (FactorMatchingVertex G)) :
    let H := ((⊤ : (factorMatchingGraph G).Subgraph).deleteVerts D).coe
    H.oddComponents.ncard = (factorBarrierIsolates G D).ncard +
      {C : H.ConnectedComponent | Odd C.supp.ncard ∧ 1 < C.supp.ncard}.ncard := by
  intro H
  let S : Set H.ConnectedComponent := {C | C.supp.ncard = 1}
  let T : Set H.ConnectedComponent := {C | Odd C.supp.ncard ∧ 1 < C.supp.ncard}
  have partition : H.oddComponents = S ∪ T := by
    ext C
    change Odd C.supp.ncard ↔ C.supp.ncard = 1 ∨ Odd C.supp.ncard ∧ 1 < C.supp.ncard
    constructor
    · intro h
      have pos := h.pos
      by_cases one : C.supp.ncard = 1
      · exact .inl one
      · exact .inr ⟨h, by omega⟩
    · rintro (one | ⟨odd, _⟩)
      · rw [one]; decide
      · exact odd
  have dis : Disjoint S T := Set.disjoint_left.mpr fun C hS hT ↦ by
    exact (ne_of_lt hT.2) hS.symm
  have eqS : (factorBarrierIsolates G D).ncard = S.ncard :=
    Nat.card_congr (factorBarrierIsolatesEquivSingletonComponents G D)
  rw [partition, Set.ncard_union_eq dis, eqS]

/-- If the least path-component count `p` is positive, a largest maximum-deficiency
deletion set leaves at least `2 * p + 2` nonsingleton odd components, all nonbipartite. -/
theorem exists_largest_factor_tutte_barrier_with_many_odd_components [Fintype V]
    (m : IsOrderMinimalCounterexample G) (p : ℕ)
    (least : IsLeast {k : ℕ | ∃ J : SimpleGraph V, J ≤ G ∧
      (∀ v, (J.neighborSet v).ncard ≤ 2) ∧ k = pathComponentCount J} p)
    (positive : 0 < p) :
    ∃ D : Set (FactorMatchingVertex G),
      tutteDeficit (factorMatchingGraph G) D = 2 * (p : ℤ) ∧
      (∀ T, tutteDeficit (factorMatchingGraph G) T ≤ tutteDeficit (factorMatchingGraph G) D) ∧
      (∀ T, tutteDeficit (factorMatchingGraph G) T = tutteDeficit (factorMatchingGraph G) D →
        T.ncard ≤ D.ncard) ∧
      let H := ((⊤ : (factorMatchingGraph G).Subgraph).deleteVerts D).coe
      2 * p + 2 ≤ {C : H.ConnectedComponent | Odd C.supp.ncard ∧ 1 < C.supp.ncard}.ncard ∧
      ∀ C : H.ConnectedComponent, Odd C.supp.ncard → 1 < C.supp.ncard →
        ¬ C.toSimpleGraph.IsBipartite := by
  have min (v : V) : 2 ≤ (G.neighborSet v).ncard := (by decide : 2 ≤ 3).trans (m.2.2.1 v)
  have botDegree (v : V) : ((⊥ : SimpleGraph V).neighborSet v).ncard ≤ 2 := by
    change (∅ : Set V).ncard ≤ 2
    simp
  obtain ⟨M, matching, _, _, maximum, _⟩ :=
    exists_maximum_factorMatching_minimizing_total_deficit min bot_le botDegree
  obtain ⟨q, leastQ, deficit⟩ :=
    factorMatching_maximum_unmatched_eq_twice_min_pathComponentCount min M matching maximum
  have equal := (leastQ.2 least.1).antisymm (least.2 leastQ.1)
  subst q
  obtain ⟨D, eq, best, largest, gap, nonbipartite⟩ :=
    exists_largest_positive_factor_tutte_barrier_with_nonbipartite_components
      m M matching maximum (by omega)
  rw [deficit, Nat.cast_mul, Nat.cast_ofNat] at eq
  refine ⟨D, eq, best, largest, ?_, nonbipartite⟩
  have split := factorBarrier_oddComponents_ncard G D
  change ((remainingGraph G D).oddComponents.ncard : ℤ) - (D.ncard : ℤ) = 2 * (p : ℤ) at eq
  change (remainingGraph G D).oddComponents.ncard = (factorBarrierIsolates G D).ncard +
    {C : (remainingGraph G D).ConnectedComponent | Odd C.supp.ncard ∧ 1 < C.supp.ncard}.ncard at split
  change 2 * p + 2 ≤
    {C : (remainingGraph G D).ConnectedComponent | Odd C.supp.ncard ∧ 1 < C.supp.ncard}.ncard
  omega

private def vertexKind : FactorMatchingVertex G → ℕ
  | .inl _ => 0
  | .inr _ => 1

private theorem factor_adj_projection {x y : FactorMatchingVertex G} (e : (K G).Adj x y) :
    (group x = group y ∧ vertexKind x + vertexKind y = 1) ∨
      (G.Adj (group x) (group y) ∧ vertexKind x = 0 ∧ vertexKind y = 0) := by
  rcases x with ⟨v, w, edge⟩ | ⟨v, i⟩ <;> rcases y with ⟨u, z, h⟩ | ⟨u, j⟩
  · change opposite ⟨v, ⟨w, edge⟩⟩ = ⟨u, ⟨z, h⟩⟩ at e
    have eq : w = u := congrArg Sigma.fst e
    subst u
    exact .inr ⟨edge, rfl, rfl⟩
  · exact .inl ⟨e, rfl⟩
  · change u = v at e
    exact .inl ⟨e.symm, rfl⟩
  · exact e.elim

private theorem factor_walk_projection {x y : FactorMatchingVertex G} (p : (K G).Walk x y) :
    ∃ q : G.Walk (group x) (group y),
      (q.length + vertexKind x + vertexKind y) % 2 = p.length % 2 ∧
      ∀ v, v ∈ q.support ↔ v ∈ p.support.map group := by
  induction p with
  | @nil u => exact ⟨.nil, by rcases u with p | f <;> simp [vertexKind], fun _ ↦ Iff.rfl⟩
  | @cons x z y edge p ih =>
    obtain ⟨q, parity, support⟩ := ih
    rcases factor_adj_projection edge with ⟨same, kinds⟩ | ⟨cross, left, right⟩
    · refine ⟨q.copy same.symm rfl, ?_, ?_⟩
      · rw [Walk.length_copy, Walk.length_cons]
        omega
      · intro v
        rw [Walk.support_copy, Walk.support_cons, List.map_cons, List.mem_cons, ← support]
        exact ⟨Or.inr, fun h ↦ h.elim (fun eq ↦ by
          rw [eq, same]
          exact q.start_mem_support) id⟩
    · refine ⟨.cons cross q, ?_, ?_⟩
      · rw [Walk.length_cons, Walk.length_cons]
        omega
      · intro v
        simp only [Walk.support_cons, List.map_cons, List.mem_cons, support]

/-- Collapsing within-group steps in a closed walk preserves its length parity
and gives exactly the original vertices corresponding to its visited groups. -/
theorem factor_odd_closed_walk_projects {x : FactorMatchingVertex G} (p : (factorMatchingGraph G).Walk x x)
    (odd : Odd p.length) :
    ∃ q : G.Walk (group x) (group x), Odd q.length ∧
      ∀ v, v ∈ q.support ↔ ∃ y ∈ p.support, group y = v := by
  obtain ⟨q, parity, support⟩ := factor_walk_projection p
  refine ⟨q, ?_, ?_⟩
  · rw [Nat.odd_iff] at odd ⊢
    omega
  · simpa only [List.mem_map] using support

private theorem cycle_group_has_port_and_filler {x : FactorMatchingVertex G}
    {p : (K G).Walk x x} (cycle : p.IsCycle) {y : FactorMatchingVertex G} (hy : y ∈ p.support) :
    (∃ q : G.neighborSet (group y), port (group y) q.val q.property ∈ p.support) ∧
      (∃ i, filler (group y) i ∈ p.support) := by
  have deg := cycle.ncard_neighborSet_toSubgraph_eq_two hy
  have inWalk {z : FactorMatchingVertex G} (e : p.toSubgraph.Adj y z) : z ∈ p.support :=
    p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert e.symm)
  rcases y with ⟨v, q⟩ | ⟨v, i⟩
  · refine ⟨⟨q, hy⟩, ?_⟩
    by_contra no
    have only : (p.toSubgraph.neighborSet (.inl ⟨v, q⟩)).ncard ≤ 1 := by
      apply (Set.ncard_le_one p.finite_neighborSet_toSubgraph).mpr
      intro a ha b hb
      have unique (z : FactorMatchingVertex G) (e : p.toSubgraph.Adj (.inl ⟨v,q⟩) z) :
          z = Sum.inl (opposite ⟨v,q⟩) := by
        have raw := p.toSubgraph.adj_sub e
        rcases z with r | ⟨u,j⟩
        · change opposite ⟨v, q⟩ = r at raw
          exact congrArg Sum.inl raw.symm
        · change v = u at raw
          subst u
          exact (no ⟨j, inWalk e⟩).elim
      exact (unique a ha).trans (unique b hb).symm
    omega
  · refine ⟨?_, ⟨i, hy⟩⟩
    have ne : (p.toSubgraph.neighborSet (.inr ⟨v, i⟩)).Nonempty :=
      Set.nonempty_of_ncard_ne_zero (by rw [deg]; decide)
    obtain ⟨z, e⟩ := ne
    have raw := p.toSubgraph.adj_sub e
    rcases z with ⟨u,q⟩ | f
    · change u = v at raw
      subst u
      exact ⟨q, inWalk e⟩
    · exact raw.elim

/-- Extract an odd cycle from a nonbipartite surviving component, and project
it to an odd closed walk in the original graph. Each visited group has a port
and a filler on the auxiliary cycle. -/
theorem factor_nonbipartite_component_projects_odd_walk (D : Set (FactorMatchingVertex G))
    (C : ((⊤ : (factorMatchingGraph G).Subgraph).deleteVerts D).coe.ConnectedComponent)
    (nonbip : ¬ C.toSimpleGraph.IsBipartite) :
    ∃ (x : C) (p : C.toSimpleGraph.Walk x x), p.IsCycle ∧ Odd p.length ∧
      ∃ q : G.Walk (group x.val.val) (group x.val.val), Odd q.length ∧
        (∀ v, v ∈ q.support ↔ ∃ y ∈ p.support, group y.val.val = v) ∧
        ∀ v ∈ q.support,
          (∃ (w : G.neighborSet v) (a : C), a ∈ p.support ∧
            a.val.val = port v w.val w.property) ∧
          ∃ (i : Fin ((G.neighborSet v).ncard - 2)) (b : C), b ∈ p.support ∧
            b.val.val = filler v i := by
  obtain ⟨n, odd, x, p, cycle, len⟩ := odd_cycle_of_not_bipartite nonbip
  let incl : C.toSimpleGraph →g K G := ⟨fun a ↦ a.val.val, fun adj ↦ adj.2.2⟩
  let P := p.map incl
  have injective : Function.Injective incl :=
    fun _ _ h ↦ Subtype.ext (Subtype.ext h)
  have hOdd : Odd p.length := len ▸ odd
  have projected := factor_odd_closed_walk_projects P (by simpa [P] using hOdd)
  obtain ⟨q, oddQ, support⟩ := projected
  have liftSupport {z : FactorMatchingVertex G} (hz : z ∈ P.support) :
      ∃ y ∈ p.support, incl y = z := by
    simpa only [P, Walk.support_map, List.mem_map] using hz
  have memSupport {y : C} (hy : y ∈ p.support) : incl y ∈ P.support := by
    change incl y ∈ (p.map incl).support
    rw [Walk.support_map]
    exact List.mem_map.mpr ⟨y, hy, rfl⟩
  refine ⟨x, p, cycle, hOdd, q, oddQ, ?_, ?_⟩
  · intro v
    rw [support]
    constructor
    · rintro ⟨z, hz, eq⟩
      obtain ⟨y, hy, rfl⟩ := liftSupport hz
      exact ⟨y, hy, eq⟩
    · rintro ⟨y, hy, eq⟩
      exact ⟨incl y, memSupport hy, eq⟩
  · intro v hv
    obtain ⟨z, hz, rfl⟩ := (support v).mp hv
    obtain ⟨⟨w, hw⟩, ⟨i, hi⟩⟩ := cycle_group_has_port_and_filler (cycle.map injective) hz
    obtain ⟨a, ha, e⟩ := liftSupport hw
    obtain ⟨b, hb, f⟩ := liftSupport hi
    exact ⟨⟨w, a, ha, e⟩, ⟨i, b, hb, f⟩⟩

private noncomputable def oddComponentEmbedding [Finite V] (D : Set (FactorMatchingVertex G))
    (n : ℕ) (count : n ≤ {C : (remainingGraph G D).ConnectedComponent |
      Odd C.supp.ncard ∧ 1 < C.supp.ncard}.ncard) :
    Fin n ↪ {C : (remainingGraph G D).ConnectedComponent //
      Odd C.supp.ncard ∧ 1 < C.supp.ncard} := by
  let S : Set (remainingGraph G D).ConnectedComponent :=
    {C | Odd C.supp.ncard ∧ 1 < C.supp.ncard}
  letI : Fintype S := Fintype.ofFinite _
  have bound : n ≤ Fintype.card S := (show _ ≤ Nat.card S from count).trans_eq
    Nat.card_eq_fintype_card
  exact (Fin.castLEEmb bound).trans (Fintype.equivFin S).symm.toEmbedding

/-- At positive minimum path count `p`, `2*p+2` distinct surviving auxiliary
components yield pairwise vertex-disjoint odd closed walks in the original graph. -/
theorem exists_disjoint_odd_closed_walks_of_positive_path_count [Fintype V]
    (m : IsOrderMinimalCounterexample G) (p : ℕ)
    (least : IsLeast {k : ℕ | ∃ J : SimpleGraph V, J ≤ G ∧
      (∀ v, (J.neighborSet v).ncard ≤ 2) ∧ k = pathComponentCount J} p)
    (positive : 0 < p) :
    ∃ (D : Set (FactorMatchingVertex G))
      (C : Fin (2 * p + 2) ↪
        ((⊤ : (factorMatchingGraph G).Subgraph).deleteVerts D).coe.ConnectedComponent)
      (base : (i : Fin (2 * p + 2)) → C i)
      (P : (i : Fin (2 * p + 2)) → (C i).toSimpleGraph.Walk (base i) (base i))
      (Q : (i : Fin (2 * p + 2)) → G.Walk (group (base i).val.val) (group (base i).val.val)),
      tutteDeficit (factorMatchingGraph G) D = 2 * (p : ℤ) ∧
      (∀ i, Odd (C i).supp.ncard ∧ 1 < (C i).supp.ncard ∧
        (P i).IsCycle ∧ Odd (P i).length ∧ Odd (Q i).length) ∧
      (∀ i v, v ∈ (Q i).support ↔ ∃ x ∈ (P i).support, group x.val.val = v) ∧
      ∀ i j, i ≠ j → (Q i).support.Disjoint (Q j).support := by
  classical
  obtain ⟨D, deficit, _, _, count, nonbip⟩ :=
    exists_largest_factor_tutte_barrier_with_many_odd_components m p least positive
  let H := remainingGraph G D
  let index := oddComponentEmbedding D (2 * p + 2) count
  let C : Fin (2 * p + 2) ↪ H.ConnectedComponent := index.trans
    ⟨Subtype.val, Subtype.val_injective⟩
  have facts (i : Fin (2 * p + 2)) : Odd (C i).supp.ncard ∧ 1 < (C i).supp.ncard :=
    (index i).property
  choose x P cycle oddP Q oddQ project used using fun i ↦
    factor_nonbipartite_component_projects_odd_walk D (C i)
      (nonbip (C i) (facts i).1 (facts i).2)
  refine ⟨D, C, x, P, Q, deficit,
    fun i ↦ ⟨(facts i).1, (facts i).2, cycle i, oddP i, oddQ i⟩, project, ?_⟩
  intro i j ne
  apply List.disjoint_left.mpr
  intro v hi hj
  obtain ⟨⟨w, a, _, ea⟩, _⟩ := used i v hi
  obtain ⟨_, ⟨f, b, _, eb⟩⟩ := used j v hj
  have adj : H.Adj a.val b.val := surviving_adj (by rw [ea, eb]; exact group_port_filler _ _ _ _)
  have bIn : b.val ∈ (C i).supp := (C i).mem_supp_of_adj_mem_supp a.property adj
  exact ne (C.injective (ConnectedComponent.eq_of_common_vertex bIn b.property))

/-- At positive minimum path count `p`, the original graph has at least
`2*p+2` pairwise vertex-disjoint induced odd cycles. -/
theorem exists_disjoint_induced_odd_cycles_of_positive_path_count [Fintype V]
    (m : IsOrderMinimalCounterexample G) (p : ℕ)
    (least : IsLeast {k : ℕ | ∃ J : SimpleGraph V, J ≤ G ∧
      (∀ v, (J.neighborSet v).ncard ≤ 2) ∧ k = pathComponentCount J} p)
    (positive : 0 < p) :
    ∃ (base : Fin (2 * p + 2) → V) (C : (i : Fin (2 * p + 2)) → G.Walk (base i) (base i)),
      (∀ i, (C i).IsCycle ∧ Odd (C i).length ∧
        ∀ x y, x ∈ (C i).support → y ∈ (C i).support → G.Adj x y → s(x, y) ∈ (C i).edges) ∧
      ∀ i j, i ≠ j → (C i).support.Disjoint (C j).support := by
  obtain ⟨D, Kcomp, root, P, Q, _, properties, _, apart⟩ :=
    exists_disjoint_odd_closed_walks_of_positive_path_count m p least positive
  choose base C cycle odd inside induced using fun i ↦
    induced_odd_cycle_of_odd_closed_walk (Q i) (properties i).2.2.2.2
  refine ⟨base, C, fun i ↦ ⟨cycle i, odd i, induced i⟩, ?_⟩
  intro i j ne
  exact List.disjoint_left.mpr fun _ hi hj ↦
    List.disjoint_left.mp (apart i j ne) (inside i hi) (inside j hj)

/-- If a group retains both a port and a filler, it retains every vertex. -/
def factorBarrierGroupsComplete (G : SimpleGraph V) (D : Set (FactorMatchingVertex G)) : Prop :=
  ∀ v : V, (∃ w : G.neighborSet v, port v w.val w.property ∉ D) →
    (∃ i, filler v i ∉ D) → ∀ z, group z = v → z ∉ D

/-- The terminal step of the restoration argument. At deficiency `2*p`, if
all groups with both kinds of surviving vertices are complete and all nonsingleton
odd components remain nonbipartite, the original graph has `2*p+2` pairwise
vertex-disjoint induced odd cycles with no edges between them. -/
theorem exists_separated_induced_odd_cycles_of_complete_factor_barrier [Fintype V]
    (m : IsOrderMinimalCounterexample G) (p : ℕ) (positive : 0 < p)
    (D : Set (FactorMatchingVertex G))
    (deficit : tutteDeficit (factorMatchingGraph G) D = 2 * (p : ℤ))
    (complete : factorBarrierGroupsComplete G D)
    (nonbip : ∀ C : ((⊤ : (factorMatchingGraph G).Subgraph).deleteVerts D).coe.ConnectedComponent,
      Odd C.supp.ncard → 1 < C.supp.ncard → ¬ C.toSimpleGraph.IsBipartite) :
    ∃ (base : Fin (2 * p + 2) → V) (C : (i : Fin (2 * p + 2)) → G.Walk (base i) (base i)),
      (∀ i, (C i).IsCycle ∧ Odd (C i).length ∧
        ∀ x y, x ∈ (C i).support → y ∈ (C i).support → G.Adj x y → s(x, y) ∈ (C i).edges) ∧
      ∀ i j, i ≠ j → (C i).support.Disjoint (C j).support ∧
        ∀ x ∈ (C i).support, ∀ y ∈ (C j).support, ¬ G.Adj x y := by
  classical
  let H := remainingGraph G D
  let S : Set H.ConnectedComponent := {C | Odd C.supp.ncard ∧ 1 < C.supp.ncard}
  have hpos : 0 < tutteDeficit (factorMatchingGraph G) D := by rw [deficit]; omega
  have gap := factor_tutte_positive_isolate_gap m D hpos
  have split : H.oddComponents.ncard = (factorBarrierIsolates G D).ncard + S.ncard :=
    factorBarrier_oddComponents_ncard G D
  have eq : (H.oddComponents.ncard : ℤ) - D.ncard = 2 * (p : ℤ) := deficit
  have count : 2 * p + 2 ≤ S.ncard := by omega
  let index := oddComponentEmbedding D (2 * p + 2) count
  let comp (i : Fin (2 * p + 2)) : H.ConnectedComponent := (index i).val
  choose root P cycleP oddP Q oddQ project visited using fun i ↦
    factor_nonbipartite_component_projects_odd_walk D (comp i)
      (nonbip (comp i) (index i).property.1 (index i).property.2)
  choose base C cycle odd inside induced using fun i ↦
    induced_odd_cycle_of_odd_closed_walk (Q i) (oddQ i)
  refine ⟨base, C, fun i ↦ ⟨cycle i, odd i, induced i⟩, ?_⟩
  have sameComponent {i j : Fin (2 * p + 2)} {a : comp i} {b : comp j}
      (reach : H.Reachable a.val b.val) : i = j := by
    have bIn : b.val ∈ (comp i).supp := by
      exact ((comp i).mem_supp_iff b.val).mpr
        ((ConnectedComponent.sound reach.symm).trans (((comp i).mem_supp_iff a.val).mp a.property))
    exact index.injective (Subtype.ext (ConnectedComponent.eq_of_common_vertex bIn b.property))
  have portIn (i : Fin (2 * p + 2)) (v : V) (hv : v ∈ (C i).support) (w : G.neighborSet v) :
      ∃ x : comp i, x.val.val = port v w.val w.property := by
    obtain ⟨⟨z, a, _, ha⟩, ⟨f, b, _, hb⟩⟩ := visited i v (inside i hv)
    have portOpen : port v z.val z.property ∉ D := ha ▸ a.val.property.2
    have fillerOpen : filler v f ∉ D := hb ▸ b.val.property.2
    let x := remaining (port v w.val w.property)
      (complete v ⟨z, portOpen⟩ ⟨f, fillerOpen⟩ _ rfl)
    have adj : H.Adj b.val x :=
      surviving_adj (by rw [hb]; exact (group_port_filler _ _ _ _).symm)
    exact ⟨⟨x, (comp i).mem_supp_of_adj_mem_supp b.property adj⟩, rfl⟩
  intro i j ne
  constructor
  · apply List.disjoint_left.mpr
    intro v hi hj
    obtain ⟨⟨w, a, _, ea⟩, _⟩ := visited i v (inside i hi)
    obtain ⟨_, ⟨f, b, _, eb⟩⟩ := visited j v (inside j hj)
    have adj : H.Adj a.val b.val :=
      surviving_adj (by rw [ea, eb]; exact group_port_filler _ _ _ _)
    exact ne (sameComponent adj.reachable)
  · intro v hv w hw e
    obtain ⟨a, ha⟩ := portIn i v hv ⟨w, e⟩
    obtain ⟨b, hb⟩ := portIn j w hw ⟨v, e.symm⟩
    have adj : H.Adj a.val b.val := surviving_adj (by rw [ha, hb]; exact port_cross _ _ _)
    exact ne (sameComponent adj.reachable)

private theorem add_vertex_odd_components {A B : Type*} [Finite A] [Finite B]
    (H : SimpleGraph A) (J : SimpleGraph B) (e : A ↪ B) (z : B)
    (adj : ∀ a b, J.Adj (e a) (e b) ↔ H.Adj a b)
    (fresh : ∀ a, e a ≠ z) (cover : ∀ b, b = z ∨ ∃ a, e a = b)
    (main : H.ConnectedComponent)
    (mainTouch : ∃ a ∈ main.supp, J.Adj z (e a)) (mainLarge : 1 < main.supp.ncard)
    (touchBound : {C : H.ConnectedComponent | ∃ a ∈ C.supp, J.Adj z (e a)}.ncard ≤ 2)
    (bound : J.oddComponents.ncard + 1 ≤ H.oddComponents.ncard)
    (nonbip : ∀ C : H.ConnectedComponent, Odd C.supp.ncard → 1 < C.supp.ncard →
      ¬ C.toSimpleGraph.IsBipartite) :
    J.oddComponents.ncard + 1 = H.oddComponents.ncard ∧
      ∀ C : J.ConnectedComponent, Odd C.supp.ncard → 1 < C.supp.ncard →
        ¬ C.toSimpleGraph.IsBipartite := by
  classical
  let f : H →g J := ⟨e, fun h ↦ (adj _ _).mpr h⟩
  let R := J.connectedComponentMk z
  let T : Set H.ConnectedComponent := {C | ∃ a ∈ C.supp, J.Adj z (e a)}
  change T.ncard ≤ 2 at touchBound
  have inMap (C : H.ConnectedComponent) {a : A} (ha : a ∈ C.supp) :
      e a ∈ (C.map f).supp :=
    ((C.map f).mem_supp_iff _).mpr
      (congrArg (fun E : H.ConnectedComponent ↦ E.map f) ((C.mem_supp_iff a).mp ha))
  -- A component not adjacent to the new vertex is still closed under adjacency.
  have outsideClosed (C : H.ConnectedComponent) (off : C ∉ T) :
      ∀ {b c}, b ∈ e '' C.supp → J.Adj b c → c ∈ e '' C.supp := by
    rintro b c ⟨a, ha, rfl⟩ h
    rcases cover c with rfl | ⟨x, rfl⟩
    · exact (off ⟨a, ha, h.symm⟩).elim
    · exact ⟨x, C.mem_supp_of_adj_mem_supp ha ((adj a x).mp h), rfl⟩
  have outsideSupport (C : H.ConnectedComponent) (off : C ∉ T) :
      (C.map f).supp = e '' C.supp := by
    apply Set.Subset.antisymm _ (by rintro _ ⟨a, ha, rfl⟩; exact inMap C ha)
    intro b hb
    obtain ⟨a, ha⟩ := C.nonempty_supp
    obtain ⟨p⟩ := (C.map f).reachable_of_mem_supp (inMap C ha) hb
    have along {x y : B} (w : J.Walk x y) (hx : x ∈ e '' C.supp) :
        y ∈ e '' C.supp := by
      induction w with
      | nil => exact hx
      | cons h _ ih => exact ih (outsideClosed C off hx h)
    exact along p ⟨a, ha, rfl⟩
  have mapsR (C : H.ConnectedComponent) : C ∈ T ↔ C.map f = R := by
    constructor
    · rintro ⟨a, ha, edge⟩
      apply ConnectedComponent.eq_of_common_vertex (inMap C ha)
      exact (R.mem_supp_iff _).mpr (ConnectedComponent.sound edge.reachable.symm)
    · intro eq
      by_contra off
      have hz : z ∈ (C.map f).supp := (C.map f).mem_supp_iff z |>.mpr eq.symm
      rw [outsideSupport C off] at hz
      obtain ⟨a, _, ha⟩ := hz
      exact fresh a ha
  have oldInjective {C E : H.ConnectedComponent} (off : C ∉ T) (eq : C.map f = E.map f) :
      C = E := by
    obtain ⟨x, hx⟩ := E.nonempty_supp
    have h := inMap E hx
    rw [← eq, outsideSupport C off] at h
    obtain ⟨a, ha, same⟩ := h
    exact ConnectedComponent.eq_of_common_vertex (e.injective same ▸ ha) hx
  have oldFor {C : J.ConnectedComponent} (off : C ≠ R) :
      ∃ E : H.ConnectedComponent, E ∉ T ∧ E.map f = C := by
    obtain ⟨b, hb⟩ := C.nonempty_supp
    rcases cover b with rfl | ⟨a, rfl⟩
    · exact (off ((C.mem_supp_iff _).mp hb).symm).elim
    let E := H.connectedComponentMk a
    have eq : E.map f = C := (C.mem_supp_iff _).mp hb
    exact ⟨E, fun h ↦ off (eq.symm.trans ((mapsR E).mp h)), eq⟩
  have sameSize (E : H.ConnectedComponent) (off : E ∉ T) :
      (E.map f).supp.ncard = E.supp.ncard := by
    rw [outsideSupport E off, Set.ncard_image_of_injective _ e.injective]
  let X := {C : H.ConnectedComponent | Odd C.supp.ncard ∧ C ∉ T}
  let Y := {C : J.ConnectedComponent | Odd C.supp.ncard ∧ C ≠ R}
  let O := {C : H.ConnectedComponent | Odd C.supp.ncard ∧ C ∈ T}
  have outsideCount : X.ncard = Y.ncard := by
    apply Nat.card_congr
    refine Equiv.ofBijective (fun C : X ↦ (⟨C.val.map f, ?_, ?_⟩ : Y)) ⟨?_, ?_⟩
    · rw [sameSize _ C.property.2]
      exact C.property.1
    · exact fun eq ↦ C.property.2 ((mapsR _).mpr eq)
    · intro C E h
      exact Subtype.ext (oldInjective C.property.2 (congrArg Subtype.val h))
    · intro C
      obtain ⟨E, off, eq⟩ := oldFor C.property.2
      have odd := C.property.1
      rw [← eq, sameSize _ off] at odd
      exact ⟨⟨E, odd, off⟩, Subtype.ext eq⟩
  have oldCount : H.oddComponents.ncard = X.ncard + O.ncard := by
    have eq : H.oddComponents = X ∪ O := by
      ext C
      change Odd C.supp.ncard ↔ (Odd C.supp.ncard ∧ C ∉ T) ∨ (Odd C.supp.ncard ∧ C ∈ T)
      tauto
    rw [eq, Set.ncard_union_eq]
    exact Set.disjoint_left.mpr fun _ h k ↦ h.2 k.2
  have newCount : J.oddComponents.ncard = Y.ncard + (if Odd R.supp.ncard then 1 else 0) := by
    by_cases odd : Odd R.supp.ncard
    · rw [if_pos odd]
      exact (Set.ncard_diff_singleton_add_one (s := J.oddComponents) (a := R) odd).symm
    · rw [if_neg odd, add_zero]
      congr 1
      ext C
      change Odd C.supp.ncard ↔ Odd C.supp.ncard ∧ C ≠ R
      exact ⟨fun h ↦ ⟨h, fun eq ↦ odd (eq ▸ h)⟩, And.left⟩
  letI : Fintype T := Fintype.ofFinite _
  -- The merged component is the new vertex plus the disjoint union of the touched components.
  have mergedSize : R.supp.ncard = 1 + ∑ C : T, C.val.supp.ncard := by
    let g : Unit ⊕ (Σ C : T, C.val.supp) → R.supp
      | .inl _ => ⟨z, (R.mem_supp_iff z).mpr rfl⟩
      | .inr ⟨C, a⟩ => ⟨e a.val, ((mapsR C.val).mp C.property) ▸ inMap C.val a.property⟩
    have bij : Function.Bijective g := by
      constructor
      · rintro (a | ⟨C,a⟩) (b | ⟨E,b⟩) eq
        · cases a; cases b; rfl
        · exact (fresh b.val (congrArg Subtype.val eq).symm).elim
        · exact (fresh a.val (congrArg Subtype.val eq)).elim
        · have same : a.val = b.val := e.injective (congrArg Subtype.val eq)
          have ce : C = E := Subtype.ext
            (ConnectedComponent.eq_of_common_vertex (same ▸ a.property) b.property)
          subst E
          have hab : a = b := Subtype.ext same
          subst b
          rfl
      · intro b
        rcases cover b.val with hb | ⟨a, ha⟩
        · exact ⟨.inl (), Subtype.ext hb.symm⟩
        · let C := H.connectedComponentMk a
          have eq : C.map f = R := (R.mem_supp_iff (e a)).mp (ha ▸ b.property)
          exact ⟨.inr ⟨⟨C, (mapsR C).mpr eq⟩, ⟨a, (C.mem_supp_iff a).mpr rfl⟩⟩,
            Subtype.ext ha⟩
    change Nat.card ↥R.supp = _
    rw [← Nat.card_congr (Equiv.ofBijective g bij), Nat.card_sum, Nat.card_sigma]
    simp
  have parity : Odd R.supp.ncard ↔ ¬ Odd O.ncard := by
    have sumParity := Finset.odd_sum_iff_odd_card_odd
      (s := (Finset.univ : Finset T)) (f := fun C ↦ C.val.supp.ncard)
    have card : (Finset.univ.filter fun C : T ↦ Odd C.val.supp.ncard).card = O.ncard := by
      let F : Set T := {C | Odd C.val.supp.ncard}
      let equiv : F ≃ O :=
        ⟨fun C ↦ ⟨C.val.val, C.property, C.val.property⟩,
          fun C ↦ ⟨⟨C.val, C.property.2⟩, C.property.1⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      have eq : (Finset.univ.filter fun C : T ↦ Odd C.val.supp.ncard) = F.toFinset := by
        ext C
        simp [F]
      rw [eq, ← Set.ncard_eq_toFinset_card']
      exact Nat.card_congr equiv
    rw [card] at sumParity
    rw [mergedSize]
    simp only [Nat.odd_iff] at sumParity ⊢
    omega
  have atMost : O.ncard ≤ 2 :=
    (Set.ncard_le_ncard (show O ⊆ T from fun _ h ↦ h.2)).trans touchBound
  have gain : J.oddComponents.ncard + 1 = H.oddComponents.ncard := by
    -- Maximality rules out touching zero odd components; one or two both lose exactly one.
    by_cases odd : Odd R.supp.ncard
    · rw [if_pos odd] at newCount
      omega
    · rw [if_neg odd, add_zero] at newCount
      have oOdd : Odd O.ncard := by
        by_contra h
        exact odd (parity.mpr h)
      rw [Nat.odd_iff] at oOdd
      omega
  refine ⟨gain, fun C odd large ↦ ?_⟩
  have inherits (E : H.ConnectedComponent) (mapEq : E.map f = C)
      (no : ¬ E.toSimpleGraph.IsBipartite) : ¬ C.toSimpleGraph.IsBipartite := by
    rintro ⟨color⟩
    let hom : E.toSimpleGraph →g C.toSimpleGraph :=
      ⟨fun a ↦ ⟨e a.val, mapEq ▸ inMap E a.property⟩, fun h ↦ (adj _ _).mpr h⟩
    exact no ⟨color.comp hom⟩
  by_cases eq : C = R
  · subst C
    rw [if_pos odd] at newCount
    have two : O.ncard = 2 := by omega
    have allOdd : O = T := Set.eq_of_subset_of_ncard_le (fun _ h ↦ h.2) (by omega)
    have mainOdd : Odd main.supp.ncard :=
      (show main ∈ O from allOdd.symm ▸ mainTouch).1
    exact inherits main ((mapsR main).mp mainTouch) (nonbip main mainOdd mainLarge)
  · obtain ⟨E, off, hE⟩ := oldFor eq
    have size := sameSize E off
    rw [hE] at size
    exact inherits E hE (nonbip E (size ▸ odd) (size ▸ large))

/-- Restoring one vertex in a group with both a surviving port and a surviving
filler touches one or two old components, and preserves maximum deficiency and
the nonbipartiteness of all nonsingleton odd components. -/
theorem restore_one_factor_barrier_vertex [Finite V]
    (D : Set (FactorMatchingVertex G)) (best : ∀ T, tutteDeficit (factorMatchingGraph G) T ≤
      tutteDeficit (factorMatchingGraph G) D)
    (nonbip : ∀ C : ((⊤ : (factorMatchingGraph G).Subgraph).deleteVerts D).coe.ConnectedComponent,
      Odd C.supp.ncard → 1 < C.supp.ncard → ¬ C.toSimpleGraph.IsBipartite)
    (v : V) (portOpen : ∃ w : G.neighborSet v, port v w.val w.property ∉ D)
    (fillerOpen : ∃ i, filler v i ∉ D)
    (z : FactorMatchingVertex G) (hz : z ∈ D) (groupZ : group z = v) :
    let D' := D \ {z}
    let H := ((⊤ : (factorMatchingGraph G).Subgraph).deleteVerts D).coe
    let J := ((⊤ : (factorMatchingGraph G).Subgraph).deleteVerts D').coe
    let touched := {C : H.ConnectedComponent | ∃ a ∈ C.supp, (factorMatchingGraph G).Adj z a.val}
    (1 ≤ touched.ncard ∧ touched.ncard ≤ 2) ∧
      tutteDeficit (factorMatchingGraph G) D' = tutteDeficit (factorMatchingGraph G) D ∧
      ∀ C : J.ConnectedComponent, Odd C.supp.ncard → 1 < C.supp.ncard →
        ¬ C.toSimpleGraph.IsBipartite := by
  classical
  intro D' H J T
  obtain ⟨w, hw⟩ := portOpen
  obtain ⟨i, hi⟩ := fillerOpen
  let p := remaining (port v w.val w.property) hw
  let f := remaining (filler v i) hi
  let main := H.connectedComponentMk f
  have fIn : f ∈ main.supp := (main.mem_supp_iff f).mpr rfl
  have allGroup (x : Remaining G D) (hx : group x.val = v) : x ∈ main.supp :=
    (main.mem_supp_iff x).mpr (ConnectedComponent.sound (group_reach_filler v i hi w hw x hx))
  have pIn : p ∈ main.supp := allGroup p rfl
  have large : 1 < main.supp.ncard := by
    by_contra! small
    have same := (Set.ncard_le_one (Set.toFinite _)).mp small p pIn f fIn
    exact Sum.noConfusion (congrArg (fun x : Remaining G D ↦ x.val) same)
  have mainTouch : main ∈ T := by
    rcases z with ⟨u, q⟩ | ⟨u, j⟩
    · change u = v at groupZ
      subst u
      exact ⟨f, fIn, group_port_filler _ _ _ _⟩
    · change u = v at groupZ
      subst u
      exact ⟨p, pIn, (group_port_filler _ _ _ _).symm⟩
  have uniqueExternal (a b : Remaining G D)
      (ha : (K G).Adj z a.val) (hb : (K G).Adj z b.val)
      (oa : group a.val ≠ v) (ob : group b.val ≠ v) : a = b := by
    rcases z with ⟨u,q⟩ | ⟨u,k⟩ <;>
      change u = v at groupZ <;> subst u
    · rcases a with ⟨ra | ⟨u,j⟩, hA⟩
      · rcases b with ⟨rb | ⟨u,j⟩, hB⟩
        · change opposite ⟨v,q⟩ = ra at ha
          change opposite ⟨v,q⟩ = rb at hb
          exact Subtype.ext (congrArg Sum.inl (ha.symm.trans hb))
        · exact (ob (show v = u from hb).symm).elim
      · exact (oa (show v = u from ha).symm).elim
    · rcases a with ⟨⟨u,q⟩ | a, hA⟩
      · exact (oa (show u = v from ha)).elim
      · exact ha.elim
  have otherUnique {C E : H.ConnectedComponent} (hc : C ∈ T) (he : E ∈ T)
      (nc : C ≠ main) (ne : E ≠ main) : C = E := by
    obtain ⟨a, ha, ea⟩ := hc
    obtain ⟨b, hb, eb⟩ := he
    have oa : group a.val ≠ v := fun h ↦ nc (ConnectedComponent.eq_of_common_vertex ha (allGroup a h))
    have ob : group b.val ≠ v := fun h ↦ ne (ConnectedComponent.eq_of_common_vertex hb (allGroup b h))
    exact ConnectedComponent.eq_of_common_vertex ((uniqueExternal a b ea eb oa ob) ▸ ha) hb
  have touchBound : T.ncard ≤ 2 := by
    by_cases existsOther : ∃ C ∈ T, C ≠ main
    · obtain ⟨C, hc, nc⟩ := existsOther
      have sub : T ⊆ {main, C} := by
        intro E he
        by_cases e : E = main
        · simp [e]
        · have eq := otherUnique he hc e nc
          simp [eq]
      exact (Set.ncard_le_ncard sub).trans (by
        simpa only [Set.ncard_singleton] using Set.ncard_insert_le main {C})
    · have sub : T ⊆ {main} := fun C hc ↦ Set.mem_singleton_iff.mpr
        (by_contra fun ne ↦ existsOther ⟨C, hc, ne⟩)
      have h := Set.ncard_le_ncard sub
      rw [Set.ncard_singleton] at h
      omega
  have openZ : z ∉ D' := fun h ↦ h.2 rfl
  let z' := remaining z openZ
  let e : Remaining G D ↪ Remaining G D' :=
    ⟨fun a ↦ remaining a.val (fun h ↦ a.property.2 h.1),
      fun _ _ h ↦ Subtype.ext (congrArg (fun x : Remaining G D' ↦ x.val) h)⟩
  have adj (a b : Remaining G D) : J.Adj (e a) (e b) ↔ H.Adj a b :=
    ⟨fun h ↦ surviving_adj h.2.2, fun h ↦ surviving_adj h.2.2⟩
  have fresh (a : Remaining G D) : e a ≠ z' :=
    fun h ↦ a.property.2 (congrArg Subtype.val h ▸ hz)
  have cover (b : Remaining G D') : b = z' ∨ ∃ a, e a = b := by
    by_cases h : b.val ∈ D
    · exact .inl (Subtype.ext (by
        by_contra ne
        exact b.property.2 ⟨h, ne⟩))
    · exact .inr ⟨remaining b.val h, rfl⟩
  have size : D'.ncard + 1 = D.ncard := Set.ncard_diff_singleton_add_one hz
  have bound : J.oddComponents.ncard + 1 ≤ H.oddComponents.ncard := by
    have h := best D'
    change ((J.oddComponents.ncard : ℕ) : ℤ) - D'.ncard ≤
      ((H.oddComponents.ncard : ℕ) : ℤ) - D.ncard at h
    omega
  obtain ⟨oddCount, nextNonbip⟩ := add_vertex_odd_components H J e z' adj fresh cover main
    (by obtain ⟨a, ha, h⟩ := mainTouch; exact ⟨a, ha, surviving_adj h⟩)
    large (by
      have eq : {C : H.ConnectedComponent | ∃ a ∈ C.supp, J.Adj z' (e a)} = T := by
        ext C
        exact ⟨fun ⟨a, h, edge⟩ ↦ ⟨a, h, edge.2.2⟩,
          fun ⟨a, h, edge⟩ ↦ ⟨a, h, surviving_adj edge⟩⟩
      rwa [eq]) bound nonbip
  refine ⟨⟨(Set.ncard_pos (Set.toFinite T)).mpr ⟨main, mainTouch⟩, touchBound⟩, ?_, nextNonbip⟩
  change (J.oddComponents.ncard : ℤ) - D'.ncard = (H.oddComponents.ncard : ℤ) - D.ncard
  omega

/-- Iterating single-vertex restoration reaches complete groups while preserving
maximum deficiency and the nonbipartiteness of the nonsingleton odd components. -/
theorem exists_complete_factor_barrier_by_restoring [Finite V]
    (D : Set (FactorMatchingVertex G))
    (best : ∀ T, tutteDeficit (factorMatchingGraph G) T ≤ tutteDeficit (factorMatchingGraph G) D)
    (nonbip : ∀ C : ((⊤ : (factorMatchingGraph G).Subgraph).deleteVerts D).coe.ConnectedComponent,
      Odd C.supp.ncard → 1 < C.supp.ncard → ¬ C.toSimpleGraph.IsBipartite) :
    ∃ R ⊆ D, tutteDeficit (factorMatchingGraph G) R = tutteDeficit (factorMatchingGraph G) D ∧
      factorBarrierGroupsComplete G R ∧
      ∀ C : ((⊤ : (factorMatchingGraph G).Subgraph).deleteVerts R).coe.ConnectedComponent,
        Odd C.supp.ncard → 1 < C.supp.ncard → ¬ C.toSimpleGraph.IsBipartite := by
  classical
  generalize size : D.ncard = n
  induction n using Nat.strong_induction_on generalizing D with
  | h n ih =>
    by_cases complete : factorBarrierGroupsComplete G D
    · exact ⟨D, Set.Subset.rfl, rfl, complete, nonbip⟩
    unfold factorBarrierGroupsComplete at complete
    push_neg at complete
    obtain ⟨v, portOpen, fillerOpen, z, groupZ, hz⟩ := complete
    let E := D \ {z}
    have smaller : E.ncard < n := by
      have step : E.ncard + 1 = D.ncard := Set.ncard_diff_singleton_add_one hz
      omega
    obtain ⟨_, eq, nextNonbip⟩ :=
      restore_one_factor_barrier_vertex D best nonbip v portOpen fillerOpen z hz groupZ
    change tutteDeficit (factorMatchingGraph G) E = tutteDeficit (factorMatchingGraph G) D at eq
    have nextBest (T : Set (FactorMatchingVertex G)) :
        tutteDeficit (factorMatchingGraph G) T ≤ tutteDeficit (factorMatchingGraph G) E := by
      rw [eq]
      exact best T
    obtain ⟨R, sub, finalEq, finalComplete, finalNonbip⟩ :=
      ih E.ncard smaller E nextBest nextNonbip rfl
    exact ⟨R, sub.trans Set.diff_subset, finalEq.trans eq, finalComplete, finalNonbip⟩

/-- If the least path-component count is positive, the original graph has
`2*p+2` pairwise vertex-disjoint induced odd cycles with no edges between them. -/
theorem exists_separated_induced_odd_cycles_of_positive_path_count [Fintype V]
    (m : IsOrderMinimalCounterexample G) (p : ℕ)
    (least : IsLeast {k : ℕ | ∃ J : SimpleGraph V, J ≤ G ∧
      (∀ v, (J.neighborSet v).ncard ≤ 2) ∧ k = pathComponentCount J} p)
    (positive : 0 < p) :
    ∃ (base : Fin (2 * p + 2) → V) (C : (i : Fin (2 * p + 2)) → G.Walk (base i) (base i)),
      (∀ i, (C i).IsCycle ∧ Odd (C i).length ∧
        ∀ x y, x ∈ (C i).support → y ∈ (C i).support → G.Adj x y → s(x, y) ∈ (C i).edges) ∧
      ∀ i j, i ≠ j → (C i).support.Disjoint (C j).support ∧
        ∀ x ∈ (C i).support, ∀ y ∈ (C j).support, ¬ G.Adj x y := by
  obtain ⟨D, deficit, best, _, _, nonbip⟩ :=
    exists_largest_factor_tutte_barrier_with_many_odd_components m p least positive
  obtain ⟨R, _, eq, complete, finalNonbip⟩ :=
    exists_complete_factor_barrier_by_restoring D best nonbip
  exact exists_separated_induced_odd_cycles_of_complete_factor_barrier
    m p positive R (eq.trans deficit) complete finalNonbip

end Erdos64.ShortCycleReductions
