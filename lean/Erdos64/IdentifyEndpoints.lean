import Erdos64.TwoStepExtension

namespace Erdos64.ShortCycleReductions

open SimpleGraph

universe u

variable {V W A B : Type u}

/-- The simple image of a graph under a vertex identification. -/
def identifiedGraph (H : SimpleGraph V) (f : V → W) : SimpleGraph W where
  Adj x y := x ≠ y ∧ ∃ v w, f v = x ∧ f w = y ∧ H.Adj v w
  symm := by
    rintro x y ⟨hne, v, w, hv, hw, h⟩
    exact ⟨hne.symm, w, v, hw, hv, h.symm⟩
  loopless := fun _ h => h.1 rfl

private def identifyHom (H : SimpleGraph V) (f : V → W)
    (hf : ∀ ⦃v w⦄, H.Adj v w → f v ≠ f w) : H →g identifiedGraph H f where
  toFun := f
  map_rel' := fun h => ⟨hf h, _, _, rfl, rfl, h⟩

private theorem lift_off_identification {H : SimpleGraph V} {f : V → W}
    (g : W → V) (hg : Function.RightInverse g f) (z : W)
    (hsingle : ∀ v, f v ≠ z → v = g (f v))
    {x y : W} (p : (identifiedGraph H f).Walk x y) (ha : z ∉ p.support) :
    ∃ q : H.Walk (g x) (g y), q.support.map f = p.support ∧ q.length = p.length := by
  induction p with
  | nil => exact ⟨.nil, by simp [hg _], rfl⟩
  | @cons x y w h p ih =>
    have hm : z ≠ x ∧ z ∉ p.support := by simpa only [Walk.support_cons, List.mem_cons, not_or] using ha
    obtain ⟨q, hq, hlen⟩ := ih hm.2
    have hny : y ≠ z := fun he => hm.2 (he ▸ p.start_mem_support)
    obtain ⟨_, x', y', hx, hy, hadj⟩ := h
    have hxx : x' = g x := hx ▸ hsingle x' (hx ▸ hm.1.symm)
    have hyy : y' = g y := hy ▸ hsingle y' (hy ▸ hny)
    exact ⟨.cons (hxx ▸ hyy ▸ hadj) q, by simp [hq, hg _], by simp [hlen]⟩

private theorem isCycle_of_identify_map {H : SimpleGraph V} {K : SimpleGraph W}
    (f : H →g K) {x : V} (p : H.Walk x x) (hp : (p.map f).IsCycle) : p.IsCycle := by
  cases p with
  | nil => exact (hp.not_nil (by simp)).elim
  | cons h p =>
    rw [Walk.map_cons, Walk.cons_isCycle_iff] at hp
    refine (Walk.cons_isCycle_iff _ _).mpr ⟨Walk.IsPath.of_map hp.1, ?_⟩
    intro he
    apply hp.2
    rw [Walk.edges_map]
    exact List.mem_map.mpr ⟨_, he, rfl⟩

/-- A power cycle in a simple image with precisely one double fiber lifts
either to an original cycle or to a path between the two identified vertices. -/
theorem power_path_of_identification_cycle {H : SimpleGraph V} (f : V → W) (g : W → V)
    (hg : Function.RightInverse g f) (hf : ∀ ⦃v w⦄, H.Adj v w → f v ≠ f w)
    {a b : V} (z : W)
    (hsingle : ∀ v, f v ≠ z → v = g (f v))
    (hdouble : ∀ v, f v = z → v = a ∨ v = b)
    (hH : ¬ HasPowerCycle H) (hJ : HasPowerCycle (identifiedGraph H f)) :
    ∃ (k : ℕ) (p : H.Walk a b), 2 ≤ k ∧ p.IsPath ∧ p.length = 2 ^ k := by
  classical
  let F := identifyHom H f hf
  obtain ⟨k, hk, x, c, hc, hl⟩ := hJ
  have hz : z ∈ c.support := by
    by_contra hn
    obtain ⟨q, hq, hlen⟩ := lift_off_identification g hg z hsingle c hn
    have he : (q.map F).copy (hg x) (hg x) = c := by
      apply Walk.ext_support
      simpa only [Walk.support_map, Walk.support_copy] using hq
    have hqc : (q.map F).IsCycle := (Walk.isCycle_copy _ _).mp (he ▸ hc)
    exact hH ⟨k, hk, g x, q, isCycle_of_identify_map F q hqc, hlen.trans hl⟩
  have hr := hc.rotate hz
  have hlen : (c.rotate hz).length = 2 ^ k := by
    rw [Walk.rotate, Walk.length_append, Nat.add_comm, ← Walk.length_append, Walk.take_spec, hl]
  generalize c.rotate hz = d at hr hlen
  cases d with
  | nil => exact (hr.ne_nil rfl).elim
  | cons firstEdge tail =>
    induction tail using Walk.concatRec with
    | Hnil => exact (firstEdge.ne rfl).elim
    | @Hconcat x y z p lastEdge _ =>
      have hd := (Walk.cons_isCycle_iff _ _).mp hr
      have hp := (Walk.concat_isPath_iff lastEdge).mp hd.1
      obtain ⟨q, hq, hql⟩ := lift_off_identification g hg z hsingle p hp.2
      obtain ⟨a', x', ha', hx', hax⟩ := firstEdge.2
      obtain ⟨y', b', hy', hb', hyb⟩ := lastEdge.2
      have hx : x' = g x := hx' ▸ hsingle x' (hx' ▸ firstEdge.ne.symm)
      have hy : y' = g y := hy' ▸ hsingle y' (hy' ▸ lastEdge.ne)
      let left : H.Adj a' (g x) := hx ▸ hax
      let right : H.Adj (g y) b' := hy ▸ hyb
      have hsupport : ((q.concat right).map F).support = (p.concat lastEdge).support := by
        simp only [Walk.support_map, Walk.support_concat, List.concat_eq_append, List.map_append, List.map_singleton]
        exact congrArg₂ (· ++ ·) hq (congrArg (fun t => [t]) hb')
      have htail : (q.concat right).IsPath := by
        apply Walk.IsPath.of_map (f := F)
        rw [Walk.isPath_def]
        rw [hsupport]
        exact hd.1.support_nodup
      have hlift : (Walk.cons left (q.concat right)).length = 2 ^ k := by
        simpa only [Walk.length_cons, Walk.length_concat, hql] using hlen
      have hne : a' ≠ b' := by
        intro he
        subst b'
        let w := Walk.cons left (q.concat right)
        have hw : (w.map F).copy ha' ha' = Walk.cons firstEdge (p.concat lastEdge) := by
          apply Walk.ext_support
          simp only [Walk.support_copy, Walk.support_cons]
          exact congrArg₂ List.cons ha' hsupport
        exact hH ⟨k, hk, a', w, isCycle_of_identify_map F w
          ((Walk.isCycle_copy _ _).mp (hw ▸ hr)), hlift⟩
      have hnot : a' ∉ (q.concat right).support := by
        rw [Walk.support_concat, List.concat_eq_append, List.mem_append, List.mem_singleton]
        rintro (hm | hm)
        · exact hp.2 (by
            rw [← hq]
            exact List.mem_map.mpr ⟨a', hm, ha'⟩)
        · exact hne hm
      have hw := htail.cons (h := left) hnot
      rcases hdouble _ ha' with h₁ | h₁ <;> rcases hdouble _ hb' with h₂ | h₂
      · exact (hne (h₁.trans h₂.symm)).elim
      · exact ⟨k, (Walk.cons left (q.concat right)).copy h₁ h₂, hk, by simpa using hw,
          by simpa using hlift⟩
      · exact ⟨k, (Walk.cons left (q.concat right)).reverse.copy h₂ h₁, hk,
          by simpa using hw.reverse, by simpa using hlift⟩
      · exact (hne (h₁.trans h₂.symm)).elim




private def mergeVertex {a b : A} [DecidableEq A] (hab : a ≠ b) :
    A ⊕ B → {x : A // x ≠ b} ⊕ B
  | .inl x => if hx : x = b then .inl ⟨a, hab⟩ else .inl ⟨x, hx⟩
  | .inr w => .inr w

private def unmergeVertex {b : A} : {x : A // x ≠ b} ⊕ B → A ⊕ B :=
  Sum.map Subtype.val id

private theorem mergeVertex_section {a b : A} [DecidableEq A] (hab : a ≠ b) :
    Function.RightInverse (unmergeVertex (B := B)) (mergeVertex hab) := by
  rintro (⟨x, hx⟩ | w)
  · simp [mergeVertex, unmergeVertex, hx]
  · rfl

private theorem unmergeVertex_merge {a b : A} [DecidableEq A] (hab : a ≠ b)
    {v : A ⊕ B} (hv : v ≠ Sum.inl b) : unmergeVertex (mergeVertex hab v) = v := by
  rcases v with x | w
  · have hx : x ≠ b := fun e => hv (congrArg Sum.inl e)
    simp [mergeVertex, unmergeVertex, hx]
  · rfl

private theorem mergeVertex_b {a b : A} [DecidableEq A] (hab : a ≠ b) :
    mergeVertex (B := B) hab (.inl b) = .inl ⟨a, hab⟩ := by
  simp [mergeVertex]

private theorem mergeVertex_eq {a b : A} [DecidableEq A] (hab : a ≠ b)
    {v w : A ⊕ B} (h : mergeVertex hab v = mergeVertex hab w) :
    v = w ∨ (v = .inl a ∧ w = .inl b) ∨ (v = .inl b ∧ w = .inl a) := by
  by_cases hv : v = Sum.inl b
  · by_cases hw : w = Sum.inl b
    · exact Or.inl (hv.trans hw.symm)
    · right; right
      refine ⟨hv, ?_⟩
      have he := congrArg unmergeVertex h
      rw [hv, mergeVertex_b, unmergeVertex_merge hab hw] at he
      exact he.symm
  · by_cases hw : w = Sum.inl b
    · right; left
      refine ⟨?_, hw⟩
      have he := congrArg unmergeVertex h
      rw [hw, mergeVertex_b, unmergeVertex_merge hab hv] at he
      exact he
    · left
      simpa only [unmergeVertex_merge hab hv, unmergeVertex_merge hab hw] using
        congrArg unmergeVertex h

theorem power_path_in_tight_bipartite_graph [Fintype A] [Fintype B]
    {G : SimpleGraph V} (hG : IsOrderMinimalCounterexample G)
    (H : SimpleGraph (A ⊕ B)) (a b : A) (hab : a ≠ b)
    (hH : ¬ HasPowerCycle H)
    (hleft : ∀ v w : A, ¬ H.Adj (.inl v) (.inl w))
    (hright : ∀ v w : B, ¬ H.Adj (.inr v) (.inr w))
    (hdegree : ∀ w : B, 3 ≤ Nat.card (H.neighborSet (.inr w)))
    (hcard : Nat.card A = Nat.card B + 1)
    (hsmall : Nat.card A + Nat.card B ≤ Nat.card V) :
    ∃ (k : ℕ) (p : H.Walk (.inl a) (.inl b)), 2 ≤ k ∧ p.IsPath ∧ p.length = 2 ^ k := by
  classical
  let f := mergeVertex (B := B) hab
  let T := {x : A // x ≠ b}
  let z : T := ⟨a, hab⟩
  let J := identifiedGraph H f
  letI : Fintype T := Fintype.ofFinite _
  letI : DecidableRel J.Adj := Classical.decRel _
  letI : DecidableRel H.Adj := Classical.decRel _
  have hf : ∀ ⦃v w⦄, H.Adj v w → f v ≠ f w := by
    intro v w h he
    rcases mergeVertex_eq hab he with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h.ne rfl
    · exact hleft _ _ h
    · exact hleft _ _ h
  apply power_path_of_identification_cycle f unmergeVertex (mergeVertex_section hab) hf (.inl z)
  · intro v hn
    refine (unmergeVertex_merge hab (v := v) ?_).symm
    intro hv
    subst v
    exact hn (mergeVertex_b hab)
  · intro v h
    have hb : f (.inl b) = .inl z := mergeVertex_b hab
    rcases mergeVertex_eq hab (h.trans hb.symm) with hv | ⟨hv, _⟩ | ⟨hv, _⟩
    · exact Or.inr hv
    · exact Or.inl hv
    · exact Or.inr hv
  · exact hH
  · have hcardT' : Nat.card T = Nat.card A - 1 := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have hcardT : Fintype.card T = Fintype.card B := by
      simp only [← Nat.card_eq_fintype_card]
      omega
    have hrightJ (w w' : B) : ¬ J.Adj (.inr w) (.inr w') := by
      rintro ⟨_, x, y, hx, hy, h⟩
      rcases x with x | x
      · by_cases he : x = b <;> simp [f, mergeVertex, he] at hx
      rcases y with y | y
      · by_cases he : y = b <;> simp [f, mergeVertex, he] at hy
      exact hright _ _ h
    have hc (w : B) : 3 ≤ H.degree (.inr w) := by
      simpa only [Nat.card_eq_fintype_card, card_neighborSet_eq_degree] using hdegree w
    have image_card_le_degree (w : B) (S : Finset (A ⊕ B))
        (hs : S ⊆ H.neighborFinset (.inr w)) (hinj : Set.InjOn f S) :
        S.card ≤ J.degree (.inr w) := by
      have hsub : S.image f ⊆ J.neighborFinset (.inr w) := by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        exact (mem_neighborFinset _ _ _).mpr ((identifyHom H f hf).map_adj
          ((mem_neighborFinset _ _ _).mp (hs hx)))
      have hle := Finset.card_le_card hsub
      rwa [Finset.card_image_of_injOn hinj, card_neighborFinset_eq_degree] at hle
    have hb (w : B) : H.degree (.inr w) - 1 ≤ J.degree (.inr w) := by
      let S := (H.neighborFinset (.inr w)).erase (.inl b)
      have hinj : Set.InjOn f S := by
        intro x hx y hy he
        rcases mergeVertex_eq hab he with he | ⟨_, rfl⟩ | ⟨rfl, _⟩
        · exact he
        · exact ((Finset.mem_erase.mp hy).1 rfl).elim
        · exact ((Finset.mem_erase.mp hx).1 rfl).elim
      rw [← card_neighborFinset_eq_degree]
      exact Finset.pred_card_le_card_erase.trans
        (image_card_le_degree w S (Finset.erase_subset _ _) hinj)
    have hthree (w : B) (hn : ¬ (H.Adj (.inl a) (.inr w) ∧ H.Adj (.inl b) (.inr w))) :
        3 ≤ J.degree (.inr w) := by
      let S := H.neighborFinset (.inr w)
      have hinj : Set.InjOn f S := by
        intro x hx y hy he
        rcases mergeVertex_eq hab he with he | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact he
        · exact (hn ⟨((mem_neighborFinset _ _ _).mp hx).symm, ((mem_neighborFinset _ _ _).mp hy).symm⟩).elim
        · exact (hn ⟨((mem_neighborFinset _ _ _).mp hy).symm, ((mem_neighborFinset _ _ _).mp hx).symm⟩).elim
      have hle := image_card_le_degree w S (fun _ h => h) hinj
      rw [card_neighborFinset_eq_degree] at hle
      exact (hc w).trans hle
    have hfour : ¬ HasCycleLength H 4 := by
      rintro ⟨v, p, hp, hl⟩
      exact hH ⟨2, by decide, v, p, hp, hl⟩
    have hdef : (Finset.univ.filter (fun w : B => J.degree (.inr w) = 2)).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro w hw w' hw'
      have hcommon (w : B) (h : J.degree (.inr w) = 2) :
          H.Adj (.inl a) (.inr w) ∧ H.Adj (.inl b) (.inr w) := by
        by_contra hn
        have := hthree w hn
        omega
      obtain ⟨hw₁, hw₂⟩ := hcommon w (Finset.mem_filter.mp hw).2
      obtain ⟨hw'₁, hw'₂⟩ := hcommon w' (Finset.mem_filter.mp hw').2
      exact Sum.inr.inj (Erdos64.HighEvenGirth.common_neighbor_unique_of_no_four hfour
        (fun e => hab (Sum.inl.inj e)) hw₁ hw₂ hw'₁ hw'₂)
    exact powerCycle_of_balanced_midpoint_degrees hG J z hrightJ
      (fun w => by have := hb w; have := hc w; omega) hdef hcardT (by rw [hcardT']; omega)

/-- The endpoint-identification half of §6.10 for a tight independent set. -/
theorem power_path_in_tight_independent_incidence [Fintype V]
    {G : SimpleGraph V} (hG : IsOrderMinimalCounterexample G)
    {I : Set V} (hI : G.IsIndepSet I)
    (hcard : (⋃ v ∈ I, G.neighborSet v).ncard = I.ncard + 1)
    (a b : (⋃ v ∈ I, G.neighborSet v : Set V)) (hab : a ≠ b) :
    ∃ (k : ℕ) (p : (independentIncidence G I (⋃ v ∈ I, G.neighborSet v)).Walk
        (.inl a) (.inl b)), 2 ≤ k ∧ p.IsPath ∧ p.length = 2 ^ k := by
  classical
  let R : Set V := ⋃ v ∈ I, G.neighborSet v
  letI : Fintype R := Fintype.ofFinite _
  letI : Fintype I := Fintype.ofFinite _
  obtain ⟨hH, hdegree, hcard', _, hsize⟩ := tight_independent_incidence_data hG hI hcard a b hab
  exact power_path_in_tight_bipartite_graph hG (independentIncidence G I R) a b hab hH
    (fun _ _ hv => hv) (fun _ _ hv => hv) hdegree hcard' hsize

/-- Both simple paths of §6.10 have the prescribed endpoints in the same incidence graph. -/
theorem dyadic_paths_in_tight_independent_incidence [Fintype V]
    {G : SimpleGraph V} (hG : IsOrderMinimalCounterexample G)
    {I : Set V} (hI : G.IsIndepSet I)
    (hcard : (⋃ v ∈ I, G.neighborSet v).ncard = I.ncard + 1)
    (a b : (⋃ v ∈ I, G.neighborSet v : Set V)) (hab : a ≠ b) :
    let H := independentIncidence G I (⋃ v ∈ I, G.neighborSet v)
    ∃ (j k : ℕ) (p q : H.Walk (.inl a) (.inl b)), 2 ≤ j ∧ 2 ≤ k ∧
      p.IsPath ∧ q.IsPath ∧ p.length = 2 ^ j ∧ q.length + 2 = 2 ^ k := by
  obtain ⟨j, p, hj, hp, hpl⟩ := power_path_in_tight_independent_incidence hG hI hcard a b hab
  obtain ⟨k, q, hk, hq, hql⟩ := nearDyadic_path_in_tight_independent_incidence hG hI hcard a b hab
  exact ⟨j, k, p, q, hj, hk, hp, hq, hpl, hql⟩

/-- Every specified edge between two vertices of the tight neighborhood lies on
cycles with lengths one above and one below the respective powers of two. -/
theorem odd_cycles_through_edge_of_tight_independent_incidence [Fintype V]
    {G : SimpleGraph V} (hG : IsOrderMinimalCounterexample G)
    {I : Set V} (hI : G.IsIndepSet I)
    (hcard : (⋃ v ∈ I, G.neighborSet v).ncard = I.ncard + 1)
    (a b : (⋃ v ∈ I, G.neighborSet v : Set V)) (hab : G.Adj a.val b.val) :
    ∃ (j k : ℕ) (c d : G.Walk a.val a.val), 2 ≤ j ∧ 2 ≤ k ∧ c.IsCycle ∧ d.IsCycle ∧
      s(a.val, b.val) ∈ c.edges ∧ s(a.val, b.val) ∈ d.edges ∧
      c.length = 2 ^ j + 1 ∧ d.length = 2 ^ k - 1 := by
  let R : Set V := ⋃ v ∈ I, G.neighborSet v
  let H := independentIncidence G I R
  let f : H →g G := independentIncidenceHom G I R
  have hf : Function.Injective f := independentIncidenceHom_injective hI
  obtain ⟨j, k, p, q, hj, hk, hp, hq, hpl, hql⟩ :=
    dyadic_paths_in_tight_independent_incidence hG hI hcard a b
      (fun he => hab.ne (congrArg Subtype.val he))
  have hedge (w : H.Walk (.inl b) (.inl a)) :
      s(a.val, b.val) ∉ (w.map f).edges := by
    rw [Walk.edges_map, List.mem_map]
    rintro ⟨e, hm, he⟩
    induction e using Sym2.ind with
    | h x y =>
      change s(f x, f y) = s(f (.inl a), f (.inl b)) at he
      have ha := w.adj_of_mem_edges hm
      rw [Sym2.eq_iff] at he
      rcases he with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> rw [hf hx, hf hy] at ha <;> exact ha
  let c := Walk.cons hab (p.reverse.map f)
  let d := Walk.cons hab (q.reverse.map f)
  have hc : c.IsCycle := (Walk.cons_isCycle_iff _ _).mpr
    ⟨Walk.map_isPath_of_injective hf hp.reverse, hedge p.reverse⟩
  have hd : d.IsCycle := (Walk.cons_isCycle_iff _ _).mpr
    ⟨Walk.map_isPath_of_injective hf hq.reverse, hedge q.reverse⟩
  refine ⟨j, k, c, d, hj, hk, hc, hd, by simp [c], by simp [d], by simp [c, hpl], ?_⟩
  simp only [d, Walk.length_cons, Walk.length_map, Walk.length_reverse]
  omega

end Erdos64.ShortCycleReductions
