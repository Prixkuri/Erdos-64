import Erdos64.PlanarSixHubDeletion

namespace Erdos64.PlanarSixHub

open SimpleGraph Finset HighEvenGirth

variable {V : Type*}

/-- The original vertices remaining after removing the two partners. -/
abbrev partnerSurvivors (p q : V) : Set V := ({p, q} : Set V)ᶜ

@[simp] theorem mem_partnerSurvivors {p q v : V} :
    v ∈ partnerSurvivors p q ↔ v ≠ p ∧ v ≠ q := by
  simp [partnerSurvivors]

variable [DecidableEq V]

/-- Delete the vertices `p,q` and the spoke `xk`. Since `x,k` survive in
the intended application, the spoke can be erased before taking the induced graph. -/
abbrev partnerDeletion (G : SimpleGraph V) (x p q k : V) :
    SimpleGraph (partnerSurvivors p q) :=
  (deleteSpokes G x {k}).induce (partnerSurvivors p q)

theorem partnerDeletion_adj (G : SimpleGraph V) (x p q k : V)
    {a b : partnerSurvivors p q} :
    (partnerDeletion G x p q k).Adj a b ↔
      G.Adj a.val b.val ∧ ¬ ((a.val = x ∧ b.val = k) ∨ (b.val = x ∧ a.val = k)) := by
  change (deleteSpokes G x {k}).Adj a.val b.val ↔ _
  simpa only [Finset.mem_singleton] using deleteSpokes_adj G x {k} (u := a.val) (v := b.val)

/-- On surviving endpoints, inducing first and then deleting the spoke
gives exactly the same graph. -/
theorem partnerDeletion_eq_induce_delete (G : SimpleGraph V) {x p q k : V}
    (hx : x ∈ partnerSurvivors p q) (hk : k ∈ partnerSurvivors p q) :
    partnerDeletion G x p q k =
      (G.induce (partnerSurvivors p q)).deleteEdges
        {s((⟨x, hx⟩ : partnerSurvivors p q), ⟨k, hk⟩)} := by
  let X : partnerSurvivors p q := ⟨x, hx⟩
  let K : partnerSurvivors p q := ⟨k, hk⟩
  have rhs : deleteSpokes (G.induce (partnerSurvivors p q)) X {K} =
      (G.induce (partnerSurvivors p q)).deleteEdges {s(X, K)} := by
    simp [deleteSpokes]
  rw [← rhs]
  ext a b
  rw [partnerDeletion_adj, deleteSpokes_adj]
  change _ ↔ G.Adj a.val b.val ∧ _
  simp [Subtype.ext_iff, X, K]

variable [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

private theorem degree_induce_two_add (B : SimpleGraph V) [DecidableRel B.Adj]
    {p q : V} (pq : p ≠ q) (w : partnerSurvivors p q) :
    (B.induce (partnerSurvivors p q)).degree w +
      (if B.Adj w.val p then 1 else 0) + (if B.Adj w.val q then 1 else 0) = B.degree w.val := by
  let N := B.neighborFinset w.val
  have restriction :
      ((B.induce (partnerSurvivors p q)).neighborFinset w).map
        (.subtype (· ∈ partnerSurvivors p q)) = (N.erase p).erase q := by
    rw [map_neighborFinset_induce]
    ext a
    simp [N, and_assoc, and_left_comm, and_comm]
  have degree : (B.induce (partnerSurvivors p q)).degree w = ((N.erase p).erase q).card := by
    simpa only [card_map, card_neighborFinset_eq_degree] using congrArg Finset.card restriction
  have hp : p ∈ N ↔ B.Adj w.val p := by simp [N]
  have hq : q ∈ N.erase p ↔ B.Adj w.val q := by simp [N, pq.symm]
  have eraseLoss (s : Finset V) (a : V) :
      (s.erase a).card + (if a ∈ s then 1 else 0) = s.card := by
    by_cases ha : a ∈ s
    · simpa [ha] using card_erase_add_one ha
    · simp [ha]
  have lossP := eraseLoss N p
  have lossQ := eraseLoss (N.erase p) q
  simp only [hp] at lossP
  simp only [hq] at lossQ
  rw [degree, ← B.card_neighborFinset_eq_degree]
  change _ = N.card
  omega

private theorem cubic_adjacency_iff {v a b c : V} (degree : G.degree v = 3)
    (va : G.Adj v a) (vb : G.Adj v b) (vc : G.Adj v c)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (w : V) :
    G.Adj v w ↔ w = a ∨ w = b ∨ w = c := by
  have neighbors : G.neighborFinset v = {a, b, c} := by
    symm
    apply eq_of_subset_of_card_le
    · intro u hu
      simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> simpa
    · simp [degree, ab, ac, bc, card_insert_of_notMem]
  rw [← mem_neighborFinset, neighbors]
  simp

/-- For the second deletion family, the two external neighbors and the
retained spoke end are distinct, pairwise nonadjacent, and exactly the
degree-two vertices. The degree and independence conclusions apply to any
third hub neighbor, in particular either adjacent choice of spoke. -/
theorem partner_deletion_degrees {x p q k : V}
    (noFour : ¬ HasCycleLength G 4) (xp : G.Adj x p) (xq : G.Adj x q)
    (pq : G.Adj p q) (xk : G.Adj x k) (kp : k ≠ p) (kq : k ≠ q)
    (hubDegree : G.degree x = 6) (cubic : ∀ v ≠ x, G.degree v = 3) :
    let H := partnerDeletion G x p q k
    let K : partnerSurvivors p q := ⟨k, mem_partnerSurvivors.mpr ⟨kp, kq⟩⟩
    ∃ u v : partnerSurvivors p q,
      (G.Adj p u.val ∧ u.val ≠ x ∧ ¬ G.Adj x u.val) ∧
      (G.Adj q v.val ∧ v.val ≠ x ∧ ¬ G.Adj x v.val) ∧
      u ≠ v ∧ u ≠ K ∧ v ≠ K ∧
      ¬ H.Adj u v ∧ ¬ H.Adj u K ∧ ¬ H.Adj v K ∧
      (∀ w, H.degree w = if w = u ∨ w = v ∨ w = K then 2 else 3) := by
  intro H K
  obtain ⟨u, ⟨pu, ux, xu⟩, _⟩ := existsUnique_outer_neighbor noFour xp xq pq (cubic p xp.ne.symm)
  obtain ⟨v, ⟨qv, vx, xv⟩, _⟩ :=
    existsUnique_outer_neighbor noFour xq xp pq.symm (cubic q xq.ne.symm)
  have uq : u ≠ q := fun h ↦ xu (h.symm ▸ xq)
  have vp : v ≠ p := fun h ↦ xv (h.symm ▸ xp)
  have uv : u ≠ v := outer_neighbors_ne noFour xp xq pq.ne pu qv ux
  have uk : u ≠ k := fun h ↦ xu (h.symm ▸ xk)
  have vk : v ≠ k := fun h ↦ xv (h.symm ▸ xk)
  let U : partnerSurvivors p q := ⟨u, mem_partnerSurvivors.mpr ⟨pu.ne.symm, uq⟩⟩
  let W : partnerSurvivors p q := ⟨v, mem_partnerSurvivors.mpr ⟨vp, qv.ne.symm⟩⟩
  refine ⟨U, W, ⟨pu, ux, xu⟩, ⟨qv, vx, xv⟩,
    fun eq ↦ uv (congrArg Subtype.val eq), fun eq ↦ uk (congrArg Subtype.val eq),
    fun eq ↦ vk (congrArg Subtype.val eq), ?_, ?_, ?_, ?_⟩
  · intro h
    have vu := ((partnerDeletion_adj G x p q k).mp h).1.symm
    exact uq (common_neighbor_unique_of_no_four noFour vp.symm pu vu pq qv.symm)
  · intro h
    have ku := ((partnerDeletion_adj G x p q k).mp h).1.symm
    exact ux (common_neighbor_unique_of_no_four noFour kp.symm pu ku xp.symm xk.symm)
  · intro h
    have kv := ((partnerDeletion_adj G x p q k).mp h).1.symm
    exact vx (common_neighbor_unique_of_no_four noFour kq.symm qv kv xq.symm xk.symm)
  · intro w
    let B := deleteSpokes G x {k}
    obtain ⟨wp, wq⟩ := mem_partnerSurvivors.mp w.property
    have ap : B.Adj w.val p ↔ w.val = x ∨ w.val = u := by
      rw [deleteSpokes_adj]
      have exactP := cubic_adjacency_iff (cubic p xp.ne.symm)
        xp.symm pq pu xq.ne ux.symm uq.symm w.val
      rw [G.adj_comm w.val p, exactP]
      simp [kp.symm, xp.ne.symm, wq]
    have aq : B.Adj w.val q ↔ w.val = x ∨ w.val = v := by
      rw [deleteSpokes_adj]
      have exactQ := cubic_adjacency_iff (cubic q xq.ne.symm)
        xq.symm pq.symm qv xp.ne vx.symm vp.symm w.val
      rw [G.adj_comm w.val q, exactQ]
      simp [kq.symm, xq.ne.symm, wp]
    have lossI := degree_induce_two_add B pq.ne w
    change H.degree w + (if B.Adj w.val p then 1 else 0) +
      (if B.Adj w.val q then 1 else 0) = B.degree w.val at lossI
    have lossS := degree_deleteSpokes_add x {k}
      (by intro a ha; simpa only [mem_singleton.mp ha] using xk) w.val
    change B.degree w.val + _ = G.degree w.val at lossS
    simp only [ap, aq] at lossI
    simp only [card_singleton, mem_singleton] at lossS
    have eqU : w = U ↔ w.val = u := Subtype.ext_iff
    have eqW : w = W ↔ w.val = v := Subtype.ext_iff
    have eqK : w = K ↔ w.val = k := Subtype.ext_iff
    simp only [eqU, eqW, eqK]
    by_cases wx : w.val = x
    · rw [(congrArg (fun a : V ↦ G.degree a) wx).trans hubDegree] at lossS
      simp [wx, ux.symm, vx.symm, xk.ne] at lossI lossS ⊢
      omega
    · rw [cubic w.val wx] at lossS
      by_cases wu : w.val = u
      · simp [wu, ux, uv, uk] at lossI lossS ⊢
        omega
      · by_cases wv : w.val = v
        · simp [wv, vx, uv.symm, vk] at lossI lossS ⊢
          omega
        · by_cases wk : w.val = k
          · simp [wk, xk.ne.symm, uk.symm, vk.symm] at lossI lossS ⊢
            omega
          · simp [wx, wu, wv, wk] at lossI lossS ⊢
            omega

namespace ChartedCurveEmbedding

omit [DecidableEq V] in
/-- In a six-spoke rotation, both spokes flanking a consecutive pair are
different from either member of that pair. -/
theorem adjacent_partner_spoke_ne (D : ChartedCurveEmbedding G) (x : V)
    (hubDegree : G.degree x = 6) {p q k : G.neighborSet x}
    (consecutive : D.rotation x p = q)
    (flank : k = (D.rotation x).symm p ∨ k = D.rotation x q) :
    k.val ≠ p.val ∧ k.val ≠ q.val := by
  let next := D.rotation x
  have card : Fintype.card (G.neighborSet x) = 6 :=
    (G.card_neighborSet_eq_degree x).trans hubDegree
  have period := (rotationOfAngles_period (D.rays x).distinct p).2
  change ∀ m, 0 < m → m < Fintype.card (G.neighborSet x) → (next ^ m) p ≠ p at period
  rw [card] at period
  have one : next p ≠ p := by simpa using (period 1 (by decide) (by decide))
  have two : next (next p) ≠ p := by
    simpa [pow_two, Equiv.Perm.mul_apply] using (period 2 (by decide) (by decide))
  change next p = q at consecutive
  change k = next.symm p ∨ k = next q at flank
  rcases flank with h | h
  · subst k
    constructor
    · intro eq
      exact one (by simpa using (congrArg next (Subtype.ext eq)).symm)
    · intro eq
      apply two
      rw [consecutive]
      simpa using (congrArg next (Subtype.ext eq)).symm
  · subst k
    constructor
    · intro eq
      exact two (consecutive.symm ▸ Subtype.ext eq)
    · intro eq
      exact one (consecutive.trans (next.injective ((Subtype.ext eq).trans consecutive.symm)))

open Set in
/-- The outer ends of the two deleted partners and the end of the adjacent
deleted spoke are on the boundary of one face of the retained drawing. -/
theorem partner_deletion_cofacial (D : ChartedCurveEmbedding G) (x : V)
    (hubDegree : G.degree x = 6) {p q k : G.neighborSet x}
    (consecutive : D.rotation x p = q)
    (flank : k = (D.rotation x).symm p ∨ k = D.rotation x q)
    {u v : partnerSurvivors p.val q.val} (pu : G.Adj p.val u.val) (qv : G.Adj q.val v.val) :
    let E := (D.toCurveEmbedding.restrictEdges
      (G.deleteEdges_le _ : deleteSpokes G x {k.val} ≤ G)).induce (partnerSurvivors p.val q.val)
    ∃ z ∉ E.trace,
      let F := connectedComponentIn E.traceᶜ z
      E.point u ∈ frontier F ∧ E.point v ∈ frontier F ∧ D.point k.val ∈ frontier F := by
  intro E
  let C := D.toCurveEmbedding
  let next := D.rotation x
  let S := partnerSurvivors p.val q.val
  obtain ⟨kp, kq⟩ := D.adjacent_partner_spoke_ne x hubDegree consecutive flank
  have chooseFirst : ∃ a : G.neighborSet x,
      D.consecutiveSpokePorts x a = {p.val, q.val, k.val} := by
    rcases flank with h | h
    · have step : next k = p := by rw [h]; exact next.apply_symm_apply p
      refine ⟨k, ?_⟩
      ext w
      change w ∈ ({k.val, (next k).val, (next (next k)).val} : Finset V) ↔ _
      rw [step, consecutive]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    · refine ⟨p, ?_⟩
      change ({p.val, (next p).val, (next (next p)).val} : Finset V) = _
      rw [consecutive, h]
  obtain ⟨start, portsEq⟩ := chooseFirst
  let ports := D.consecutiveSpokePorts x start
  let B := deleteSpokes G x ports
  let E₀ := C.restrictEdges (G.deleteEdges_le _ : B ≤ G)
  have traceSub : E.trace ⊆ E₀.trace := by
    rintro y (⟨a, rfl⟩ | h)
    · exact Or.inl ⟨a.val, rfl⟩
    · obtain ⟨⟨⟨a, b⟩, e⟩, h⟩ := Set.mem_iUnion.mp h
      have memPort (w : S) : w.val ∈ ports ↔ w.val = k.val := by
        obtain ⟨wp, wq⟩ := mem_partnerSurvivors.mp w.property
        change w.val ∈ D.consecutiveSpokePorts x start ↔ _
        simp [portsEq, wp, wq]
      have original := (partnerDeletion_adj G x p.val q.val k.val).mp e
      have kept : B.Adj a.val b.val := (deleteSpokes_adj G x ports).mpr
        ⟨original.1, by simpa only [memPort a, memPort b] using original.2⟩
      exact Or.inr (Set.mem_iUnion.mpr ⟨⟨(a.val, b.val), kept⟩, h⟩)
  obtain ⟨z, hz, arcs⟩ := D.consecutive_spoke_deletion_arcs x start hubDegree
  let F := connectedComponentIn E.traceᶜ z
  have bigger : connectedComponentIn E₀.traceᶜ z ⊆ F :=
    connectedComponentIn_mono z (fun _ off mem ↦ off (traceSub mem))
  have portP : p.val ∈ ports := by change p.val ∈ D.consecutiveSpokePorts x start; simp [portsEq]
  have portQ : q.val ∈ ports := by change q.val ∈ D.consecutiveSpokePorts x start; simp [portsEq]
  have portK : k.val ∈ ports := by change k.val ∈ D.consecutiveSpokePorts x start; simp [portsEq]
  have removedPoint {a : V} (out : a ∉ S) : C.point a ∉ E.trace := by
    rintro (⟨w, eq⟩ | h)
    · exact out (C.injective eq ▸ w.property)
    · obtain ⟨⟨⟨b, c⟩, e⟩, h⟩ := Set.mem_iUnion.mp h
      have old := ((partnerDeletion_adj G x p.val q.val k.val).mp e).1
      rcases (C.mem_closedArc old).mp h with eq | eq | h
      · exact out ((C.injective eq).symm ▸ b.property)
      · exact out ((C.injective eq).symm ▸ c.property)
      · exact C.avoidsVertex old a h
  have incidentOff {a b : V} (e : G.Adj a b) (out : a ∉ S) :
      C.arc e '' Ioo 0 1 ⊆ E.traceᶜ := by
    intro y hy mem
    rcases mem with ⟨w, eq⟩ | h
    · exact C.avoidsVertex e w.val (eq.symm ▸ hy)
    · obtain ⟨⟨⟨m, n⟩, f⟩, h⟩ := Set.mem_iUnion.mp h
      have old := ((partnerDeletion_adj G x p.val q.val k.val).mp f).1
      have distinct : DistinctEdges a b m.val n.val :=
        ⟨fun eq ↦ out (eq.1.symm ▸ m.property), fun eq ↦ out (eq.1.symm ▸ n.property)⟩
      exact Set.disjoint_left.mp (C.interior_disjoint_closedArc e old distinct) hy h
  have half : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := by norm_num
  have reachesDeleted {a : V} (e : G.Adj x a) (out : a ∉ S)
      (arc : C.arc e '' Ioo 0 1 ⊆ F) : C.point a ∈ F := by
    have sub : C.arc e '' Ioc 0 1 ⊆ E.traceᶜ := by
      rintro _ ⟨t, ht, rfl⟩
      rcases lt_or_eq_of_le ht.2 with lt | rfl
      · exact connectedComponentIn_subset E.traceᶜ z (arc ⟨t, ⟨ht.1, lt⟩, rfl⟩)
      · rw [C.finish]
        exact removedPoint out
    have conn : IsPreconnected (C.arc e '' Ioc 0 1) :=
      isPreconnected_Ioc.image _ ((C.continuousOn e).mono Ioc_subset_Icc_self)
    have middle := arc (⟨1 / 2, half, rfl⟩ : C.arc e (1 / 2) ∈ C.arc e '' Ioo 0 1)
    have same := connectedComponentIn_eq middle
    have cover := conn.subset_connectedComponentIn
      (show C.arc e (1 / 2) ∈ C.arc e '' Ioc 0 1 from ⟨_, ⟨half.1, half.2.le⟩, rfl⟩) sub
    rw [← same] at cover
    exact cover ⟨1, ⟨zero_lt_one, le_rfl⟩, C.finish e⟩
  have leaveDeleted {a b : V} (e : G.Adj a b) (out : a ∉ S) (atFace : C.point a ∈ F) :
      C.arc e '' Ioo 0 1 ⊆ F := by
    have sub : C.arc e '' Ico 0 1 ⊆ E.traceᶜ := by
      rintro _ ⟨t, ht, rfl⟩
      rcases eq_or_lt_of_le ht.1 with h | h
      · rw [← h, C.start]
        exact removedPoint out
      · exact incidentOff e out ⟨t, ⟨h, ht.2⟩, rfl⟩
    have conn : IsPreconnected (C.arc e '' Ico 0 1) :=
      isPreconnected_Ico.image _ ((C.continuousOn e).mono Ico_subset_Icc_self)
    have cover := conn.subset_connectedComponentIn
      (show C.point a ∈ C.arc e '' Ico 0 1 from ⟨0, ⟨le_rfl, zero_lt_one⟩, C.start e⟩) sub
    rw [← connectedComponentIn_eq atFace] at cover
    exact (Set.image_mono Set.Ioo_subset_Ico_self).trans cover
  have frontierOf {a b : V} (e : G.Adj a b) (remain : b ∈ S)
      (arc : C.arc e '' Ioo 0 1 ⊆ F) : C.point b ∈ frontier F := by
    refine ⟨closure_mono arc (C.closedArc_subset_closure_interior e
      ⟨1, ⟨zero_le_one, le_rfl⟩, C.finish e⟩), ?_⟩
    intro h
    exact (connectedComponentIn_subset E.traceᶜ z (interior_subset h))
      (Or.inl ⟨⟨b, remain⟩, rfl⟩)
  have pGone : p.val ∉ S := fun h ↦ (mem_partnerSurvivors.mp h).1 rfl
  have qGone : q.val ∉ S := fun h ↦ (mem_partnerSurvivors.mp h).2 rfl
  have pFace := reachesDeleted p.property pGone ((arcs p portP).trans bigger)
  have qFace := reachesDeleted q.property qGone ((arcs q portQ).trans bigger)
  exact ⟨z, fun h ↦ hz (traceSub h),
    frontierOf pu u.property (leaveDeleted pu pGone pFace),
    frontierOf qv v.property (leaveDeleted qv qGone qFace),
    frontierOf k.property (mem_partnerSurvivors.mpr ⟨kp, kq⟩) ((arcs k portK).trans bigger)⟩

end ChartedCurveEmbedding

end Erdos64.PlanarSixHub
