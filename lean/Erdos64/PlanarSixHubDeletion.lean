import Erdos64.CurvePlaneEmbedding
import Erdos64.MatchingDeletion
import Erdos64.PlanarOuterFace

namespace Erdos64.PlanarSixHub

open SimpleGraph Finset

variable {V : Type*} [DecidableEq V]

/-- Remove just the edges from `x` to `ports`, leaving the vertex set fixed. -/
abbrev deleteSpokes (G : SimpleGraph V) (x : V) (ports : Finset V) : SimpleGraph V :=
  G.deleteEdges (↑(ports.image fun w ↦ s(x, w)) : Set (Sym2 V))

theorem deleteSpokes_adj (G : SimpleGraph V) (x : V) (ports : Finset V) {u v : V} :
    (deleteSpokes G x ports).Adj u v ↔
      G.Adj u v ∧ ¬ ((u = x ∧ v ∈ ports) ∨ (v = x ∧ u ∈ ports)) := by
  have removed : s(u, v) ∈ ports.image (fun w ↦ s(x, w)) ↔
      (u = x ∧ v ∈ ports) ∨ (v = x ∧ u ∈ ports) := by
    constructor
    · rintro h
      obtain ⟨w, hw, eq⟩ := mem_image.mp h
      rcases Sym2.mk_eq_mk_iff.mp eq with h | h
      · have eq : w = v := congrArg Prod.snd h
        exact Or.inl ⟨(congrArg Prod.fst h).symm, eq ▸ hw⟩
      · have eq : w = u := congrArg Prod.snd h
        exact Or.inr ⟨(congrArg Prod.fst h).symm, eq ▸ hw⟩
    · rintro (⟨rfl, hv⟩ | ⟨rfl, hu⟩)
      · exact mem_image.mpr ⟨v, hv, rfl⟩
      · exact mem_image.mpr ⟨u, hu, Sym2.eq_swap⟩
  rw [deleteSpokes, deleteEdges_adj, mem_coe, removed]

variable [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The hub loses one edge per port; every other vertex loses just its
spoke if it is a port, and otherwise loses no edge. -/
theorem degree_deleteSpokes_add (x : V) (ports : Finset V)
    (spokes : ∀ w ∈ ports, G.Adj x w) (v : V) :
    (deleteSpokes G x ports).degree v +
      (if v = x then ports.card else if v ∈ ports then 1 else 0) = G.degree v := by
  let edge (w : V) : Sym2 V := s(x, w)
  let deleted := ports.image edge
  have injective : Function.Injective edge := by
    intro u w eq
    rcases Sym2.mk_eq_mk_iff.mp eq with h | h
    · exact congrArg Prod.snd h
    · exact (congrArg Prod.snd h).trans (congrArg Prod.fst h)
  have sub : deleted ⊆ G.edgeFinset := by
    intro e he
    obtain ⟨w, hw, rfl⟩ := mem_image.mp he
    exact G.mem_edgeFinset.mpr (spokes w hw)
  have filtered : deleted.filter (v ∈ ·) =
      (ports.filter fun w ↦ v = x ∨ v = w).image edge := by
    ext e
    constructor
    · intro he
      obtain ⟨w, hw, rfl⟩ := mem_image.mp (mem_filter.mp he).1
      exact mem_image.mpr ⟨w, mem_filter.mpr ⟨hw, Sym2.mem_iff.mp (mem_filter.mp he).2⟩, rfl⟩
    · intro he
      obtain ⟨w, hw, rfl⟩ := mem_image.mp he
      exact mem_filter.mpr ⟨mem_image.mpr ⟨w, (mem_filter.mp hw).1, rfl⟩,
        Sym2.mem_iff.mpr (mem_filter.mp hw).2⟩
  have loss := HighEvenGirth.deletion_degree_loss G deleted sub v
  change (deleteSpokes G x ports).degree v + (deleted.filter (v ∈ ·)).card = G.degree v at loss
  rw [filtered, card_image_of_injective _ injective] at loss
  by_cases hx : v = x
  · simpa [hx] using loss
  by_cases hv : v ∈ ports
  · have one : ports.filter (fun w ↦ v = x ∨ v = w) = {v} := by
      ext w
      simp only [mem_filter, mem_singleton, hx, false_or]
      exact ⟨fun h ↦ h.2.symm, fun h ↦ ⟨h.symm ▸ hv, h.symm⟩⟩
    rw [one] at loss
    simpa [hx, hv] using loss
  · have none : ports.filter (fun w ↦ v = x ∨ v = w) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro w hw
      obtain ⟨hw, eq⟩ := mem_filter.mp hw
      exact hv ((eq.resolve_left hx).symm ▸ hw)
    rw [none] at loss
    simpa [hx, hv] using loss

/-- Deleting three actual spokes makes exactly their three ends bivalent
and leaves all other vertices cubic, including the originally six-valent hub. -/
theorem three_spoke_deletion_degrees (x : V) (ports : Finset V)
    (spokes : ∀ w ∈ ports, G.Adj x w) (three : ports.card = 3)
    (hubDegree : G.degree x = 6) (otherDegrees : ∀ v ≠ x, G.degree v = 3) :
    ∀ v, (deleteSpokes G x ports).degree v = if v ∈ ports then 2 else 3 := by
  intro v
  have loss := degree_deleteSpokes_add x ports spokes v
  by_cases hx : v = x
  · subst v
    have notPort : x ∉ ports := fun hm ↦ (spokes x hm).ne rfl
    rw [if_neg notPort]
    simp [three, hubDegree] at loss
    omega
  · by_cases hv : v ∈ ports <;> simp [hx, hv, otherDegrees v hx] at loss ⊢ <;> omega

namespace ChartedCurveEmbedding

open Set in
private theorem spoke_arcs_in_face_of_sector (D : ChartedCurveEmbedding G) (x : V)
    (ports : Finset V) (spokes : ∀ v ∈ ports, G.Adj x v) (nonempty : ports.Nonempty)
    (b : ℝ × ℝ) {lo hi : ℝ} (hlo : 0 ≤ lo) (hhi : hi ≤ 2 * Real.pi)
    (sector : ∀ a : G.neighborSet x, a.val ∈ ports ↔
      let R := D.rays x
      let o := R.chart.homeo (D.point x)
      ccwDistance (rayAngle o b) (rayAngle o (R.tip a)) ∈ Ioo lo hi) :
    let H := deleteSpokes G x ports
    let E := D.toCurveEmbedding.restrictEdges (G.deleteEdges_le _ : H ≤ G)
    ∃ z ∉ E.trace, ∀ a : G.neighborSet x, a.val ∈ ports →
      D.toCurveEmbedding.arc a.property '' Ioo 0 1 ⊆ connectedComponentIn E.traceᶜ z := by
  let R := D.rays x
  let f := R.chart.homeo
  let o := f (D.point x)
  let H := deleteSpokes G x ports
  let leG : H ≤ G := G.deleteEdges_le _
  let C := D.toCurveEmbedding
  let E := C.restrictEdges leG
  let lift (a : H.neighborSet x) : G.neighborSet x := ⟨a.val, leG a.property⟩
  let R' : LocalCurveRays E x :=
    { chart := R.chart
      tip := fun a ↦ R.tip (lift a)
      away := fun a ↦ R.away (lift a)
      distinct := R.distinct.comp (fun _ _ eq ↦
        Subtype.ext (congrArg (fun a : G.neighborSet x ↦ a.val) eq))
      initial := fun a ↦ R.initial (lift a) }
  obtain ⟨U, hU, oU, trace⟩ := R'.trace_near_vertex
  obtain ⟨r, hr, ball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds oU)
  let S := raySector o b r lo hi
  let W := f.symm '' S
  have subset : W ⊆ E.traceᶜ := by
    rintro y ⟨z, hz, rfl⟩ h
    have UMem : z ∈ U :=
      ball (Metric.mem_ball.mpr ((dist_le_rayRadius o z).trans_lt hz.1.2))
    rcases trace z UMem ⟨f.symm z, h, f.apply_symm_apply z⟩ with eq | ⟨a, ha⟩
    · have zero : rayRadius o z = 0 := by rw [show z = o from eq, rayRadius_self]
      exact hz.1.1.ne' zero
    · obtain ⟨s, hs, rfl⟩ := ha
      have hs0 : 0 < s := lt_of_le_of_ne hs.1 fun eq ↦ by
        have zero : rayRadius o (linePoint o (R.tip (lift a)) s) = 0 := by
          rw [← eq]
          simpa [linePoint] using rayRadius_self o
        exact hz.1.1.ne' zero
      have angle : ccwDistance (rayAngle o b) (rayAngle o (R.tip (lift a))) ∈ Ioo lo hi := by
        have h := hz.2
        change ccwDistance (rayAngle o b) (rayAngle o (linePoint o (R.tip (lift a)) s)) ∈
          Ioo lo hi at h
        rwa [rayAngle_linePoint o (R.tip (lift a)) hs0] at h
      exact ((deleteSpokes_adj G x ports).mp a.property).2
        (Or.inl ⟨rfl, (sector (lift a)).mpr angle⟩)
  have Wconn : IsPreconnected W :=
    (isPreconnected_raySector o b hlo hhi).image _ f.symm.continuous.continuousOn
  have reaches {v : V} (hv : v ∈ ports) : ∃ t ∈ W, t ∈ C.arc (spokes v hv) '' Ioo 0 1 := by
    let a : G.neighborSet x := ⟨v, spokes v hv⟩
    obtain ⟨y, hy, angle⟩ := R.openArc_meets_raySector a b hr ((sector a).mp hv)
    exact ⟨y, ⟨f y, angle, f.symm_apply_apply y⟩, hy⟩
  obtain ⟨v₀, hv₀⟩ := nonempty
  obtain ⟨z, hz, _⟩ := reaches hv₀
  let F := connectedComponentIn E.traceᶜ z
  have inFace : W ⊆ F := Wconn.subset_connectedComponentIn hz subset
  refine ⟨z, subset hz, fun a hv ↦ ?_⟩
  let v := a.val
  have arcOff : C.arc (spokes v hv) '' Ioo 0 1 ⊆ E.traceᶜ := by
    intro y hy hTrace
    rcases hTrace with ⟨w, eq⟩ | h
    · exact C.avoidsVertex (spokes v hv) w (eq.symm ▸ hy)
    · obtain ⟨⟨⟨a, b⟩, e⟩, he⟩ := mem_iUnion.mp h
      have kept := ((deleteSpokes_adj G x ports).mp e).2
      have distinct : DistinctEdges x v a b := by
        refine ⟨?_, ?_⟩
        · rintro ⟨rfl, rfl⟩
          exact kept (Or.inl ⟨rfl, hv⟩)
        · rintro ⟨rfl, rfl⟩
          exact kept (Or.inr ⟨rfl, hv⟩)
      exact Set.disjoint_left.mp
        (C.interior_disjoint_closedArc (spokes v hv) (leG e) distinct) hy he
  obtain ⟨y, hyW, hyArc⟩ := reaches hv
  rw [connectedComponentIn_eq (inFace hyW)]
  exact (C.interior_preconnected _).subset_connectedComponentIn hyArc arcOff

/-- A spoke and its next two successors in the charted rotation at `x`. -/
noncomputable def consecutiveSpokePorts (D : ChartedCurveEmbedding G) (x : V)
    (p : G.neighborSet x) : Finset V :=
  {p.val, (D.rotation x p).val, (D.rotation x (D.rotation x p)).val}

theorem consecutiveSpokePorts_adj (D : ChartedCurveEmbedding G) (x : V)
    (p : G.neighborSet x) {w : V} (hw : w ∈ D.consecutiveSpokePorts x p) : G.Adj x w := by
  simp only [consecutiveSpokePorts, mem_insert, mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact p.property
  · exact (D.rotation x p).property
  · exact (D.rotation x (D.rotation x p)).property

/-- A block of three consecutive spokes at a six-valent vertex has three
different endpoints. -/
theorem consecutiveSpokePorts_distinct (D : ChartedCurveEmbedding G) (x : V)
    (p : G.neighborSet x) (hubDegree : G.degree x = 6) :
    let q := D.rotation x p
    let r := D.rotation x q
    p.val ≠ q.val ∧ p.val ≠ r.val ∧ q.val ≠ r.val := by
  let next := D.rotation x
  let q := next p
  let r := next q
  have card : Fintype.card (G.neighborSet x) = 6 :=
    (G.card_neighborSet_eq_degree x).trans hubDegree
  have period := (rotationOfAngles_period (D.rays x).distinct p).2
  change ∀ m, 0 < m → m < Fintype.card (G.neighborSet x) → (next ^ m) p ≠ p at period
  rw [card] at period
  have qp : q ≠ p := by simpa [q] using period 1 (by decide) (by decide)
  have rp : r ≠ p := by
    simpa [r, q, pow_two, Equiv.Perm.mul_apply] using (period 2 (by decide) (by decide))
  have rq : r ≠ q := fun eq ↦ qp (next.injective eq)
  exact ⟨fun h ↦ qp (Subtype.ext h.symm), fun h ↦ rp (Subtype.ext h.symm),
    fun h ↦ rq (Subtype.ext h.symm)⟩

/-- Degree and subgraph data for the first deletion family in §6.20.
The three chosen ends are consecutive in the actual rotation. -/
theorem consecutive_spoke_deletion_degrees (D : ChartedCurveEmbedding G) (x : V)
    (p : G.neighborSet x) (hubDegree : G.degree x = 6)
    (otherDegrees : ∀ v ≠ x, G.degree v = 3) :
    let ports := D.consecutiveSpokePorts x p
    let H := deleteSpokes G x ports
    ports.card = 3 ∧ H ≤ G ∧ ∀ v, H.degree v = if v ∈ ports then 2 else 3 := by
  let next := D.rotation x
  let q := next p
  let r := next q
  obtain ⟨pq, pr, qr⟩ := D.consecutiveSpokePorts_distinct x p hubDegree
  change p.val ≠ q.val at pq
  change p.val ≠ r.val at pr
  change q.val ≠ r.val at qr
  have portCount : (D.consecutiveSpokePorts x p).card = 3 := by
    change ({p.val, q.val, r.val} : Finset V).card = 3
    simp [pq, pr, qr, card_insert_of_notMem]
  exact ⟨portCount, G.deleteEdges_le _,
    three_spoke_deletion_degrees x _ (fun _ ↦ D.consecutiveSpokePorts_adj x p)
      portCount hubDegree otherDegrees⟩

/-- The deleted open spokes themselves lie in one complementary component
of the retained drawing. -/
theorem consecutive_spoke_deletion_arcs (D : ChartedCurveEmbedding G) (x : V)
    (p : G.neighborSet x) (hubDegree : G.degree x = 6) :
    let ports := D.consecutiveSpokePorts x p
    let H := deleteSpokes G x ports
    let E := D.toCurveEmbedding.restrictEdges (G.deleteEdges_le _ : H ≤ G)
    ∃ z ∉ E.trace, ∀ a : G.neighborSet x, a.val ∈ ports →
      D.toCurveEmbedding.arc a.property '' Set.Ioo 0 1 ⊆ connectedComponentIn E.traceᶜ z := by
  let ports := D.consecutiveSpokePorts x p
  let R := D.rays x
  let o := R.chart.homeo (D.point x)
  let key (a : G.neighborSet x) := rayAngle o (R.tip a)
  let next := D.rotation x
  let prev := next.symm p
  let last := (next ^ 4) prev
  let angle := ccwDistance (key prev) (key last)
  have card : Fintype.card (G.neighborSet x) = 6 :=
    (G.card_neighborSet_eq_degree x).trans hubDegree
  have power (k : ℕ) : (next ^ (k + 1)) prev = (next ^ k) p := by
    rw [pow_succ, Equiv.Perm.mul_apply, next.apply_symm_apply]
  have lifted (a : G.neighborSet x) : a.val ∈ ports ↔
      ∃ n, 0 < n ∧ n < 4 ∧ (next ^ n) prev = a := by
    change a.val ∈ ({p.val, (next p).val, (next (next p)).val} : Finset V) ↔ _
    simp only [mem_insert, mem_singleton, Subtype.val_inj]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨1, by decide, by decide, by simpa using power 0⟩
      · exact ⟨2, by decide, by decide, by simpa using power 1⟩
      · exact ⟨3, by decide, by decide, by simpa [pow_two, Equiv.Perm.mul_apply] using power 2⟩
    · rintro ⟨n, pos, lt, rfl⟩
      have indices : n = 1 ∨ n = 2 ∨ n = 3 := by omega
      rcases indices with rfl | rfl | rfl
      · exact Or.inl (by simpa using power 0)
      · exact Or.inr (Or.inl (by simpa using power 1))
      · exact Or.inr (Or.inr (by simpa [pow_two, Equiv.Perm.mul_apply] using power 2))
  have sector (a : G.neighborSet x) :
      a.val ∈ ports ↔ ccwDistance (key prev) (key a) ∈ Set.Ioo 0 angle := by
    rw [lifted]
    have four : 4 < Fintype.card (G.neighborSet x) := by rw [card]; decide
    exact (rotationOfAngles_sector_steps R.distinct
      (fun _ ↦ Complex.arg_mem_Ioc _) prev a four).symm
  exact spoke_arcs_in_face_of_sector D x ports (fun _ ↦ D.consecutiveSpokePorts_adj x p)
    ⟨p.val, by simp [ports, consecutiveSpokePorts]⟩ (R.tip prev) le_rfl
    (ccwDistance_rayAngle_range o (R.tip prev) (R.tip last)).2.le sector

/-- After deleting the three consecutive spokes, their endpoints all lie on
the boundary of the same complementary component of the retained drawing. -/
theorem consecutive_spoke_deletion_cofacial (D : ChartedCurveEmbedding G) (x : V)
    (p : G.neighborSet x) (hubDegree : G.degree x = 6) :
    let ports := D.consecutiveSpokePorts x p
    let H := deleteSpokes G x ports
    let E := D.toCurveEmbedding.restrictEdges (G.deleteEdges_le _ : H ≤ G)
    ∃ z ∉ E.trace, ∀ v ∈ ports, E.point v ∈ frontier (connectedComponentIn E.traceᶜ z) := by
  intro ports H E
  obtain ⟨z, off, arcs⟩ := D.consecutive_spoke_deletion_arcs x p hubDegree
  refine ⟨z, off, fun v hv ↦ ?_⟩
  let a : G.neighborSet x := ⟨v, D.consecutiveSpokePorts_adj x p hv⟩
  let C := D.toCurveEmbedding
  refine ⟨closure_mono (arcs a hv) (C.closedArc_subset_closure_interior a.property ?_), ?_⟩
  · exact ⟨1, ⟨zero_le_one, le_rfl⟩, C.finish a.property⟩
  · intro h
    exact (connectedComponentIn_subset E.traceᶜ z (interior_subset h)) (Or.inl ⟨v, rfl⟩)

/-- The three deleted spokes give pairwise disjoint access arcs from the
ports of the first deletion family, even after making their face exterior. -/
theorem consecutive_spoke_deletion_outer_access (D : ChartedCurveEmbedding G) (x : V)
    (p : G.neighborSet x) (hubDegree : G.degree x = 6) :
    let ports := D.consecutiveSpokePorts x p
    let H := deleteSpokes G x ports
    ∃ (E : CurveEmbedding H) (z : ℝ × ℝ) (R : ℝ) (arc : (↑ports : Type _) → ℝ → ℝ × ℝ),
      z ∉ E.trace ∧ 0 < R ∧
      (∀ y : ℝ × ℝ, R < ‖Complex.equivRealProdCLM.symm y‖ →
        y ∈ connectedComponentIn E.traceᶜ z) ∧
      (∀ a, ContinuousOn (arc a) (Set.Icc 0 1) ∧ Set.InjOn (arc a) (Set.Icc 0 1) ∧
        arc a 0 = E.point a.val ∧ arc a '' Set.Ioc 0 1 ⊆ connectedComponentIn E.traceᶜ z) ∧
      Pairwise (fun a b ↦ Disjoint (arc a '' Set.Icc 0 1) (arc b '' Set.Icc 0 1)) := by
  intro ports H
  let C := D.toCurveEmbedding
  let E := C.restrictEdges (G.deleteEdges_le _ : H ≤ G)
  obtain ⟨z, off, arcs⟩ := D.consecutive_spoke_deletion_arcs x p hubDegree
  let port : (↑ports : Type _) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let spoke (a : (↑ports : Type _)) : G.Adj x a.val :=
    D.consecutiveSpokePorts_adj x p a.property
  have distinct : Pairwise (fun a b : (↑ports : Type _) ↦
      DistinctEdges a.val x b.val x) := by
    intro a b ne
    exact ⟨fun h ↦ ne (Subtype.ext h.1), fun h ↦ (spoke a).ne h.1.symm⟩
  have reverseOpen (a : (↑ports : Type _)) :
      C.arc (spoke a).symm '' Set.Ioo 0 1 ⊆ connectedComponentIn E.traceᶜ z := by
    rintro _ ⟨t, ht, rfl⟩
    have ht' : 1 - t ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    apply arcs ⟨a.val, spoke a⟩ a.property
    exact ⟨1 - t, ht', by
      rw [← C.reverse (spoke a) (Set.Ioo_subset_Icc_self ht')]
      congr 1
      ring⟩
  obtain ⟨arc, access, disjoint⟩ := C.initial_edge_access port (fun _ ↦ x)
    (fun a ↦ (spoke a).symm) distinct reverseOpen
  exact E.exists_outer_face_with_access port off arc access disjoint

end ChartedCurveEmbedding
end Erdos64.PlanarSixHub
