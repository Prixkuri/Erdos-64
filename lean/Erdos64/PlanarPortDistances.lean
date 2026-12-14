import Erdos64.PlanarPartnerDeletion
import Erdos64.PlanarPortCertificate
import Mathlib.Combinatorics.SimpleGraph.Metric

namespace Erdos64.PlanarSixHub

open SimpleGraph

private noncomputable def sortThree (a b c : ℕ∞) : ℕ∞ × ℕ∞ × ℕ∞ :=
  (min a (min b c), min (max a b) (max (min a b) c), max a (max b c))

/-- The three pairwise extended distances in increasing order. In particular,
the last coordinate is the maximum, and unreachable pairs contribute `⊤`. -/
noncomputable def sortedPortDistances {V : Type*} (G : SimpleGraph V)
    (a b c : V) : ℕ∞ × ℕ∞ × ℕ∞ :=
  sortThree (G.edist a b) (G.edist a c) (G.edist b c)

/-- Order the vertices by the distances opposite them. This realizes the sorted
triple without any finiteness or strictness requirement on the distances. -/
theorem sortedPortDistances_eq_opposite {V : Type*} (G : SimpleGraph V) {a b c : V}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ∃ x y z : V, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ ({x, y, z} : Set V) = {a, b, c} ∧
      sortedPortDistances G a b c = (G.edist y z, G.edist x z, G.edist x y) := by
  let A := G.edist a b
  let B := G.edist a c
  let C := G.edist b c
  change ∃ x y z : V, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ ({x, y, z} : Set V) = {a, b, c} ∧
    sortThree A B C = (G.edist y z, G.edist x z, G.edist x y)
  rcases le_total A B with hAB | hBA
  · rcases le_total B C with hBC | hCB
    · refine ⟨c, b, a, bc.symm, ac.symm, ab.symm, ?_, ?_⟩
      · ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      · rw [G.edist_comm (u := b), G.edist_comm (u := c) (v := a),
          G.edist_comm (u := c) (v := b)]
        change sortThree A B C = (A, B, C)
        simp [sortThree, min_eq_left hAB, min_eq_left hBC, max_eq_right hAB,
          max_eq_right hBC, max_eq_right (hAB.trans hBC)]
    · rcases le_total A C with hAC | hCA
      · refine ⟨c, a, b, ac.symm, bc.symm, ab, ?_, ?_⟩
        · ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        · rw [G.edist_comm (u := c) (v := b), G.edist_comm (u := c) (v := a)]
          change sortThree A B C = (A, C, B)
          simp [sortThree, min_eq_right hCB, min_eq_left hAB, min_eq_left hAC,
            max_eq_right hAB, max_eq_left hCB, max_eq_right hAC]
      · refine ⟨a, c, b, ac, ab, bc.symm, ?_, ?_⟩
        · ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        · rw [G.edist_comm (u := c) (v := b)]
          change sortThree A B C = (C, A, B)
          simp [sortThree, min_eq_right hCB, min_eq_right hCA,
            max_eq_left hCB, max_eq_left hCA, hAB]
  · rcases le_total A C with hAC | hCA
    · refine ⟨b, c, a, bc, ab.symm, ac.symm, ?_, ?_⟩
      · ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      · rw [G.edist_comm (u := c) (v := a), G.edist_comm (u := b) (v := a)]
        change sortThree A B C = (B, A, C)
        simp [sortThree, min_eq_right hBA, min_eq_left (hBA.trans hAC), max_eq_left hBA,
          max_eq_right (hBA.trans hAC), hAC]
    · rcases le_total B C with hBC | hCB
      · refine ⟨b, a, c, ab.symm, bc, ac, ?_, ?_⟩
        · ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        · rw [G.edist_comm (u := b) (v := a)]
          change sortThree A B C = (B, C, A)
          simp [sortThree, min_eq_right hBA, min_eq_left hBC, max_eq_left hBA,
            max_eq_right hBC, min_eq_right hCA, max_eq_left hCA]
      · refine ⟨a, b, c, ab, ac, bc, rfl, ?_⟩
        change sortThree A B C = (C, B, A)
        simp [sortThree, min_eq_right hBA, min_eq_right hCB, min_eq_right hCA,
          max_eq_left hBA, max_eq_left hCB]

theorem sortedPortDistances_max {V : Type*} (G : SimpleGraph V) (a b c : V) :
    (sortedPortDistances G a b c).2.2 =
      max (G.edist a b) (max (G.edist a c) (G.edist b c)) := rfl

theorem port_pairs_reachable_of_max_le {V : Type*} (G : SimpleGraph V) {a b c : V} {n : ℕ}
    (bound : (sortedPortDistances G a b c).2.2 ≤ n) :
    G.Reachable a b ∧ G.Reachable a c ∧ G.Reachable b c := by
  rw [sortedPortDistances_max] at bound
  have finite := bound.trans_lt (ENat.coe_lt_top n)
  exact ⟨reachable_of_edist_ne_top ((le_max_left _ _).trans_lt finite).ne,
    reachable_of_edist_ne_top ((le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt finite)).ne,
    reachable_of_edist_ne_top ((le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt finite)).ne⟩

private theorem sortThree_spec (a b c : ℕ∞) (ta : a ≤ b + c) (tb : b ≤ a + c)
    (tc : c ≤ a + b) :
    let d := sortThree a b c
    d.1 ≤ d.2.1 ∧ d.2.1 ≤ d.2.2 ∧ d.2.2 ≤ d.1 + d.2.1 := by
  dsimp [sortThree]
  rcases le_total a b with ab | ba
  · rcases le_total b c with bc | cb
    · simpa [min_eq_left ab, min_eq_left bc, max_eq_right ab, max_eq_right bc,
        max_eq_right (ab.trans bc)] using And.intro ab (And.intro bc tc)
    · rcases le_total a c with ac | ca
      · simpa [min_eq_left ab, min_eq_right cb, min_eq_left ac, max_eq_right ab,
          max_eq_left cb, max_eq_right ac, min_eq_right cb] using And.intro ac (And.intro cb tb)
      · simpa [min_eq_left ab, min_eq_right cb, min_eq_right ca, max_eq_right ab,
          max_eq_left cb, max_eq_left ca, min_eq_right ab, add_comm] using
          And.intro ca (And.intro ab tb)
  · rcases le_total a c with ac | ca
    · simpa [min_eq_right ba, min_eq_left (ba.trans ac), min_eq_right ba,
        max_eq_left ba, max_eq_right (ba.trans ac), min_eq_left ac, max_eq_right ac,
        add_comm] using And.intro ba (And.intro ac tc)
    · rcases le_total b c with bc | cb
      · simpa [min_eq_right ba, min_eq_left bc, max_eq_left ba, max_eq_right bc,
          min_eq_right ca, max_eq_left ca, add_comm] using And.intro bc (And.intro ca ta)
      · simpa [min_eq_right ba, min_eq_right cb, min_eq_right ca, max_eq_left ba,
          max_eq_left cb, min_eq_right ba, add_comm] using And.intro cb (And.intro ba ta)

theorem sortedPortDistances_triangle {V : Type*} (G : SimpleGraph V) (a b c : V) :
    let d := sortedPortDistances G a b c
    d.1 ≤ d.2.1 ∧ d.2.1 ≤ d.2.2 ∧ d.2.2 ≤ d.1 + d.2.1 := by
  apply sortThree_spec
  · rw [G.edist_comm (u := b) (v := c)]; exact G.edist_triangle
  · exact G.edist_triangle
  · rw [G.edist_comm (u := a) (v := b)]; exact G.edist_triangle

/-- If some port pair is unreachable, at least two port pairs are unreachable. -/
theorem sortedPortDistances_middle_eq_top {V : Type*} (G : SimpleGraph V) (a b c : V)
    (h : (sortedPortDistances G a b c).2.2 = ⊤) :
    (sortedPortDistances G a b c).2.1 = ⊤ := by
  obtain ⟨order, _, tri⟩ := sortedPortDistances_triangle G a b c
  by_contra hn
  have mid : (sortedPortDistances G a b c).2.1 < ⊤ := lt_top_iff_ne_top.mpr hn
  exact (ENat.add_lt_top.mpr ⟨order.trans_lt mid, mid⟩).not_ge (h ▸ tri)

/-- The four coordinatewise distance thresholds in the paper. -/
def DominatesPortThreshold (d : ℕ∞ × ℕ∞ × ℕ∞) : Prop :=
  (2 ≤ d.1 ∧ 5 ≤ d.2.1 ∧ 7 ≤ d.2.2) ∨
  (3 ≤ d.1 ∧ 5 ≤ d.2.1 ∧ 6 ≤ d.2.2) ∨
  (3 ≤ d.1 ∧ 4 ≤ d.2.1 ∧ 7 ≤ d.2.2) ∨
  (1 ≤ d.1 ∧ 7 ≤ d.2.1 ∧ 8 ≤ d.2.2)

/-- The weighted certificate rows add one connecting edge to each distance threshold. -/
theorem dominatesPortThreshold_iff_turnWeights (d : ℕ∞ × ℕ∞ × ℕ∞) :
    DominatesPortThreshold d ↔ ∃ r : Fin 4,
      let w := PortCertificate.turnWeights r
      (w.1 : ℕ∞) ≤ d.1 + 1 ∧ (w.2.1 : ℕ∞) ≤ d.2.1 + 1 ∧ (w.2.2 : ℕ∞) ≤ d.2.2 + 1 := by
  have addOne (n : ℕ) (x : ℕ∞) :
      ((n + 1 : ℕ) : ℕ∞) ≤ x + 1 ↔ (n : ℕ∞) ≤ x := by
    cases x with
    | top => simp
    | coe m =>
      change ((n + 1 : ℕ) : ℕ∞) ≤ ((m + 1 : ℕ) : ℕ∞) ↔ (n : ℕ∞) ≤ (m : ℕ∞)
      exact ENat.coe_le_coe.trans (Nat.add_le_add_iff_right.trans ENat.coe_le_coe.symm)
  rw [Fin.exists_fin_succ, Fin.exists_fin_succ, Fin.exists_fin_succ, Fin.exists_fin_one]
  change DominatesPortThreshold d ↔
    ((((2 + 1 : ℕ) : ℕ∞) ≤ d.1 + 1) ∧
      (((5 + 1 : ℕ) : ℕ∞) ≤ d.2.1 + 1) ∧ (((7 + 1 : ℕ) : ℕ∞) ≤ d.2.2 + 1)) ∨
    ((((3 + 1 : ℕ) : ℕ∞) ≤ d.1 + 1) ∧
      (((5 + 1 : ℕ) : ℕ∞) ≤ d.2.1 + 1) ∧ (((6 + 1 : ℕ) : ℕ∞) ≤ d.2.2 + 1)) ∨
    ((((3 + 1 : ℕ) : ℕ∞) ≤ d.1 + 1) ∧
      (((4 + 1 : ℕ) : ℕ∞) ≤ d.2.1 + 1) ∧ (((7 + 1 : ℕ) : ℕ∞) ≤ d.2.2 + 1)) ∨
    ((((1 + 1 : ℕ) : ℕ∞) ≤ d.1 + 1) ∧
      (((7 + 1 : ℕ) : ℕ∞) ≤ d.2.1 + 1) ∧ (((8 + 1 : ℕ) : ℕ∞) ≤ d.2.2 + 1))
  simp only [addOne, DominatesPortThreshold, Nat.cast_ofNat, Nat.cast_one]

private theorem orderedPort_bounds (a b c : ℕ∞) (one : 1 ≤ a) (ab : a ≤ b)
    (tri : c ≤ a + b) (avoid : ¬ DominatesPortThreshold (a, b, c)) :
    c ≤ 7 ∧ (2 ≤ a → c ≤ 6) := by
  have independent (two : 2 ≤ a) : c ≤ 6 := by
    by_contra! far
    have seven : 7 ≤ c := by
      by_contra! h
      exact far.not_ge (ENat.lt_coe_add_one_iff (n := 6).mp h)
    by_cases three : 3 ≤ a
    · have four : 4 ≤ b := by
        by_contra! h
        have small : b ≤ 3 := ENat.lt_coe_add_one_iff (n := 3).mp h
        exact far.not_ge (tri.trans (show a + b ≤ 6 by
          exact (add_le_add (ab.trans small) small).trans (by decide)))
      exact avoid (Or.inr (Or.inr (Or.inl ⟨three, four, seven⟩)))
    · have eq : a = 2 := le_antisymm (ENat.lt_coe_add_one_iff (n := 2).mp (lt_of_not_ge three)) two
      have five : 5 ≤ b := by
        by_contra! h
        have small : b ≤ 4 := ENat.lt_coe_add_one_iff (n := 4).mp h
        exact far.not_ge (tri.trans ((add_le_add eq.le small).trans (by decide)))
      exact avoid (Or.inl ⟨two, five, seven⟩)
  refine ⟨?_, independent⟩
  by_cases two : 2 ≤ a
  · exact (independent two).trans (by decide)
  have eq : a = 1 := le_antisymm (ENat.lt_coe_add_one_iff (n := 1).mp (lt_of_not_ge two)) one
  by_contra! far
  have eight : 8 ≤ c := by
    by_contra! h
    exact far.not_ge (ENat.lt_coe_add_one_iff (n := 7).mp h)
  have seven : 7 ≤ b := by
    by_contra! h
    have small : b ≤ 6 := ENat.lt_coe_add_one_iff (n := 6).mp h
    exact far.not_ge (tri.trans ((add_le_add eq.le small).trans (by decide)))
  exact avoid (Or.inr (Or.inr (Or.inr ⟨one, seven, eight⟩)))

/-- The distance-only consequence of avoiding the four vectors, valid even
for disconnected graphs. A pairwise nonadjacent triple satisfies the sharper bound. -/
theorem port_distance_bounds_of_threshold_exclusion {V : Type*} (G : SimpleGraph V)
    {a b c : V} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (avoid : ¬ DominatesPortThreshold (sortedPortDistances G a b c)) :
    (sortedPortDistances G a b c).2.2 ≤ 7 ∧
      (¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c → (sortedPortDistances G a b c).2.2 ≤ 6) := by
  obtain ⟨sorted, _, tri⟩ := sortedPortDistances_triangle G a b c
  have one {x y : V} (ne : x ≠ y) : 1 ≤ G.edist x y :=
    Order.one_le_iff_pos.mpr (G.edist_pos_of_ne ne)
  have lower : 1 ≤ (sortedPortDistances G a b c).1 :=
    le_min (one ab) (le_min (one ac) (one bc))
  have result := orderedPort_bounds _ _ _ lower sorted tri avoid
  refine ⟨result.1, fun nab nac nbc ↦ result.2 ?_⟩
  have two {x y : V} (ne : x ≠ y) (na : ¬ G.Adj x y) : 2 ≤ G.edist x y := by
    by_contra! h
    exact na (edist_eq_one_iff_adj.mp
      (le_antisymm (ENat.lt_coe_add_one_iff (n := 1).mp h) (one ne)))
  exact le_min (two ab nab) (le_min (two ac nac) (two bc nbc))

/-- The four prohibited short lengths in the six-hub theorem. -/
def HasSixHubShortCycle {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ n ∈ ({4, 8, 16, 32} : Finset ℕ), HasCycleLength G n

private theorem HasSixHubShortCycle.map {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (inj : Function.Injective f) (cyc : HasSixHubShortCycle G) :
    HasSixHubShortCycle H := by
  obtain ⟨n, hn, a, p, cycle, length⟩ := cyc
  exact ⟨n, hn, f a, p.map f, cycle.map inj, by simpa using length⟩

universe u

/-- The three-port threshold theorem used as an input in the paper: in a
plane drawing with exactly these three bivalent vertices on one face and
all other vertices cubic, dominating a threshold yields a short cycle. -/
def CofacialPortThresholdTheorem : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (E : CurveEmbedding G) (a b c : V), a ≠ b → a ≠ c → b ≠ c →
    (∀ w, G.degree w = if w = a ∨ w = b ∨ w = c then 2 else 3) →
    (∃ z ∉ E.trace, let F := connectedComponentIn E.traceᶜ z
      E.point a ∈ frontier F ∧ E.point b ∈ frontier F ∧ E.point c ∈ frontier F) →
    DominatesPortThreshold (sortedPortDistances G a b c) → HasSixHubShortCycle G

/-- Convert the three-port threshold input into a diameter bound on the same
drawn graph, without assuming that any pair of ports is already reachable. -/
theorem cofacial_port_distance_bounds (threshold : CofacialPortThresholdTheorem.{u})
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (E : CurveEmbedding G) {a b c : V} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (degrees : ∀ w, G.degree w = if w = a ∨ w = b ∨ w = c then 2 else 3)
    (face : ∃ z ∉ E.trace, let F := connectedComponentIn E.traceᶜ z
      E.point a ∈ frontier F ∧ E.point b ∈ frontier F ∧ E.point c ∈ frontier F)
    (noShort : ¬ HasSixHubShortCycle G) :
    (sortedPortDistances G a b c).2.2 ≤ 7 ∧
      (¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c → (sortedPortDistances G a b c).2.2 ≤ 6) :=
  port_distance_bounds_of_threshold_exclusion G ab ac bc
    (fun h ↦ noShort (threshold G E a b c ab ac bc degrees face h))

namespace ChartedCurveEmbedding

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The distance bounds for the first deletion family, conditional only on
the paper's three-port threshold input and the original short-cycle exclusion. -/
theorem consecutive_spoke_distance_bounds (threshold : CofacialPortThresholdTheorem.{u})
    (D : ChartedCurveEmbedding G) (x : V) (p : G.neighborSet x)
    (hub : G.degree x = 6) (cubic : ∀ w ≠ x, G.degree w = 3)
    (noShort : ¬ HasSixHubShortCycle G) :
    let q := D.rotation x p
    let r := D.rotation x q
    let H := deleteSpokes G x (D.consecutiveSpokePorts x p)
    (sortedPortDistances H p.val q.val r.val).2.2 ≤ 7 ∧
      (¬ H.Adj p.val q.val → ¬ H.Adj p.val r.val → ¬ H.Adj q.val r.val →
        (sortedPortDistances H p.val q.val r.val).2.2 ≤ 6) := by
  intro q r H
  let E := D.toCurveEmbedding.restrictEdges (G.deleteEdges_le _ : H ≤ G)
  obtain ⟨pq, pr, qr⟩ := D.consecutiveSpokePorts_distinct x p hub
  obtain ⟨_, sub, degrees⟩ := D.consecutive_spoke_deletion_degrees x p hub cubic
  let inc : H →g G := ⟨id, fun e ↦ sub e⟩
  have noShortH : ¬ HasSixHubShortCycle H :=
    fun h ↦ noShort (HasSixHubShortCycle.map inc Function.injective_id h)
  have degree (w : V) :
      H.degree w = if w = p.val ∨ w = q.val ∨ w = r.val then 2 else 3 := by
    simpa [consecutiveSpokePorts, q, r] using degrees w
  obtain ⟨z, off, boundary⟩ := D.consecutive_spoke_deletion_cofacial x p hub
  apply cofacial_port_distance_bounds threshold E pq pr qr degree _ noShortH
  exact ⟨z, off,
    boundary p.val (by simp [consecutiveSpokePorts]),
    boundary q.val (by simp [consecutiveSpokePorts, q]),
    boundary r.val (by simp [consecutiveSpokePorts, r, q])⟩

/-- In the partner deletion family the three designated ports are independent,
so their maximum extended distance is at most six. -/
theorem partner_deletion_distance_bound (threshold : CofacialPortThresholdTheorem.{u})
    (D : ChartedCurveEmbedding G) (x : V) (hub : G.degree x = 6)
    (cubic : ∀ w ≠ x, G.degree w = 3) (noShort : ¬ HasSixHubShortCycle G)
    {p q k : G.neighborSet x} (pq : G.Adj p.val q.val)
    (consecutive : D.rotation x p = q)
    (flank : k = (D.rotation x).symm p ∨ k = D.rotation x q) :
    let H := partnerDeletion G x p.val q.val k.val
    ∃ a b c : partnerSurvivors p.val q.val,
      (G.Adj p.val a.val ∧ a.val ≠ x ∧ ¬ G.Adj x a.val) ∧
      (G.Adj q.val b.val ∧ b.val ≠ x ∧ ¬ G.Adj x b.val) ∧ c.val = k.val ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ (sortedPortDistances H a b c).2.2 ≤ 6 := by
  intro H
  have noFour : ¬ HasCycleLength G 4 := fun h ↦ noShort ⟨4, by decide, h⟩
  obtain ⟨kp, kq⟩ := D.adjacent_partner_spoke_ne x hub consecutive flank
  let c : partnerSurvivors p.val q.val := ⟨k.val, mem_partnerSurvivors.mpr ⟨kp, kq⟩⟩
  obtain ⟨a, b, pa, qb, ab, ac, bc, nab, nac, nbc, degrees⟩ :=
    partner_deletion_degrees noFour p.property q.property pq k.property kp kq hub cubic
  let E := (D.toCurveEmbedding.restrictEdges
    (G.deleteEdges_le _ : deleteSpokes G x {k.val} ≤ G)).induce (partnerSurvivors p.val q.val)
  let inc : H →g G := ⟨Subtype.val, fun e ↦ ((partnerDeletion_adj G x p.val q.val k.val).mp e).1⟩
  have noShortH : ¬ HasSixHubShortCycle H :=
    fun h ↦ noShort (HasSixHubShortCycle.map inc Subtype.val_injective h)
  refine ⟨a, b, c, pa, qb, rfl, ab, ac, bc, ?_⟩
  have face := D.partner_deletion_cofacial x hub consecutive flank pa.1 qb.1
  exact (cofacial_port_distance_bounds threshold E ab ac bc degrees face noShortH).2 nab nac nbc

end ChartedCurveEmbedding

end Erdos64.PlanarSixHub
