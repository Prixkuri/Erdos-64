import Erdos64.GraphReduction

namespace Erdos64.PlanarSixHub

open SimpleGraph Finset HighEvenGirth
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {x p q r z : V}

/-- Edges between the neighbors of the hub form a matching: no hub neighbor
has two distinct partners among the other hub neighbors. -/
theorem neighbor_matching (noFour : ¬ HasCycleLength G 4)
    (xp : G.Adj x p) (xq : G.Adj x q) (xr : G.Adj x r)
    (pq : G.Adj p q) (pr : G.Adj p r) : q = r :=
  common_neighbor_unique_of_no_four noFour xp.ne xq pq xr pr

private theorem existsUnique_third_neighbor [Fintype (G.neighborSet p)]
    (px : G.Adj p x) (pq : G.Adj p q) (xq : x ≠ q) (degree : G.degree p = 3) :
    ∃! z, G.Adj p z ∧ z ≠ x ∧ z ≠ q := by
  let N := G.neighborFinset p
  have hx : x ∈ N := by simpa [N] using px
  have hq : q ∈ N.erase x := by simp [N, xq.symm, pq]
  have card : ((N.erase x).erase q).card = 1 := by
    rw [card_erase_of_mem hq, card_erase_of_mem hx]
    simp [N, degree]
  obtain ⟨w, hw⟩ := card_eq_one.mp card
  have remaining (a : V) : a ∈ (N.erase x).erase q ↔ G.Adj p a ∧ a ≠ x ∧ a ≠ q := by
    simp [N, and_assoc, and_comm, and_left_comm]
  refine ⟨w, (remaining w).mp (by simp [hw]), fun a ha ↦ ?_⟩
  simpa [hw] using (remaining a).mpr ha

/-- A cubic hub neighbor paired with another hub neighbor has exactly one
remaining neighbor, and that remaining vertex is outside the hub neighborhood. -/
theorem existsUnique_outer_neighbor [Fintype (G.neighborSet p)]
    (noFour : ¬ HasCycleLength G 4) (xp : G.Adj x p) (xq : G.Adj x q)
    (pq : G.Adj p q) (degree : G.degree p = 3) :
    ∃! z, G.Adj p z ∧ z ≠ x ∧ ¬ G.Adj x z := by
  obtain ⟨w, ⟨pw, wx, wq⟩, unique⟩ := existsUnique_third_neighbor xp.symm pq xq.ne degree
  refine ⟨w, ⟨pw, wx, fun xw ↦ wq (neighbor_matching noFour xp xq xw pq pw).symm⟩, ?_⟩
  rintro a ⟨pa, ax, outside⟩
  have aq : a ≠ q := fun h ↦ outside (h.symm ▸ xq)
  exact unique a ⟨pa, ax, aq⟩

/-- Distinct hub neighbors cannot share an outer neighbor. -/
theorem outer_neighbors_ne (noFour : ¬ HasCycleLength G 4)
    (xp : G.Adj x p) (xq : G.Adj x q) (pq : p ≠ q)
    (pz : G.Adj p z) (qz : G.Adj q r) (zx : z ≠ x) : z ≠ r := by
  rintro rfl
  exact zx (common_neighbor_unique_of_no_four noFour pq pz qz xp.symm xq.symm)

/-- Vertices not on the triangle `x,p,q`. -/
def OffTriangle (x p q w : V) : Prop := w ≠ x ∧ w ≠ p ∧ w ≠ q

/-- A directed triangle is a face boundary when every turn is the immediate
successor in the vertex rotation. Either direction may trace the face. -/
def FacialTriangle (rot : ∀ v, Equiv.Perm (G.neighborSet v))
    (xp : G.Adj x p) (xq : G.Adj x q) (pq : G.Adj p q) : Prop :=
  (rot x ⟨q, xq⟩ = ⟨p, xp⟩ ∧ rot p ⟨x, xp.symm⟩ = ⟨q, pq⟩ ∧
    rot q ⟨p, pq.symm⟩ = ⟨x, xq.symm⟩) ∨
  (rot x ⟨p, xp⟩ = ⟨q, xq⟩ ∧ rot q ⟨x, xq.symm⟩ = ⟨p, pq.symm⟩ ∧
    rot p ⟨q, pq⟩ = ⟨x, xp.symm⟩)

/-- The next edge at a corner either stays on the triangle boundary or
enters the indicated side. -/
def SectorNext {v : V} (next : Equiv.Perm (G.neighborSet v))
    (incoming outgoing : G.neighborSet v) (side : V → Bool) (label : Bool) : Prop :=
  next incoming = outgoing ∨
    (OffTriangle x p q (next incoming : V) ∧ side (next incoming : V) = label)

/-- Local separation data for an embedded triangle. Edges off the triangle
stay on one side. At each directed turn the next edge either continues along
the triangle or goes into the side of that turn. This is the geometric input;
it is separate from the graph-theoretic argument using connectivity. -/
structure TriangleSides (rot : ∀ v, Equiv.Perm (G.neighborSet v))
    (xp : G.Adj x p) (xq : G.Adj x q) (pq : G.Adj p q) where
  side : V → Bool
  same_side : ∀ ⦃u v⦄, OffTriangle x p q u → OffTriangle x p q v →
    G.Adj u v → side u = side v
  left_x : SectorNext (x := x) (p := p) (q := q) (rot x) ⟨q, xq⟩ ⟨p, xp⟩ side true
  left_p : SectorNext (x := x) (p := p) (q := q) (rot p) ⟨x, xp.symm⟩ ⟨q, pq⟩ side true
  left_q : SectorNext (x := x) (p := p) (q := q) (rot q) ⟨p, pq.symm⟩ ⟨x, xq.symm⟩ side true
  right_x : SectorNext (x := x) (p := p) (q := q) (rot x) ⟨p, xp⟩ ⟨q, xq⟩ side false
  right_q : SectorNext (x := x) (p := p) (q := q) (rot q) ⟨x, xq.symm⟩ ⟨p, pq.symm⟩ side false
  right_p : SectorNext (x := x) (p := p) (q := q) (rot p) ⟨q, pq⟩ ⟨x, xp.symm⟩ side false

/-- If each side can only reach the other through the triangle, every
off-triangle vertex lies on the side of the cubic corner's third neighbor. -/
theorem exists_common_triangle_side [Fintype (G.neighborSet p)]
    (xp : G.Adj x p) (xq : G.Adj x q) (pq : G.Adj p q)
    (side : V → Bool)
    (same_side : ∀ ⦃u v⦄, OffTriangle x p q u → OffTriangle x p q v →
      G.Adj u v → side u = side v)
    (degree : G.degree p = 3) (connected : (G.induce ({x, q}ᶜ : Set V)).Connected) :
    ∃ label, ∀ w, OffTriangle x p q w → side w = label := by
  obtain ⟨z, _, unique⟩ := existsUnique_third_neighbor xp.symm pq xq.ne degree
  refine ⟨side z, fun u off ↦ ?_⟩
  have touches : ∃ w, OffTriangle x p q w ∧ side w = side u ∧ G.Adj p w := by
    by_contra noEdge
    let U : ({x, q}ᶜ : Set V) := ⟨u, by simp [off.1, off.2.2]⟩
    let P : ({x, q}ᶜ : Set V) := ⟨p, by simp [xp.ne.symm, pq.ne]⟩
    obtain ⟨walk⟩ := connected U P
    have closed {a b : ({x, q}ᶜ : Set V)}
        (edge : G.Adj a.val b.val) (ha : OffTriangle x p q a.val ∧ side a.val = side u) :
        OffTriangle x p q b.val ∧ side b.val = side u := by
      have neP : b.val ≠ p := fun eq ↦ noEdge ⟨a.val, ha.1, ha.2, eq ▸ edge.symm⟩
      have hb : b.val ≠ x ∧ b.val ≠ q := by
        simpa only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
          using b.property
      have bout : OffTriangle x p q b.val := ⟨hb.1, neP, hb.2⟩
      exact ⟨bout, (same_side ha.1 bout edge).symm.trans ha.2⟩
    have stays {a b : ({x, q}ᶜ : Set V)} (w : (G.induce ({x, q}ᶜ : Set V)).Walk a b)
        (ha : OffTriangle x p q a.val ∧ side a.val = side u) :
        OffTriangle x p q b.val ∧ side b.val = side u := by
      induction w with
      | nil => exact ha
      | cons edge _ ih => exact ih (closed edge ha)
    exact (stays walk ⟨off, rfl⟩).1.2.1 rfl
  obtain ⟨w, hw, hs, edge⟩ := touches
  rw [unique w ⟨edge, hw.1, hw.2.2⟩] at hs
  exact hs.symm

/-- With the two sides of the triangle specified, connectivity after deleting
`x,q` forces each occupied side to touch `p`. A cubic `p` has only one spare
edge, so the empty side traces a face. Three-vertex connectivity supplies
the deletion hypothesis. -/
theorem facial_triangle_of_sides [Fintype (G.neighborSet p)]
    {rot : ∀ v, Equiv.Perm (G.neighborSet v)}
    {xp : G.Adj x p} {xq : G.Adj x q} {pq : G.Adj p q}
    (sides : TriangleSides rot xp xq pq) (degree : G.degree p = 3)
    (connected : (G.induce ({x, q}ᶜ : Set V)).Connected) :
    FacialTriangle rot xp xq pq := by
  obtain ⟨occupied, all⟩ :=
    exists_common_triangle_side xp xq pq sides.side sides.same_side degree connected
  have empty (label : Bool) (different : occupied ≠ label) (w : V) :
      ¬ (OffTriangle x p q w ∧ sides.side w = label) := by
    rintro ⟨off, hw⟩
    exact different ((all w off).symm.trans hw)
  cases occupied with
  | false =>
    have noLeft := empty true Bool.false_ne_true
    exact Or.inl ⟨sides.left_x.resolve_right (noLeft _),
      sides.left_p.resolve_right (noLeft _), sides.left_q.resolve_right (noLeft _)⟩
  | true =>
    have noRight := empty false (by decide)
    exact Or.inr ⟨sides.right_x.resolve_right (noRight _),
      sides.right_q.resolve_right (noRight _), sides.right_p.resolve_right (noRight _)⟩

/-- The two spokes of a facial triangle are consecutive in the hub rotation. -/
theorem FacialTriangle.hub_consecutive {rot : ∀ v, Equiv.Perm (G.neighborSet v)}
    {xp : G.Adj x p} {xq : G.Adj x q} {pq : G.Adj p q}
    (face : FacialTriangle rot xp xq pq) :
    rot x ⟨p, xp⟩ = ⟨q, xq⟩ ∨ rot x ⟨q, xq⟩ = ⟨p, xp⟩ :=
  face.elim (fun h ↦ Or.inr h.1) (fun h ↦ Or.inl h.1)

end Erdos64.PlanarSixHub
