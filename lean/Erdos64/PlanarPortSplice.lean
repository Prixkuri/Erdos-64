import Erdos64.PlanarPortDistances

namespace Erdos64.PlanarSixHub.PortCertificate

open SimpleGraph

abbrev BaseVertex := Fin 720

/-- The directed base edges, forgetting their weights. -/
def BaseAdj (r : Fin 4) (i j : BaseVertex) : Prop :=
  ∃ w, (j.val, w) ∈ baseArcs r i

/-- The port used towards each neighbour and the doubled half-edge charge at
that end of the wire. The distance bound is local to a pair of ports. -/
structure Wiring {V : Type*} (G : SimpleGraph V) (r : Fin 4) where
  port : BaseVertex → BaseVertex → V
  half : BaseVertex → BaseVertex → ℕ
  symm : ∀ {i j}, BaseAdj r i j → BaseAdj r j i
  weight_mem : ∀ {i j}, BaseAdj r i j → (j.val, half i j + half j i) ∈ baseArcs r i
  turn_bound : ∀ {i j k}, BaseAdj r i j → BaseAdj r i k → j ≠ k →
    ((half i j + half i k : ℕ) : ℕ∞) ≤ 2 * (G.edist (port i j) (port i k) + 1)

namespace Wiring

variable {V : Type*} {G : SimpleGraph V} {r : Fin 4} (W : Wiring G r)

/-- The graph of copies of `G`, with one wire for each adjacent pair of base vertices. -/
def splice : SimpleGraph (BaseVertex × V) where
  Adj a b := (a.1 = b.1 ∧ G.Adj a.2 b.2) ∨
    (a.1 ≠ b.1 ∧ BaseAdj r a.1 b.1 ∧ a.2 = W.port a.1 b.1 ∧ b.2 = W.port b.1 a.1)
  symm := by
    intro a b h
    rcases h with ⟨e, h⟩ | ⟨ne, h, ha, hb⟩
    · exact Or.inl ⟨e.symm, h.symm⟩
    · exact Or.inr ⟨ne.symm, W.symm h, hb, ha⟩
  loopless := by
    intro a h
    rcases h with ⟨_, h⟩ | ⟨ne, _⟩
    · exact G.irrefl h
    · exact ne rfl

/-- The unordered endpoints of the wire between two base vertices. -/
def wire (i j : BaseVertex) : Sym2 (BaseVertex × V) :=
  s((i, W.port i j), (j, W.port j i))

private theorem wire_swap (i j : BaseVertex) : W.wire i j = W.wire j i := Sym2.eq_swap

/-- Include the original graph into the copy at base vertex `i`. -/
def copyHom (i : BaseVertex) : G →g W.splice :=
  ⟨fun x ↦ (i, x), fun h ↦ Or.inl ⟨rfl, h⟩⟩

/-- Split at the first edge crossing between copies, or recover a walk entirely
inside the starting copy. The equality retains both the length and edge list. -/
private theorem splitWalk {a b : BaseVertex × V} (p : W.splice.Walk a b) :
    (∃ e : a.1 = b.1, (∀ i j, i ≠ j → W.wire i j ∉ p.edges) ∧
      ∃ q : G.Walk a.2 b.2, (q.map (W.copyHom a.1)).copy rfl (Prod.ext e rfl) = p) ∨
    ∃ (j : BaseVertex) (h : W.splice.Adj (a.1, W.port a.1 j) (j, W.port j a.1))
      (pre : W.splice.Walk a (a.1, W.port a.1 j))
      (inside : G.Walk a.2 (W.port a.1 j)) (tail : W.splice.Walk (j, W.port j a.1) b),
      a.1 ≠ j ∧ BaseAdj r a.1 j ∧ inside.length = pre.length ∧
      p = pre.append (.cons h tail) := by
  induction p with
  | nil => exact Or.inl ⟨rfl, by simp [Walk.edges], .nil, rfl⟩
  | @cons a b c h tail ih =>
    obtain ⟨i, x⟩ := a
    obtain ⟨j, y⟩ := b
    rcases h with ⟨e, inner⟩ | ⟨ne, connector, hx, hy⟩
    · change i = j at e
      subst j
      rcases ih with ⟨e, noWire, q, hq⟩ |
        ⟨j, link, pre, inside, rest, ne, connector, len, eq⟩
      · refine Or.inl ⟨e, ?_, .cons inner q, ?_⟩
        · intro a b ab he
          rw [Walk.edges_cons, List.mem_cons] at he
          rcases he with head | ht
          · rcases Sym2.eq_iff.mp head with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
              exact ab ((congrArg Prod.fst ha).trans (congrArg Prod.fst hb).symm)
          · exact noWire a b ab ht
        · rw [Walk.map_cons, Walk.copy_cons, hq]
      · have same : W.splice.Adj (i, x) (i, y) := Or.inl ⟨rfl, inner⟩
        refine Or.inr ⟨j, link, .cons same pre, .cons inner inside, rest,
          ne, connector, by simp only [Walk.length_cons, len], ?_⟩
        simp only [eq, Walk.cons_append]
    · change x = W.port i j at hx
      change y = W.port j i at hy
      subst x
      subst y
      exact Or.inr ⟨j, Or.inr ⟨ne, connector, rfl, rfl⟩, .nil, .nil, tail,
        ne, connector, rfl, rfl⟩

/-- The projected walk remembers the preceding copy, so it cannot immediately
return there. Intermediate visits to the eventual endpoint are allowed here. -/
private inductive Projection (r : Fin 4) (root : BaseVertex) :
    BaseVertex → BaseVertex → ℕ → Prop
  | stop (prev) : Projection r root prev root 0
  | step {prev i j : BaseVertex} {w cost} (edge : (j.val, w) ∈ baseArcs r i)
      (forward : j ≠ prev) (tail : Projection r root i j cost) :
      Projection r root prev i (w + cost)

private theorem Projection.firstReturn {root prev i : BaseVertex} {cost : ℕ}
    (p : Projection r root prev i cost) (different : i ≠ root) :
    ∃ steps used, ReturnRoute (baseArcs r) root prev i steps used ∧ used ≤ cost := by
  induction p with
  | stop => exact (different rfl).elim
  | @step prev i j w cost edge forward tail ih =>
    by_cases hj : j = root
    · subst j
      exact ⟨1, w, .last edge (fun h ↦ forward (Fin.ext h)), by omega⟩
    · obtain ⟨steps, used, closed, bound⟩ := ih hj
      exact ⟨steps + 1, w + used,
        .more edge (fun h ↦ forward (Fin.ext h)) (fun h ↦ hj (Fin.ext h)) closed, by omega⟩

private theorem turn_length {i j k : BaseVertex} (hj : BaseAdj r i j) (hk : BaseAdj r i k)
    (ne : j ≠ k) (p : G.Walk (W.port i j) (W.port i k)) :
    W.half i j + W.half i k ≤ 2 * (p.length + 1) := by
  exact ENat.coe_le_coe.mp ((W.turn_bound hj hk ne).trans (by
    exact_mod_cast mul_le_mul_left' (add_le_add_right p.edist_le 1) (2 : ℕ∞)))

private theorem projectTail {root first prev i : BaseVertex}
    (initial : BaseAdj r root first) (incoming : BaseAdj r i prev)
    (p : W.splice.Walk (i, W.port i prev) (root, W.port root first)) (trail : p.IsTrail)
    (fresh : W.wire prev i ∉ p.edges) (firstFresh : W.wire root first ∉ p.edges)
    (endTurn : i = root → prev ≠ first) :
    ∃ cost, Projection r root prev i cost ∧
      cost + W.half i prev + W.half root first ≤ 2 * (p.length + 1) := by
  rcases W.splitWalk p with ⟨eq, _, inside, lifted⟩ |
    ⟨j, link, pre, inside, rest, ne, connector, len, eq⟩
  · change i = root at eq
    subst i
    refine ⟨0, .stop prev, ?_⟩
    have len : inside.length = p.length := by
      rw [← lifted, Walk.length_copy, Walk.length_map]
    simpa only [zero_add, len] using W.turn_length incoming initial (endTurn rfl) inside
  · have edges : p.edges = pre.edges ++ W.wire i j :: rest.edges := by
      simp only [eq, Walk.edges_append, Walk.edges_cons, wire]
    have crossing : W.wire i j ∈ p.edges := by simp [edges]
    have forward : j ≠ prev := by
      intro h
      subst prev
      exact fresh (W.wire_swap i j ▸ crossing)
    have lastTurn : j = root → i ≠ first := by
      intro h1 h2
      subst j
      subst i
      exact firstFresh (W.wire_swap _ _ ▸ crossing)
    have trail' : (Walk.cons link rest).IsTrail := (eq ▸ trail).of_append_right
    have wireFresh : W.wire i j ∉ rest.edges := (Walk.cons_isTrail_iff _ _).mp trail' |>.2
    have fresh' : W.wire root first ∉ rest.edges := by
      intro he
      exact firstFresh (by simp [edges, he])
    have length : p.length = pre.length + (rest.length + 1) := by
      simp only [eq, Walk.length_append, Walk.length_cons]
    obtain ⟨cost, tail, bound⟩ :=
      projectTail initial (W.symm connector) rest trail'.of_cons wireFresh fresh' lastTurn
    change cost + W.half j i + W.half root first ≤ 2 * (rest.length + 1) at bound
    have turn := W.turn_length incoming connector forward.symm inside
    exact ⟨(W.half i j + W.half j i) + cost,
      .step (W.weight_mem connector) forward tail, by omega⟩
termination_by p.length
decreasing_by omega

/-- An actual simple cycle using a wire gives a first-return route in the
checked base table, of doubled weight at most twice the original cycle length. -/
theorem cycle_project {a : BaseVertex × V} (p : W.splice.Walk a a) (hp : p.IsCycle)
    (crosses : ∃ i j, i ≠ j ∧ W.wire i j ∈ p.edges) :
    ∃ (root first : BaseVertex) (weight steps cost : ℕ),
      (first.val, weight) ∈ baseArcs r root ∧
      ReturnRoute (baseArcs r) root root first steps cost ∧ weight + cost ≤ 2 * p.length := by
  obtain ⟨start, x⟩ := a
  rcases W.splitWalk p with ⟨_, noWire, _⟩ |
    ⟨first, link, pre, inside, tail, different, connector, len, eq⟩
  · obtain ⟨i, j, ne, edge⟩ := crosses
    exact (noWire i j ne edge).elim
  · let rest := tail.append pre
    have rotTrail : ((Walk.cons link tail).append pre).IsTrail := by
      rw [Walk.isTrail_def, Walk.edges_append, List.nodup_append_comm, ← Walk.edges_append, ← eq]
      exact hp.isTrail.edges_nodup
    have consTrail : (Walk.cons link rest).IsTrail := by
      simpa only [Walk.cons_append] using rotTrail
    have fresh : W.wire start first ∉ rest.edges :=
      (Walk.cons_isTrail_iff _ _).mp consTrail |>.2
    obtain ⟨total, proj, bound⟩ := W.projectTail connector (W.symm connector) rest
      consTrail.of_cons fresh fresh (fun h ↦ (different h.symm).elim)
    change total + W.half first start + W.half start first ≤ 2 * (rest.length + 1) at bound
    obtain ⟨steps, cost, closed, lower⟩ := proj.firstReturn different.symm
    have length : p.length = rest.length + 1 := by
      simp only [eq, Walk.length_append, Walk.length_cons, rest]
      omega
    exact ⟨start, first, _, steps, cost, W.weight_mem connector, closed, by omega⟩

/-- Every simple cycle of the splice using a wire has length at least 33. -/
theorem cycle_length_of_wire {a : BaseVertex × V} (p : W.splice.Walk a a) (hp : p.IsCycle)
    (crosses : ∃ i j, i ≠ j ∧ W.wire i j ∈ p.edges) : 33 ≤ p.length := by
  obtain ⟨root, first, weight, steps, cost, edge, route, bound⟩ := W.cycle_project p hp crosses
  have := baseArcs_return_lower_bound r root.isLt edge route
  omega

/-- A simple cycle avoiding the wires is exactly the image of an equal-length
simple cycle in the original graph, in the copy containing its start. -/
theorem cycle_of_no_wire {a : BaseVertex × V} (p : W.splice.Walk a a) (hp : p.IsCycle)
    (noWire : ¬ ∃ i j, i ≠ j ∧ W.wire i j ∈ p.edges) :
    ∃ q : G.Walk a.2 a.2, q.IsCycle ∧ q.length = p.length ∧
      q.map (W.copyHom a.1) = p ∧ (∀ v ∈ p.support, v.1 = a.1) := by
  rcases W.splitWalk p with ⟨_, _, q, lifted⟩ |
    ⟨j, link, pre, inside, tail, different, connector, len, eq⟩
  · have same : q.map (W.copyHom a.1) = p := by
      simpa only [Walk.copy_rfl_rfl] using lifted
    have inj : Function.Injective (W.copyHom a.1) := fun _ _ h ↦ congrArg Prod.snd h
    have cycle : (q.map (W.copyHom a.1)).IsCycle := same.symm ▸ hp
    refine ⟨q, (Walk.map_isCycle_iff_of_injective inj).mp cycle, ?_, same, ?_⟩
    · rw [← same, Walk.length_map]
    · rw [← same, Walk.support_map]
      intro v hv
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hv
      rfl
  · exact (noWire ⟨a.1, j, different, by
      simp [eq, Walk.edges_append, Walk.edges_cons, wire]⟩).elim

/-- The specified short cycle lengths descend from the splice to the original
graph, since any cycle using a wire has length at least 33. -/
theorem shortCycle_of_splice (short : HasSixHubShortCycle W.splice) : HasSixHubShortCycle G := by
  obtain ⟨n, hn, a, p, cycle, length⟩ := short
  have small : n ≤ 32 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with h | h | h | h <;> omega
  have noWire : ¬ ∃ i j, i ≠ j ∧ W.wire i j ∈ p.edges := by
    intro crosses
    have long := W.cycle_length_of_wire p cycle crosses
    omega
  obtain ⟨q, hq, len, _, _⟩ := W.cycle_of_no_wire p cycle noWire
  exact ⟨n, hn, a.2, q, hq, len.trans length⟩

private theorem arc_has_slot {i j : BaseVertex} (h : BaseAdj r i j) :
    ∃ s : Fin 3, ((baseArcs r i)[s.val]!).1 = j.val := by
  obtain ⟨w, mem⟩ := h
  obtain ⟨s, hs, entry⟩ := List.getElem_of_mem mem
  refine ⟨⟨s, (baseArcs_slots r i.isLt).1 ▸ hs⟩, ?_⟩
  rw [getElem!_pos (baseArcs r i) s hs, entry]

private noncomputable def arcSlot (i j : BaseVertex) : Fin 3 := by
  classical
  exact if h : BaseAdj r i j then (arc_has_slot h).choose else 0

private theorem arcSlot_dest {i j : BaseVertex} (h : BaseAdj r i j) :
    ((baseArcs r i)[(arcSlot (r := r) i j).val]!).1 = j.val := by
  rw [arcSlot, dif_pos h]
  exact (arc_has_slot h).choose_spec

private theorem arcSlot_unique {i j : BaseVertex} (h : BaseAdj r i j) (s : Fin 3)
    (dest : ((baseArcs r i)[s.val]!).1 = j.val) : arcSlot (r := r) i j = s := by
  let t := arcSlot (r := r) i j
  have ht : t.val < (baseArcs r i).length := by rw [(baseArcs_slots r i.isLt).1]; exact t.isLt
  have hs : s.val < (baseArcs r i).length := by rw [(baseArcs_slots r i.isLt).1]; exact s.isLt
  have hd := (arcSlot_dest h).trans dest.symm
  change ((baseArcs r i)[t.val]!).1 = ((baseArcs r i)[s.val]!).1 at hd
  rw [getElem!_pos (baseArcs r i) t.val ht, getElem!_pos (baseArcs r i) s.val hs] at hd
  let ds := (baseArcs r i).map Prod.fst
  have ht' : t.val < ds.length := by simpa only [ds, List.length_map] using ht
  have hs' : s.val < ds.length := by simpa only [ds, List.length_map] using hs
  apply Fin.ext
  exact (List.Nodup.getElem_inj_iff (baseArcs_slots r i.isLt).2
    (hi := ht') (hj := hs')).mp (by simpa only [ds, List.getElem_map] using hd)

private theorem arc_at_mem (i : BaseVertex) (s : Fin 3) :
    (baseArcs r i)[s.val]! ∈ baseArcs r i := by
  have hs : s.val < (baseArcs r i).length := by rw [(baseArcs_slots r i.isLt).1]; exact s.isLt
  rw [getElem!_pos (baseArcs r i) s.val hs]
  exact List.getElem_mem hs

private def slotHalf (i : BaseVertex) (s : Fin 3) : ℕ :=
  slotWeight (halfWeights (localTurns r i)) s

private theorem arcSlot_pair {i j : BaseVertex} (h : BaseAdj r i j) :
    BaseAdj r j i ∧
      (j.val, slotHalf (r := r) i (arcSlot (r := r) i j) +
        slotHalf (r := r) j (arcSlot (r := r) j i)) ∈ baseArcs r i := by
  let s := arcSlot (r := r) i j
  have dest := arcSlot_dest h
  have geom := baseArcs_geometry r i.isLt s.isLt
  cases entry : (baseArcs r i)[s.val]! with
  | mk u w =>
    change ((baseArcs r i)[s.val]!).1 = j.val at dest
    rw [entry] at dest geom
    obtain ⟨k, hk, rev, _, weight⟩ := geom
    change u = j.val at dest
    subst u
    let t : Fin 3 := ⟨k, hk⟩
    have reverse : BaseAdj r j i := ⟨w, rev ▸ arc_at_mem j t⟩
    have slot := arcSlot_unique reverse t (congrArg Prod.fst rev)
    refine ⟨reverse, ?_⟩
    change (j.val, slotHalf (r := r) i s + slotHalf (r := r) j (arcSlot (r := r) j i)) ∈
      baseArcs r i
    rw [slot]
    change (j.val, slotWeight (halfWeights (localTurns r i)) s +
      slotWeight (halfWeights (localTurns r j)) k) ∈ baseArcs r i
    rw [← weight, ← entry]
    exact arc_at_mem i s

/-- Use the certificate's own slots to wire the copies. The caller chooses
which port occupies each slot and supplies the three local distance bounds. -/
noncomputable def ofSlots (ports : BaseVertex → Fin 3 → V)
    (distance : ∀ (i : BaseVertex) (s t : Fin 3), s ≠ t →
      (slotWeight (localTurns r i) (3 - s.val - t.val) : ℕ∞) ≤
        G.edist (ports i s) (ports i t) + 1) : Wiring G r where
  port i j := ports i (arcSlot (r := r) i j)
  half i j := slotHalf (r := r) i (arcSlot (r := r) i j)
  symm h := (arcSlot_pair h).1
  weight_mem h := (arcSlot_pair h).2
  turn_bound := by
    intro i j k hj hk ne
    let s := arcSlot (r := r) i j
    let t := arcSlot (r := r) i k
    have st : s ≠ t := by
      intro same
      apply ne
      apply Fin.ext
      have h1 := arcSlot_dest hj
      have h2 := arcSlot_dest hk
      change ((baseArcs r i)[s.val]!).1 = j.val at h1
      change ((baseArcs r i)[t.val]!).1 = k.val at h2
      rw [same] at h1
      exact h1.symm.trans h2
    change ((slotWeight (halfWeights (localTurns r i)) s +
      slotWeight (halfWeights (localTurns r i)) t : ℕ) : ℕ∞) ≤
      2 * (G.edist (ports i s) (ports i t) + 1)
    rw [localHalfWeights_turn r i s t st, Nat.cast_mul, Nat.cast_ofNat]
    exact mul_le_mul_left' (distance i s t st) _

private def slotDest (i : BaseVertex) (s : Fin 3) : BaseVertex :=
  ⟨((baseArcs r i)[s.val]!).1, (baseArcs_weight_bounds r i.isLt (arc_at_mem i s)).1⟩

private theorem slotDest_adj (i : BaseVertex) (s : Fin 3) :
    BaseAdj r i (slotDest (r := r) i s) := by
  refine ⟨((baseArcs r i)[s.val]!).2, ?_⟩
  simpa only [slotDest, Prod.mk.eta] using arc_at_mem (r := r) i s

private theorem slotDest_ne (i : BaseVertex) (s : Fin 3) : i ≠ slotDest (r := r) i s :=
  fun same ↦ baseArcs_ne r i.isLt (arc_at_mem i s) (congrArg Fin.val same)

private theorem arcSlot_slotDest (i : BaseVertex) (s : Fin 3) :
    arcSlot (r := r) i (slotDest (r := r) i s) = s :=
  arcSlot_unique (slotDest_adj i s) s rfl

private theorem slotDest_arcSlot {i j : BaseVertex} (h : BaseAdj r i j) :
    slotDest (r := r) i (arcSlot (r := r) i j) = j :=
  Fin.ext (arcSlot_dest h)

private noncomputable def ofSlots_neighborEquiv (ports : BaseVertex → Fin 3 → V)
    (distance : ∀ (i : BaseVertex) (s t : Fin 3), s ≠ t →
      (slotWeight (localTurns r i) (3 - s.val - t.val) : ℕ∞) ≤
        G.edist (ports i s) (ports i t) + 1) (i : BaseVertex) (x : V) :
    (G.neighborSet x ⊕ {s : Fin 3 // ports i s = x}) ≃
      (ofSlots ports distance).splice.neighborSet (i, x) := by
  let W := ofSlots ports distance
  let inside (y : G.neighborSet x) : W.splice.neighborSet (i, x) :=
    ⟨(i, y.val), Or.inl ⟨rfl, y.property⟩⟩
  let outside (s : {s : Fin 3 // ports i s = x}) : W.splice.neighborSet (i, x) :=
    let j := slotDest (r := r) i s.val
    ⟨(j, W.port j i), Or.inr ⟨slotDest_ne i s.val, slotDest_adj i s.val, by
      change x = ports i (arcSlot (r := r) i j)
      rw [arcSlot_slotDest i s.val]
      exact s.property.symm, rfl⟩⟩
  refine Equiv.ofBijective (Sum.elim inside outside) ⟨?_, ?_⟩
  · rintro (y | s) (z | t) same
    · exact congrArg Sum.inl (Subtype.ext (congrArg (fun u ↦ u.val.2) same))
    · exact (slotDest_ne (r := r) i t.val (congrArg (fun u ↦ u.val.1) same)).elim
    · exact (slotDest_ne (r := r) i s.val (congrArg (fun u ↦ u.val.1) same).symm).elim
    · apply congrArg Sum.inr
      apply Subtype.ext
      have eq : slotDest (r := r) i s.val = slotDest (r := r) i t.val :=
        congrArg (fun u ↦ u.val.1) same
      simpa only [arcSlot_slotDest] using congrArg (arcSlot (r := r) i) eq
  · rintro ⟨⟨j, y⟩, h⟩
    change (i = j ∧ G.Adj x y) ∨
      (i ≠ j ∧ BaseAdj r i j ∧ x = W.port i j ∧ y = W.port j i) at h
    rcases h with ⟨rfl, adj⟩ | ⟨_, adj, hx, hy⟩
    · exact ⟨Sum.inl ⟨y, adj⟩, rfl⟩
    · refine ⟨Sum.inr ⟨arcSlot (r := r) i j, hx.symm⟩, Subtype.ext ?_⟩
      change (slotDest (r := r) i (arcSlot (r := r) i j),
        W.port (slotDest (r := r) i (arcSlot (r := r) i j)) i) = (j, y)
      rw [slotDest_arcSlot adj, hy]

/-- Each port gains one neighbour in a different copy, and all other degrees
are preserved. The three ports need only be distinct within each copy. -/
theorem ofSlots_degree [Fintype V] [DecidableRel G.Adj]
    (ports : BaseVertex → Fin 3 ↪ V)
    (distance : ∀ (i : BaseVertex) (s t : Fin 3), s ≠ t →
      (slotWeight (localTurns r i) (3 - s.val - t.val) : ℕ∞) ≤
        G.edist (ports i s) (ports i t) + 1)
    [DecidableRel (ofSlots (fun i s ↦ ports i s) distance).splice.Adj]
    (i : BaseVertex) (x : V) [Decidable (x ∈ Set.range (ports i))] :
    (ofSlots (fun i s ↦ ports i s) distance).splice.degree (i, x) =
      G.degree x + if x ∈ Set.range (ports i) then 1 else 0 := by
  classical
  have count := Nat.card_congr (ofSlots_neighborEquiv (fun i s ↦ ports i s) distance i x)
  rw [Nat.card_sum, Nat.card_eq_fintype_card (α := G.neighborSet x),
    card_neighborSet_eq_degree,
    Nat.card_eq_fintype_card (α := (ofSlots (fun i s ↦ ports i s) distance).splice.neighborSet
      (i, x)), card_neighborSet_eq_degree] at count
  rw [← count]
  congr 1
  split_ifs with hx
  · obtain ⟨s, hs⟩ := hx
    exact Nat.card_eq_one_iff_exists.mpr ⟨⟨s, hs⟩, fun t ↦
      Subtype.ext ((ports i).injective (t.property.trans hs.symm))⟩
  · haveI : IsEmpty {s : Fin 3 // ports i s = x} := ⟨fun t ↦ hx ⟨t.val, t.property⟩⟩
    exact Nat.card_of_isEmpty

/-- Completing exactly the three bivalent ports makes the splice cubic. -/
theorem ofSlots_isRegularOfDegree [Fintype V] [DecidableRel G.Adj]
    (ports : BaseVertex → Fin 3 ↪ V)
    (distance : ∀ (i : BaseVertex) (s t : Fin 3), s ≠ t →
      (slotWeight (localTurns r i) (3 - s.val - t.val) : ℕ∞) ≤
        G.edist (ports i s) (ports i t) + 1)
    [DecidableRel (ofSlots (fun i s ↦ ports i s) distance).splice.Adj]
    {a b c : V} [DecidableEq V]
    (range : ∀ i, Set.range (ports i) = {a, b, c})
    (degrees : ∀ x, G.degree x = if x = a ∨ x = b ∨ x = c then 2 else 3) :
    (ofSlots (fun i s ↦ ports i s) distance).splice.IsRegularOfDegree 3 := by
  classical
  rintro ⟨i, x⟩
  rw [ofSlots_degree ports distance i x, degrees x]
  simp only [range, Set.mem_insert_iff, Set.mem_singleton_iff]
  split <;> simp_all

-- A slot carries the vertex opposite its turn, so it takes the same
-- permutation as the omitted-slot weights.
private def slotOrder : ℕ → Equiv.Perm (Fin 3)
  | 0 => Equiv.refl _
  | 1 => Equiv.swap 1 2
  | 2 => Equiv.swap 0 1
  | 3 => (Equiv.swap 0 1).trans (Equiv.swap 0 2)
  | 4 => (Equiv.swap 0 2).trans (Equiv.swap 0 1)
  | _ => Equiv.swap 0 2

private theorem permuted_turn_bound {x y z : V} (w : ℕ × ℕ × ℕ)
    (low : (w.1 : ℕ∞) ≤ G.edist y z + 1)
    (mid : (w.2.1 : ℕ∞) ≤ G.edist x z + 1)
    (high : (w.2.2 : ℕ∞) ≤ G.edist x y + 1)
    (k : ℕ) (s t : Fin 3) (ne : s ≠ t) :
    (slotWeight (permuteTurns k w) (3 - s.val - t.val) : ℕ∞) ≤
      G.edist (![x, y, z] (slotOrder k s)) (![x, y, z] (slotOrder k t)) + 1 := by
  rcases k with _ | _ | _ | _ | _ | k <;> fin_cases s <;> fin_cases t <;>
    first | contradiction | exact low | exact mid | exact high |
      exact (G.edist_comm ▸ low) | exact (G.edist_comm ▸ mid) | exact (G.edist_comm ▸ high)

/-- A dominated threshold supplies a certificate row and, in every copy, an
injective assignment of exactly the three original ports to its slots. -/
theorem exists_slots_of_threshold {a b c : V} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (threshold : DominatesPortThreshold (sortedPortDistances G a b c)) :
    ∃ (row : Fin 4) (ports : BaseVertex → Fin 3 ↪ V),
      (∀ i, Set.range (ports i) = {a, b, c}) ∧
      ∀ (i : BaseVertex) (s t : Fin 3), s ≠ t →
        (slotWeight (localTurns row i) (3 - s.val - t.val) : ℕ∞) ≤
          G.edist (ports i s) (ports i t) + 1 := by
  obtain ⟨row, bounds⟩ := (dominatesPortThreshold_iff_turnWeights _).mp threshold
  obtain ⟨x, y, z, xy, xz, yz, same, sorted⟩ := sortedPortDistances_eq_opposite G ab ac bc
  rw [sorted] at bounds
  obtain ⟨low, mid, high⟩ := bounds
  have injective : Function.Injective ![x, y, z] := by
    intro s t h
    fin_cases s <;> fin_cases t <;>
      first
      | rfl
      | exact (xy h).elim
      | exact (xz h).elim
      | exact (yz h).elim
      | exact (xy (Eq.symm h)).elim
      | exact (xz (Eq.symm h)).elim
      | exact (yz (Eq.symm h)).elim
  have range : Set.range ![x, y, z] = ({x, y, z} : Set V) := by
    ext v
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [Fin.exists_fin_succ, Fin.exists_fin_succ, Fin.exists_fin_one]
    change (x = v ∨ y = v ∨ z = v) ↔ v = x ∨ v = y ∨ v = z
    simp only [eq_comm]
  have localOrder (i : BaseVertex) : ∃ k, localTurns row i = permuteTurns k (turnWeights row) := by
    unfold localTurns
    exact ⟨_, rfl⟩
  choose k hk using localOrder
  refine ⟨row, fun i ↦ ⟨fun s ↦ ![x, y, z] (slotOrder (k i) s),
    injective.comp (slotOrder (k i)).injective⟩, ?_, ?_⟩
  · intro i
    rw [← same, ← range]
    exact (slotOrder (k i)).surjective.range_comp ![x, y, z]
  · intro i s t ne
    rw [hk i]
    exact permuted_turn_bound _ low mid high (k i) s t ne

/-- Assemble the certified splice from the original distance thresholds.
Every simple cycle using a wire has length at least 33. -/
theorem exists_of_threshold {a b c : V} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (threshold : DominatesPortThreshold (sortedPortDistances G a b c)) :
    ∃ (row : Fin 4) (ports : BaseVertex → Fin 3 ↪ V),
      (∀ i, Set.range (ports i) = {a, b, c}) ∧
      ∃ distance : ∀ (i : BaseVertex) (s t : Fin 3), s ≠ t →
        (slotWeight (localTurns row i) (3 - s.val - t.val) : ℕ∞) ≤
          G.edist (ports i s) (ports i t) + 1,
      let W := ofSlots (fun i s ↦ ports i s) distance
      ∀ {v : BaseVertex × V} (p : W.splice.Walk v v), p.IsCycle →
        (∃ i j, i ≠ j ∧ W.wire i j ∈ p.edges) → 33 ≤ p.length := by
  obtain ⟨row, ports, range, distance⟩ := exists_slots_of_threshold ab ac bc threshold
  exact ⟨row, ports, range, distance, fun p hp crosses ↦
    (ofSlots (fun i s ↦ ports i s) distance).cycle_length_of_wire p hp crosses⟩

/-- Under the original degree and distance conditions, the same splice is
cubic and has no cycle of length at most 32 that uses a wire. -/
theorem exists_cubic_of_threshold [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {a b c : V} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (degrees : ∀ x, G.degree x = if x = a ∨ x = b ∨ x = c then 2 else 3)
    (threshold : DominatesPortThreshold (sortedPortDistances G a b c)) :
    ∃ (row : Fin 4) (ports : BaseVertex → Fin 3 ↪ V),
      (∀ i, Set.range (ports i) = {a, b, c}) ∧
      ∃ distance : ∀ (i : BaseVertex) (s t : Fin 3), s ≠ t →
        (slotWeight (localTurns row i) (3 - s.val - t.val) : ℕ∞) ≤
          G.edist (ports i s) (ports i t) + 1,
      let W := ofSlots (fun i s ↦ ports i s) distance
      letI : DecidableRel W.splice.Adj := Classical.decRel _
      W.splice.IsRegularOfDegree 3 ∧
        ∀ {v : BaseVertex × V} (p : W.splice.Walk v v), p.IsCycle →
          (∃ i j, i ≠ j ∧ W.wire i j ∈ p.edges) → 33 ≤ p.length := by
  obtain ⟨row, ports, range, distance, long⟩ := exists_of_threshold ab ac bc threshold
  classical
  exact ⟨row, ports, range, distance, ofSlots_isRegularOfDegree ports distance range degrees,
    long⟩

end Wiring
end Erdos64.PlanarSixHub.PortCertificate
