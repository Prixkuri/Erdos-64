import Erdos64.PathComponentDeficit
import Erdos64.SpanningFactors

namespace Erdos64.ShortCycleReductions
open SimpleGraph
open scoped Classical

variable {V : Type*} {G : SimpleGraph V}

private theorem path_matching {a b : V} (p : G.Walk a b) (hp : p.IsPath)
    (odd : Odd p.length) :
    ∃ M : G.Subgraph, M.IsMatching ∧ M.verts = {v | v ∈ p.support} ∧ M ≤ p.toSubgraph := by
  generalize hn : p.length = n
  induction n using Nat.strong_induction_on generalizing a
  rename_i n ih
  cases p with
  | nil => simp at odd
  | cons e p =>
    cases p with
    | nil =>
      refine ⟨G.subgraphOfAdj e, Subgraph.IsMatching.subgraphOfAdj e, ?_, ?_⟩
      · ext v
        simp [subgraphOfAdj_verts]
      · exact le_sup_left
    | cons f p =>
      have tailPath : p.IsPath :=
        (Walk.cons_isPath_iff _ _).mp ((Walk.cons_isPath_iff _ _).mp hp).1 |>.1
      have tailOdd : Odd p.length := by
        simp only [Walk.length_cons, Nat.odd_iff] at odd ⊢
        omega
      have shorter : p.length < n := by
        simp only [Walk.length_cons] at hn
        omega
      obtain ⟨M, matching, verts, le⟩ := ih p.length shorter p tailPath tailOdd rfl
      have disjoint : Disjoint (G.subgraphOfAdj e).support M.support := by
        rw [(Subgraph.IsMatching.subgraphOfAdj e).support_eq_verts, matching.support_eq_verts,
          subgraphOfAdj_verts, verts, Set.disjoint_left]
        have nodup := hp.support_nodup
        simp only [Walk.support_cons, List.nodup_cons, List.mem_cons, not_or] at nodup
        intro v hv hm
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
        rcases hv with rfl | rfl
        · exact nodup.1.2 hm
        · exact nodup.2.1 hm
      refine ⟨_, (Subgraph.IsMatching.subgraphOfAdj e).sup matching disjoint, ?_, ?_⟩
      · rw [Subgraph.verts_sup, subgraphOfAdj_verts, verts]
        ext v
        simp [or_assoc]
      · apply sup_le le_sup_left
        exact le.trans (le_sup_right.trans le_sup_right)

private theorem odd_cycle_matching {a : V} (C : G.Walk a a) (cycle : C.IsCycle)
    (odd : Odd C.length) :
    ∃ M : G.Subgraph, M.IsMatching ∧ M.verts = {v | v ∈ C.support ∧ v ≠ a} ∧
      M ≤ C.toSubgraph := by
  cases C with
  | nil => exact (cycle.not_nil (by simp)).elim
  | cons e q =>
    let r := q.reverse
    have path : r.IsPath := ((Walk.cons_isCycle_iff q e).mp cycle).1.reverse
    have length : r.length + 1 = (Walk.cons e q).length := by simp [r]
    have nonnil : ¬r.Nil := Walk.not_nil_iff_lt_length.mpr (by
      have h := cycle.three_le_length
      omega)
    have len := Walk.length_tail_add_one nonnil
    have tailOdd : Odd r.tail.length := by
      simp only [Nat.odd_iff] at odd ⊢
      omega
    obtain ⟨M, hm, verts, le⟩ := path_matching r.tail path.tail tailOdd
    have support : a :: r.tail.support = r.support := Walk.cons_support_tail r nonnil
    have absent : a ∉ r.tail.support := by
      have nodup := path.support_nodup
      rw [← support, List.nodup_cons] at nodup
      exact nodup.1
    refine ⟨M, hm, ?_, ?_⟩
    · rw [verts]
      ext v
      have same : v ∈ q.support ↔ v ∈ r.support := by simp [r, Walk.support_reverse]
      simp only [Set.mem_setOf_eq, Walk.support_cons, List.mem_cons]
      rw [same, ← support, List.mem_cons]
      constructor
      · exact fun h ↦ ⟨Or.inr (Or.inr h), fun eq ↦ absent (eq ▸ h)⟩
      · rintro ⟨rfl | rfl | h, ne⟩
        · exact (ne rfl).elim
        · exact (ne rfl).elim
        · exact h
    · refine le.trans ⟨?_, ?_⟩
      · intro v hv
        have mem := r.tail.mem_verts_toSubgraph.mp hv
        have inR : v ∈ r.support := by rw [← support]; exact List.mem_cons_of_mem _ mem
        apply (Walk.cons e q).mem_verts_toSubgraph.mpr
        exact List.mem_cons_of_mem _ (by simpa [r, Walk.support_reverse] using inR)
      · intro u v h
        have mem := r.tail.mem_edges_toSubgraph.mp (Subgraph.mem_edgeSet.mpr h)
        have sub : r.tail.edges ⊆ r.edges := by
          cases r
          · simp [Walk.tail, Walk.drop]
          · intro x hx
            rw [Walk.edges_cons]
            exact List.mem_cons_of_mem _ (by
              simpa only [Walk.tail, Walk.drop, Walk.drop_zero, Walk.edges_copy] using hx)
        apply Subgraph.mem_edgeSet.mp
        apply (Walk.cons e q).mem_edges_toSubgraph.mpr
        exact List.mem_cons_of_mem _ (by
          simpa only [r, Walk.edges_reverse, List.mem_reverse] using sub mem)

/-- An odd cycle has a matching using only its edges and covering exactly
the cycle vertices other than a prescribed vertex. -/
theorem odd_cycle_matching_avoiding_vertex {a : V} (C : G.Walk a a) (cycle : C.IsCycle)
    (odd : Odd C.length) {x : V} (hx : x ∈ C.support) :
    ∃ M : G.Subgraph, M.IsMatching ∧ M.verts = {v | v ∈ C.support ∧ v ≠ x} ∧
      M ≤ C.toSubgraph := by
  classical
  have length : (C.rotate hx).length = C.length := by
    simpa only [Walk.length_edges] using (C.rotate_edges hx).perm.length_eq
  obtain ⟨M, matching, verts, le⟩ :=
    odd_cycle_matching (C.rotate hx) (cycle.rotate hx) (length.symm ▸ odd)
  have subgraph : (C.rotate hx).toSubgraph = C.toSubgraph := C.toSubgraph_rotate hx
  refine ⟨M, matching, ?_, subgraph ▸ le⟩
  rw [verts]
  ext v
  simp only [Set.mem_setOf_eq, ← Walk.mem_verts_toSubgraph, subgraph]

/-- Replace two half-weight odd cycles and the alternating segment joining
them by a matching. The internal vertices of the segment have their old
weight-one partners on the segment, and no internal vertex lies on a half-weight
cycle. All other half-weight cycles survive unchanged. -/
theorem eliminate_two_half_cycles_along_odd_path [Fintype V]
    (w : V → V → ℚ) (symm : ∀ u v, w u v = w v u)
    (off : ∀ u v, ¬ G.Adj u v → w u v = 0)
    (values : ∀ u v, w u v = 0 ∨ w u v = 1/2 ∨ w u v = 1)
    (rows : ∀ u, ∑ v, w u v = 1)
    {n : ℕ} {base : Fin n → V} (C : ∀ k, G.Walk (base k) (base k))
    (odd : ∀ k, (C k).IsCycle ∧ Odd (C k).length)
    (apart : ∀ k l, k ≠ l → (C k).support.Disjoint (C l).support)
    (half : ∀ u v, w u v = 1/2 ↔ ∃ k, s(u, v) ∈ (C k).edges)
    {i j : Fin n} (ne : i ≠ j) {a b : V} (p : G.Walk a b)
    (ha : a ∈ (C i).support) (hb : b ∈ (C j).support)
    (path : p.IsPath) (oddPath : Odd p.length)
    (clear : ∀ z ∈ p.support, z ≠ a → z ≠ b → ∀ k, z ∉ (C k).support)
    (partners : ∀ z ∈ p.support, z ≠ a → z ≠ b → ∃ y ∈ p.support, w z y = 1) :
    ∃ w' : V → V → ℚ, (∀ u v, w' u v = w' v u) ∧
      (∀ u v, ¬ G.Adj u v → w' u v = 0) ∧
      (∀ u v, w' u v = 0 ∨ w' u v = 1/2 ∨ w' u v = 1) ∧
      (∀ u, ∑ v, w' u v = 1) ∧
      ∀ u v, w' u v = 1/2 ↔ ∃ k, k ≠ i ∧ k ≠ j ∧ s(u, v) ∈ (C k).edges := by
  classical
  obtain ⟨A, Am, Av, _⟩ := odd_cycle_matching_avoiding_vertex (C i) (odd i).1 (odd i).2 ha
  obtain ⟨B, Bm, Bv, _⟩ := odd_cycle_matching_avoiding_vertex (C j) (odd j).1 (odd j).2 hb
  obtain ⟨P, Pm, Pv, _⟩ := path_matching p path oddPath
  let S : Set V := {v | v ∈ (C i).support ∨ v ∈ (C j).support ∨ v ∈ p.support}
  have disjAB : Disjoint A.support B.support := by
    rw [Am.support_eq_verts, Bm.support_eq_verts, Av, Bv]
    exact Set.disjoint_left.mpr fun _ hx hy ↦ List.disjoint_left.mp (apart i j ne) hx.1 hy.1
  let M := (A ⊔ B) ⊔ P
  have disjP : Disjoint (A ⊔ B).support P.support := by
    rw [(Am.sup Bm disjAB).support_eq_verts, Pm.support_eq_verts,
      Subgraph.verts_sup, Av, Bv, Pv]
    apply Set.disjoint_left.mpr
    rintro x (hx | hx) hp
    · have nb : x ≠ b := fun h ↦ List.disjoint_left.mp (apart i j ne) hx.1 (h.symm ▸ hb)
      exact clear x hp hx.2 nb i hx.1
    · have na : x ≠ a := fun h ↦ List.disjoint_left.mp (apart i j ne) (h.symm ▸ ha) hx.1
      exact clear x hp na hx.2 j hx.1
  have matching : M.IsMatching := (Am.sup Bm disjAB).sup Pm disjP
  have verts : M.verts = S := by
    rw [show M.verts = (A.verts ∪ B.verts) ∪ P.verts by simp [M, Subgraph.verts_sup], Av, Bv, Pv]
    ext x
    constructor
    · rintro ((hi | hj) | hp)
      · exact Or.inl hi.1
      · exact Or.inr (Or.inl hj.1)
      · exact Or.inr (Or.inr hp)
    · rintro (hi | hj | hp)
      · by_cases eq : x = a
        · exact Or.inr (eq.symm ▸ p.start_mem_support)
        · exact Or.inl (Or.inl ⟨hi, eq⟩)
      · by_cases eq : x = b
        · exact Or.inr (eq.symm ▸ p.end_mem_support)
        · exact Or.inl (Or.inr ⟨hj, eq⟩)
      · exact Or.inr hp
  have nonneg (x y : V) : 0 ≤ w x y := by
    rcases values x y with h | h | h <;> rw [h] <;> norm_num
  have closes {x : V} (f : V → ℚ) (le : ∀ y, f y ≤ w x y)
      (sum : ∑ y, f y = 1) (outside : ∀ y ∉ S, f y = 0) :
      ∀ y ∉ S, w x y = 0 := by
    have eq := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (fun y _ ↦ le y)).mp
      (sum.trans (rows x).symm)
    exact fun y hy ↦ (eq y (Finset.mem_univ y)).symm.trans (outside y hy)
  have closeCycle (k : Fin n) (sub : ∀ z ∈ (C k).support, z ∈ S)
      {x : V} (hx : x ∈ (C k).support) : ∀ y ∉ S, w x y = 0 := by
    let T := (C k).toSubgraph.neighborSet x
    refine closes (fun y ↦ if y ∈ T then 1/2 else 0) ?_ ?_ ?_
    · intro y
      change (if y ∈ T then 1/2 else 0) ≤ w x y
      split_ifs with hy
      · exact le_of_eq ((half x y).mpr ⟨k,
          (C k).mem_edges_toSubgraph.mp (Subgraph.mem_edgeSet.mpr hy)⟩).symm
      · exact nonneg x y
    · rw [← Finset.sum_filter]
      have eq : (Finset.univ.filter fun y ↦ y ∈ T) = T.toFinset := by ext y; simp
      rw [eq, Finset.sum_const, ← Set.ncard_eq_toFinset_card',
        (odd k).1.ncard_neighborSet_toSubgraph_eq_two hx]
      norm_num
    · intro y hy
      exact if_neg (fun h ↦ hy (sub y ((C k).mem_verts_toSubgraph.mp
        ((C k).toSubgraph.edge_vert ((C k).toSubgraph.symm h)))))
  have closed {x : V} (hx : x ∈ S) : ∀ y ∉ S, w x y = 0 := by
    rcases hx with hi | hj | hp
    · exact closeCycle i (fun _ h ↦ Or.inl h) hi
    · exact closeCycle j (fun _ h ↦ Or.inr (Or.inl h)) hj
    · by_cases xa : x = a
      · exact closeCycle i (fun _ h ↦ Or.inl h) (xa.symm ▸ ha)
      by_cases xb : x = b
      · exact closeCycle j (fun _ h ↦ Or.inr (Or.inl h)) (xb.symm ▸ hb)
      obtain ⟨t, ht, one⟩ := partners x hp xa xb
      refine closes (fun y ↦ if y = t then 1 else 0) ?_ (by simp) ?_
      · intro y
        by_cases eq : y = t <;> simp [eq, one, nonneg]
      · exact fun y hy ↦ if_neg (fun (eq : y = t) ↦ hy (Or.inr (Or.inr (eq.symm ▸ ht))))
  let w' (x y : V) : ℚ := if x ∈ S then (if M.Adj x y then 1 else 0) else w x y
  have binary (x y : V) (hx : x ∈ S) : w' x y = 0 ∨ w' x y = 1 := by
    simp only [w', if_pos hx]
    split <;> simp
  have inside {x y : V} (h : M.Adj x y) : x ∈ S := verts ▸ M.edge_vert h
  refine ⟨w', ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
    · simp [w', hx, hy, M.adj_comm]
    · have no : ¬ M.Adj x y := fun e ↦ hy (inside (M.symm e))
      simp [w', hx, hy, no, symm y x, closed hx y hy]
    · have no : ¬ M.Adj y x := fun e ↦ hx (inside (M.symm e))
      simp [w', hx, hy, no, symm x y, closed hy x hx]
    · simp [w', hx, hy, symm x y]
  · intro x y no
    by_cases hx : x ∈ S
    · have noM : ¬ M.Adj x y := fun e ↦ no (M.adj_sub e)
      simp [w', hx, noM]
    · simp [w', hx, off x y no]
  · intro x y
    by_cases hx : x ∈ S
    · rcases binary x y hx with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    · simpa only [w', if_neg hx] using values x y
  · intro x
    by_cases hx : x ∈ S
    · obtain ⟨y, hxy, sole⟩ := matching (verts.symm ▸ hx)
      have eq (z : V) : M.Adj x z ↔ z = y :=
        ⟨fun hz ↦ sole z hz, fun e ↦ e.symm ▸ hxy⟩
      simp [w', hx, eq]
    · simpa only [w', if_neg hx] using rows x
  · intro x y
    constructor
    · intro hw
      have outside : x ∉ S := fun hx ↦ by
        rcases binary x y hx with h | h <;> rw [h] at hw <;> norm_num at hw
      obtain ⟨k, hk⟩ := (half x y).mp (by simpa only [w', if_neg outside] using hw)
      have hit := (C k).fst_mem_support_of_mem_edges hk
      exact ⟨k, fun eq ↦ outside (Or.inl (eq ▸ hit)),
        fun eq ↦ outside (Or.inr (Or.inl (eq ▸ hit))), hk⟩
    · rintro ⟨k, ki, kj, hk⟩
      have hit := (C k).fst_mem_support_of_mem_edges hk
      have noI : x ∉ (C i).support := List.disjoint_left.mp (apart k i ki) hit
      have noJ : x ∉ (C j).support := List.disjoint_left.mp (apart k j kj) hit
      have outside : x ∉ S := by
        rintro (hi | hj | hp)
        · exact noI hi
        · exact noJ hj
        · exact clear x hp (fun e ↦ noI (e.symm ▸ ha)) (fun e ↦ noJ (e.symm ▸ hb)) k hit
      simpa only [w', if_neg outside] using (half x y).mpr ⟨k, hk⟩

/-- Round a fixed family of half-weight odd cycles, keeping all weight-one edges.
The prescribed vertices are exactly the endpoints, one from each cycle. -/
theorem round_half_factor_with_prescribed_endpoints [Fintype V]
    (w : V → V → ℚ) (symm : ∀ u v, w u v = w v u)
    (off : ∀ u v, ¬ G.Adj u v → w u v = 0)
    (weights : ∀ u v, w u v = 0 ∨ w u v = 1/2 ∨ w u v = 1)
    (sums : ∀ v, ∑ u, w v u = 2)
    {n : ℕ} {base : Fin n → V} (C : (i : Fin n) → G.Walk (base i) (base i))
    (odd : ∀ i, (C i).IsCycle ∧ Odd (C i).length)
    (apart : ∀ i j, i ≠ j → (C i).support.Disjoint (C j).support)
    (half : ∀ u v, w u v = 1/2 ↔ ∃ i, s(u, v) ∈ (C i).edges)
    (pick : Fin n → V) (picked : ∀ i, pick i ∈ (C i).support) :
    ∃ J : SimpleGraph V, J ≤ G ∧ (∀ u v, w u v = 1 → J.Adj u v) ∧
      (∀ v, (J.neighborSet v).ncard = if v ∈ Set.range pick then 1 else 2) ∧
      2 * pathComponentCount J = n := by
  classical
  choose Ms matching verts le using fun i ↦
    odd_cycle_matching_avoiding_vertex (C i) (odd i).1 (odd i).2 (picked i)
  let M : G.Subgraph := ⨆ i, Ms i
  have hm : M.IsMatching := Subgraph.IsMatching.iSup matching (by
    intro i j ne
    rw [(matching i).support_eq_verts, (matching j).support_eq_verts, verts i, verts j,
      Set.disjoint_left]
    exact fun _ hi hj ↦ List.disjoint_left.mp (apart i j ne) hi.1 hj.1)
  have matched (v : V) : v ∈ M.verts ↔ ∃ i, v ∈ (C i).support ∧ v ≠ pick i := by
    change v ∈ (⨆ i, Ms i).verts ↔ _
    simp only [Subgraph.verts_iSup, Set.mem_iUnion, verts, Set.mem_setOf_eq]
  have matchedHalf {u v : V} (adj : M.Adj u v) : w u v = 1/2 := by
    obtain ⟨i, hi⟩ := Subgraph.iSup_adj.mp adj
    exact (half u v).mpr ⟨i, (C i).mem_edges_toSubgraph.mp
      (Subgraph.mem_edgeSet.mpr ((le i).2 hi))⟩
  let I : SimpleGraph V :=
    { Adj := fun u v ↦ w u v = 1
      symm := fun u v h ↦ (symm v u).trans h
      loopless := fun v h ↦ by
        change w v v = 1 at h
        rw [off v v (G.loopless v)] at h
        norm_num at h }
  let J := I ⊔ M.spanningCoe
  have sub : J ≤ G := by
    intro u v h
    rcases h with one | adj
    · by_contra no
      change w u v = 1 at one
      rw [off u v no] at one
      norm_num at one
    · exact M.adj_sub adj
  have uniqueCycle {v : V} {i j : Fin n} (hi : v ∈ (C i).support)
      (hj : v ∈ (C j).support) : i = j := by
    by_contra ne
    exact List.disjoint_left.mp (apart i j ne) hi hj
  have rows (v : V) :
      (I.neighborSet v).ncard = if ∃ i, v ∈ (C i).support then 1 else 2 := by
    let F : Set V := {u | w v u = 1/2}
    have row : (F.ncard : ℚ) * (1/2 : ℚ) + ((I.neighborSet v).ncard : ℚ) = 2 := by
      change ∀ x, ∑ u, w x u = (2 : ℚ) at sums
      rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
      calc
        _ = (∑ u ∈ F.toFinset, (1/2 : ℚ)) + ∑ u ∈ (I.neighborSet v).toFinset, (1 : ℚ) := by
          simp [nsmul_eq_mul]
        _ = ∑ u, w v u := by
          have setF : F.toFinset = Finset.univ.filter (fun u ↦ w v u = 1/2) := by
            ext u; simp [F]
          have setI : (I.neighborSet v).toFinset = Finset.univ.filter (fun u ↦ w v u = 1) := by
            ext u; simp [I]
          rw [setF, setI, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun u _ ↦ by
            rcases weights v u with h | h | h <;> rw [h] <;> norm_num
        _ = 2 := sums v
    by_cases on : ∃ i, v ∈ (C i).support
    · obtain ⟨i, hi⟩ := on
      have setEq : F = (C i).toSubgraph.neighborSet v := by
        ext u
        change w v u = 1/2 ↔ (C i).toSubgraph.Adj v u
        rw [← Subgraph.mem_edgeSet, (C i).mem_edges_toSubgraph, half]
        constructor
        · rintro ⟨j, hj⟩
          rwa [uniqueCycle hi ((C j).fst_mem_support_of_mem_edges hj)]
        · exact fun h ↦ ⟨i, h⟩
      have two := (odd i).1.ncard_neighborSet_toSubgraph_eq_two hi
      rw [setEq, two] at row
      rw [if_pos ⟨i, hi⟩]
      exact_mod_cast (show ((I.neighborSet v).ncard : ℚ) = 1 by linarith)
    · have empty : F = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun u hu ↦ by
        obtain ⟨i, hi⟩ := (half v u).mp hu
        exact on ⟨i, (C i).fst_mem_support_of_mem_edges hi⟩
      rw [empty, Set.ncard_empty] at row
      rw [if_neg on]
      exact_mod_cast (show ((I.neighborSet v).ncard : ℚ) = 2 by linarith)
  have degree (v : V) :
      (J.neighborSet v).ncard = if v ∈ Set.range pick then 1 else 2 := by
    have split : (J.neighborSet v).ncard =
        (I.neighborSet v).ncard + (M.spanningCoe.neighborSet v).ncard := by
      apply Set.ncard_union_eq _ (Set.toFinite _) (Set.toFinite _)
      exact Set.disjoint_left.mpr fun u one adj ↦ by
        change w v u = 1 at one
        rw [matchedHalf adj] at one
        norm_num at one
    have mdeg : (M.spanningCoe.neighborSet v).ncard = if v ∈ M.verts then 1 else 0 := by
      split_ifs with h
      · obtain ⟨u, hu, only⟩ := hm h
        have single : M.spanningCoe.neighborSet v = {u} := by
          ext x
          exact ⟨only x, fun eq ↦ eq.symm ▸ hu⟩
        rw [single, Set.ncard_singleton]
      · have empty : M.spanningCoe.neighborSet v = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr fun u hu ↦ h (M.edge_vert hu)
        rw [empty, Set.ncard_empty]
    rw [split, rows, mdeg]
    by_cases on : ∃ i, v ∈ (C i).support
    · rw [if_pos on]
      by_cases chosen : v ∈ Set.range pick
      · obtain ⟨i, rfl⟩ := chosen
        have noMatched : pick i ∉ M.verts := by
          intro h
          obtain ⟨j, hj, ne⟩ := (matched _).mp h
          have eq := uniqueCycle (picked i) hj
          exact ne (congrArg pick eq)
        rw [if_neg noMatched, if_pos (Set.mem_range_self i)]
      · obtain ⟨i, hi⟩ := on
        rw [if_neg chosen, if_pos ((matched v).mpr ⟨i, hi, fun e ↦ chosen ⟨i, e.symm⟩⟩)]
    · rw [if_neg on, if_neg (fun h ↦ on ((matched v).mp h |>.imp fun _ hi ↦ hi.1)),
        if_neg (fun ⟨i, eq⟩ ↦ on ⟨i, eq ▸ picked i⟩)]
  refine ⟨J, sub, fun _ _ h ↦ Or.inl h, degree, ?_⟩
  have upper (v : V) : (J.neighborSet v).ncard ≤ 2 := by rw [degree]; split <;> omega
  have injective : Function.Injective pick := fun i j eq ↦
    uniqueCycle (picked i) (eq.symm ▸ picked j)
  have point (v : V) : 2 - (J.neighborSet v).ncard =
      if v ∈ Set.range pick then 1 else 0 := by rw [degree]; split <;> rfl
  have filtered : (Finset.univ.filter fun v ↦ v ∈ Set.range pick) = (Set.range pick).toFinset := by
    ext v
    simp
  rw [← total_degree_deficit_eq_twice_pathComponentCount J upper]
  simp_rw [point]
  rw [Finset.sum_boole, filtered, ← Set.ncard_eq_toFinset_card',
    Set.ncard_range_of_injective injective]
  simp

/-- Round the half-weight odd cycles by matching every vertex except the base
of each cycle, while retaining all weight-one edges. -/
theorem exists_spanning_degree_one_or_two_independent_endpoints_of_half_factor [Fintype V]
    (feasible : ∃ w : V → V → ℚ, (∀ u v, w u v = w v u) ∧
      (∀ u v, ¬ G.Adj u v → w u v = 0) ∧
      (∀ u v, w u v = 0 ∨ w u v = 1/2 ∨ w u v = 1) ∧
      (∀ v, ∑ u, w v u = 2)) :
    ∃ J : SimpleGraph V, J ≤ G ∧
      (∀ v, 1 ≤ (J.neighborSet v).ncard ∧ (J.neighborSet v).ncard ≤ 2) ∧
      G.IsIndepSet {v | (J.neighborSet v).ncard = 1} := by
  classical
  obtain ⟨w, symm, off, weights, sums, n, base, C, odd, apart, half, separated⟩ :=
    half_integral_factor_separated_odd_cycles G (fun _ ↦ 2) feasible
  obtain ⟨J, sub, _, degree, _⟩ :=
    round_half_factor_with_prescribed_endpoints w symm off weights sums C odd apart half
      base (fun i ↦ (C i).start_mem_support)
  refine ⟨J, sub, fun v ↦ by rw [degree]; split <;> omega, ?_⟩
  intro u hu v hv ne
  change (J.neighborSet u).ncard = 1 at hu
  change (J.neighborSet v).ncard = 1 at hv
  rw [degree] at hu hv
  split_ifs at hu hv with bu bv
  · obtain ⟨i, rfl⟩ := bu
    obtain ⟨j, rfl⟩ := bv
    exact separated i j (fun eq ↦ ne (congrArg base eq)) _ (C i).start_mem_support
      _ (C j).start_mem_support
  all_goals omega

/-- For an order-minimal counterexample, the minimum path count is attained by a
spanning subgraph with no isolated vertices and with independent endpoints in `G`. -/
theorem exists_optimal_path_decomposition_independent_endpoints [Fintype V]
    (m : IsOrderMinimalCounterexample G) :
    ∃ J : SimpleGraph V, J ≤ G ∧
      (∀ v, 1 ≤ (J.neighborSet v).ncard ∧ (J.neighborSet v).ncard ≤ 2) ∧
      IsLeast {k : ℕ | ∃ H : SimpleGraph V, H ≤ G ∧
        (∀ v, (H.neighborSet v).ncard ≤ 2) ∧ k = pathComponentCount H} (pathComponentCount J) ∧
      G.IsIndepSet {v | (J.neighborSet v).ncard = 1} ∧
      ({v | (J.neighborSet v).ncard = 1} : Set V).ncard = 2 * pathComponentCount J := by
  classical
  obtain ⟨H, leH, rangeH, indepH⟩ :=
    exists_spanning_degree_one_or_two_independent_endpoints_of_half_factor
      (half_integral_two_factor m)
  have min (v : V) : 2 ≤ (G.neighborSet v).ncard := (by decide : 2 ≤ 3).trans (m.2.2.1 v)
  obtain ⟨P, matching, filled, grows, maximum, _⟩ :=
    exists_maximum_factorMatching_minimizing_total_deficit min leH (fun v ↦ (rangeH v).2)
  let J := factorMatchingProjection P
  have rangeJ (v : V) : 1 ≤ (J.neighborSet v).ncard ∧ (J.neighborSet v).ncard ≤ 2 := by
    have upper := factorMatchingProjection_degree_deficit min P matching filled v
    exact ⟨(rangeH v).1.trans (grows v), by dsimp [J]; omega⟩
  have count := total_degree_deficit_eq_twice_pathComponentCount J (fun v ↦ (rangeJ v).2)
  obtain ⟨p, best, deficit⟩ :=
    factorMatching_maximum_unmatched_eq_twice_min_pathComponentCount min P matching maximum
  have projection := factorMatching_unmatched_vertices_eq_total_deficit min P matching filled
  change _ = ∑ v, (2 - (J.neighborSet v).ncard) at projection
  have optimal : pathComponentCount J = p := by omega
  refine ⟨J, factorMatchingProjection_le P, rangeJ, optimal ▸ ?_, ?_, ?_⟩
  · exact best
  · apply indepH.mono
    intro v hv
    change (J.neighborSet v).ncard = 1 at hv
    change (H.neighborSet v).ncard = 1
    have lower := (rangeH v).1
    have bound := grows v
    change _ ≤ (J.neighborSet v).ncard at bound
    omega
  · rw [← count]
    let S : Set V := {v | (J.neighborSet v).ncard = 1}
    change S.ncard = _
    have point (v : V) : 2 - (J.neighborSet v).ncard = if v ∈ S then 1 else 0 := by
      have bounds := rangeJ v
      change _ = if (J.neighborSet v).ncard = 1 then 1 else 0
      split <;> omega
    have filtered : (Finset.univ.filter fun v ↦ v ∈ S) = S.toFinset := by ext v; simp
    simp_rw [point]
    rw [Finset.sum_boole, filtered, Set.ncard_eq_toFinset_card']
    rfl

end Erdos64.ShortCycleReductions
