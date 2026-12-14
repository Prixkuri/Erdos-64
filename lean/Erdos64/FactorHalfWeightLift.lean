import Erdos64.OptimalPathDecomposition

namespace Erdos64.ShortCycleReductions
open SimpleGraph
open scoped Classical

variable {V : Type*} {G : SimpleGraph V}

/-- Complete one port group to weighted degree one. A single filler serves
both half-weight ports when they are present. -/
private theorem complete_port_group {P : Type*} [Fintype P] (w : P → ℚ)
    (values : ∀ p, w p = 0 ∨ w p = 1/2 ∨ w p = 1)
    (row : ∑ p, w p = 2)
    (halves : {p | w p = 1/2}.ncard = 0 ∨ {p | w p = 1/2}.ncard = 2) :
    ∃ a : Fin (Nat.card P - 2) → P → ℚ,
      (∀ i p, a i p = 0 ∨ a i p = 1/2 ∨ a i p = 1) ∧
      (∀ i, ∑ p, a i p = 1) ∧ (∀ p, w p + ∑ i, a i p = 1) ∧
      (((∀ p, w p ≠ 1/2) ∧ ∀ i p, a i p ≠ 1/2) ∨
        ∃ i, ∀ j p, a j p = 1/2 ↔ j = i ∧ w p = 1/2) := by
  classical
  rw [Nat.card_eq_fintype_card]
  let H : Set P := {p | w p = 1/2}
  let Z : Set P := {p | w p = 0}
  let O : Set P := {p | w p = 1}
  have cover : Z ∪ H ∪ O = Set.univ := by
    ext p
    have h := values p
    simp only [Set.mem_union, Set.mem_univ, iff_true, Z, H, O, Set.mem_setOf_eq]
    tauto
  have disj₁ : Disjoint Z H := Set.disjoint_left.mpr fun p hz hh ↦ by
    change w p = 0 at hz
    change w p = 1/2 at hh
    rw [hz] at hh
    norm_num at hh
  have disj₂ : Disjoint (Z ∪ H) O := Set.disjoint_left.mpr fun p hp ho ↦ by
    change w p = 1 at ho
    rcases hp with hz | hh
    · change w p = 0 at hz
      rw [hz] at ho
      norm_num at ho
    · change w p = 1/2 at hh
      rw [hh] at ho
      norm_num at ho
  have size : Z.ncard + H.ncard + O.ncard = Fintype.card P := by
    rw [← Set.ncard_union_eq disj₁, ← Set.ncard_union_eq disj₂, cover, Set.ncard_univ,
      Nat.card_eq_fintype_card]
  have weighted : (H.ncard : ℚ) * (1/2) + (O.ncard : ℚ) = 2 := by
    rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
    calc
      _ = (∑ p ∈ H.toFinset, (1/2 : ℚ)) + ∑ p ∈ O.toFinset, (1 : ℚ) := by
        simp [nsmul_eq_mul]
      _ = ∑ p, w p := by
        have h : H.toFinset = Finset.univ.filter (fun p ↦ w p = 1/2) := by
          ext p
          simp [H]
        have o : O.toFinset = Finset.univ.filter (fun p ↦ w p = 1) := by
          ext p
          simp [O]
        rw [h, o, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro p _
        rcases values p with h | h | h <;> rw [h] <;> norm_num
      _ = 2 := row
  have weightedNat : H.ncard + 2 * O.ncard = 4 := by
    exact_mod_cast (show (H.ncard : ℚ) + 2 * (O.ncard : ℚ) = 4 by linarith)
  change H.ncard = 0 ∨ H.ncard = 2 at halves
  obtain ⟨R, subR, cardR⟩ : ∃ R : Set P, R ⊆ H ∧ 2 * R.ncard = H.ncard := by
    rcases halves with empty | two
    · exact ⟨∅, Set.empty_subset _, by simp [empty]⟩
    · obtain ⟨p, hp⟩ := (Set.ncard_pos (Set.toFinite H)).mp (show 0 < H.ncard by omega)
      exact ⟨{p}, Set.singleton_subset_iff.mpr hp, by simp [two]⟩
  have disj : Disjoint Z R := disj₁.mono_right subR
  have allocSize : Fintype.card (Z ∪ R : Set P) = Fintype.card P - 2 := by
    change Fintype.card ↥(Z ∪ R) = _
    rw [← Nat.card_eq_fintype_card]
    change (Z ∪ R).ncard = _
    rw [Set.ncard_union_eq disj]
    omega
  let E : Fin (Fintype.card P - 2) ≃ ↥(Z ∪ R) :=
    Fintype.equivOfCardEq (by simpa using allocSize.symm)
  let a (i : Fin (Fintype.card P - 2)) (p : P) : ℚ :=
    if w (E i).val = 0 then (if (E i).val = p then 1 else 0)
    else (if w p = 1/2 then 1/2 else 0)
  have location (i : Fin (Fintype.card P - 2)) :
      w (E i).val = 0 ∨ (E i).val ∈ R := (E i).property
  have only (p : P) (hp : p ∈ Z ∪ R) :
      ∀ j, (E j).val = p ↔ j = E.symm ⟨p, hp⟩ := by
    intro j
    constructor
    · intro eq
      exact (E.eq_symm_apply).mpr (Subtype.ext eq)
    · rintro rfl
      simp
  have uniform (i : Fin (Fintype.card P - 2)) (hi : (E i).val ∈ R) :
      ∀ j p, a j p = 1/2 ↔ j = i ∧ w p = 1/2 := by
    intro j p
    have hcard : R.ncard ≤ 1 := by rcases halves <;> omega
    have coincide (hj : (E j).val ∈ R) : j = i :=
      E.injective (Subtype.ext ((Set.ncard_le_one (Set.toFinite R)).mp hcard _ hj _ hi))
    by_cases zero : w (E j).val = 0
    · have ne : j ≠ i := by
        rintro rfl
        have hh : w (E j).val = 1/2 := subR hi
        rw [zero] at hh
        norm_num at hh
      simp only [a, if_pos zero, ne, false_and, iff_false]
      split <;> norm_num
    · have eq := coincide ((location j).resolve_left zero)
      subst j
      simp only [a, if_neg zero, true_and]
      split <;> (norm_num; assumption)
  refine ⟨a, fun i p ↦ by unfold a; split <;> split <;> tauto, ?_, ?_, ?_⟩
  · intro i
    by_cases zero : w (E i).val = 0
    · simp [a, zero]
    · have positive := (Set.ncard_pos (Set.toFinite H)).mpr
        ⟨(E i).val, subR ((location i).resolve_left zero)⟩
      have hc : H.ncard = 2 := halves.resolve_left (by omega)
      simp only [a, if_neg zero, ← Finset.sum_filter]
      have eq : (Finset.univ.filter fun p ↦ w p = 1/2) = H.toFinset := by ext p; simp [H]
      rw [eq, Finset.sum_const, ← Set.ncard_eq_toFinset_card', hc]
      norm_num
  · intro p
    rcases values p with zero | half | one
    · have hp : p ∈ Z ∪ R := Or.inl zero
      have simplify (j) : a j p = if j = E.symm ⟨p, hp⟩ then 1 else 0 := by
        by_cases matchPort : (E j).val = p
        · rw [if_pos ((only p hp j).mp matchPort)]
          simp [a, matchPort, zero]
        · rw [if_neg (fun hj ↦ matchPort ((only p hp j).mpr hj))]
          simp [a, matchPort, zero]
      simp [zero, simplify]
    · have hn : 0 < H.ncard := (Set.ncard_pos (Set.toFinite H)).mpr ⟨p, half⟩
      obtain ⟨r, hr⟩ := (Set.ncard_pos (Set.toFinite R)).mp (show 0 < R.ncard by omega)
      let i := E.symm ⟨r, Or.inr hr⟩
      have hi : (E i).val ∈ R := by simpa [i] using hr
      have simplify (j) : a j p = if j = i then 1/2 else 0 := by
        by_cases eq : j = i
        · exact (uniform i hi j p).mpr ⟨eq, half⟩ |>.trans (if_pos eq).symm
        · have zero : w (E j).val = 0 := by
            by_contra no
            exact eq ((uniform i hi j p).mp (by simp [a, no, half])).1
          have ne : (E j).val ≠ p := by
            intro e
            rw [e, half] at zero
            norm_num at zero
          simp [a, eq, zero, ne]
      simp [half, simplify]
      norm_num
    · have zero (j) : a j p = 0 := by
        by_cases hz : w (E j).val = 0
        · have ne : (E j).val ≠ p := by
            intro eq
            rw [eq, one] at hz
            norm_num at hz
          simp [a, hz, ne]
        · simp [a, hz, one]
      simp [one, zero]
  · by_cases empty : H.ncard = 0
    · have noHalf (p : P) : w p ≠ 1/2 := fun h ↦
        (Nat.ne_of_gt ((Set.ncard_pos (Set.toFinite H)).mpr ⟨p, h⟩)) empty
      refine Or.inl ⟨noHalf, fun i p ↦ ?_⟩
      simp only [a, if_neg (noHalf p)]
      split <;> (try split) <;> norm_num
    · obtain ⟨p, hp⟩ := (Set.ncard_pos (Set.toFinite R)).mp (show 0 < R.ncard by omega)
      let i := E.symm ⟨p, Or.inr hp⟩
      exact Or.inr ⟨i, uniform i (by simpa [i] using hp)⟩

private abbrev port {u v : V} (h : G.Adj u v) : FactorMatchingVertex G :=
  .inl ⟨u, ⟨v, h⟩⟩

private abbrev filler (v : V) (i : Fin ((G.neighborSet v).ncard - 2)) :
    FactorMatchingVertex G := .inr ⟨v, i⟩

private def owner : FactorMatchingVertex G → V
  | .inl p => p.1
  | .inr t => t.1

private theorem lift_half_walk (w : V → V → ℚ) (W : FactorMatchingVertex G → _ → ℚ)
    (symm : ∀ u v, w u v = w v u)
    (symmW : ∀ x y, W x y = W y x)
    (cross : ∀ u v (h : G.Adj u v), W (port h) (port h.symm) = w u v)
    (site : ∀ v, (∃ u, w v u = 1/2) → Fin ((G.neighborSet v).ncard - 2))
    (siteHalf : ∀ v (hv : ∃ u, w v u = 1/2) u (h : G.Adj v u), w v u = 1/2 →
      W (filler v (site v hv)) (port h) = 1/2)
    {a b : V} (p : G.Walk a b) (ha : ∃ u, w a u = 1/2) (hb : ∃ u, w b u = 1/2)
    (half : ∀ u v, s(u, v) ∈ p.edges → w u v = 1/2) :
    ∃ q : (factorMatchingGraph G).Walk (filler a (site a ha)) (filler b (site b hb)),
      q.length = 3 * p.length ∧
      (∀ x y, s(x, y) ∈ q.edges → W x y = 1/2) ∧
      (∀ x ∈ q.support, owner x ∈ p.support) ∧
      (∀ {x y} (h : G.Adj x y), port h ∈ q.support → s(x, y) ∈ p.edges) ∧
      (p.IsPath → q.IsPath) ∧
      (p.IsTrail → p.support.tail.Nodup → q.IsTrail ∧ q.support.tail.Nodup) ∧
      ∀ x y (e : G.Adj x y) (he : s(x, y) ∈ p.edges),
        s(port e, port e.symm) ∈ q.edges ∧
        s(filler x (site x ⟨y, half x y he⟩), port e) ∈ q.edges ∧
        s(filler y (site y ⟨x, (symm y x).trans (half x y he)⟩), port e.symm) ∈ q.edges := by
  induction p with
  | nil =>
    exact ⟨.nil, by simp, by simp, by simp [owner, filler], by simp, by simp, by simp, by simp⟩
  | @cons u v b e p ih =>
    have h : w u v = 1/2 := half u v (by simp)
    have h' : w v u = 1/2 := (symm v u).trans h
    let hv : ∃ t, w v t = 1/2 := ⟨u, h'⟩
    obtain ⟨q, len, qHalf, qSupp, qPorts, qPath, _, qCovers⟩ := ih hv hb
      (fun x y he ↦ half x y (List.mem_cons_of_mem _ he))
    let a₁ := filler u (site u ha)
    let a₂ := filler v (site v hv)
    have e₁ : (factorMatchingGraph G).Adj a₁ (port e) := rfl
    have e₂ : (factorMatchingGraph G).Adj (port e) (port e.symm) := rfl
    have e₃ : (factorMatchingGraph G).Adj (port e.symm) a₂ := rfl
    let r := Walk.cons e₂ (Walk.cons e₃ q)
    let Q := Walk.cons e₁ r
    have portsDistinct : port e ≠ port e.symm := fun eq ↦ e.ne (congrArg owner eq)
    have clean (path : p.IsPath) (no : s(u, v) ∉ p.edges) : r.IsPath := by
      have out : port e ∉ q.support := fun mem ↦ no (qPorts e mem)
      have back : port e.symm ∉ q.support := fun mem ↦ no (Sym2.eq_swap ▸ qPorts e.symm mem)
      rw [Walk.isPath_def]
      change (port e :: port e.symm :: q.support).Nodup
      simp only [List.nodup_cons, List.mem_cons, not_or]
      exact ⟨⟨portsDistinct, out⟩, back, (qPath path).support_nodup⟩
    refine ⟨Q, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [Q, r, Walk.length_cons, len]
      omega
    · intro x y he
      have transfer {r t : FactorMatchingVertex G} (eq : s(x, y) = s(r, t))
          (hh : W r t = 1/2) : W x y = 1/2 := by
        rcases Sym2.eq_iff.mp eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hh
        · exact (symmW _ _).trans hh
      simp only [Q, r, Walk.edges_cons, List.mem_cons] at he
      rcases he with he | he | he | he
      · exact transfer he (siteHalf u ha v e h)
      · exact transfer he ((cross u v e).trans h)
      · exact transfer he ((symmW _ _).trans (siteHalf v hv u e.symm h'))
      · exact qHalf x y he
    · intro x hx
      simp only [Q, r, Walk.support_cons, List.mem_cons] at hx ⊢
      rcases hx with rfl | rfl | rfl | hx
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr p.start_mem_support
      · exact Or.inr (qSupp x hx)
    · intro x y h hh
      simp only [Q, r, Walk.support_cons, List.mem_cons] at hh
      rcases hh with impossible | eq | eq | mem
      · exact Sum.noConfusion impossible
      · have same : x = u := congrArg owner eq
        have other : y = v := congrArg (fun z : FactorPort G ↦ z.2.val) (Sum.inl.inj eq)
        simp [same, other]
      · have same : x = v := congrArg owner eq
        have other : y = u := congrArg (fun z : FactorPort G ↦ z.2.val) (Sum.inl.inj eq)
        rw [same, other, Sym2.eq_swap]
        simp
      · exact List.mem_cons_of_mem _ (qPorts h mem)
    · intro path
      have hp := (Walk.cons_isPath_iff _ _).mp path
      have no := (Walk.cons_isTrail_iff e p).mp path.isTrail
      have hr := clean hp.1 no.2
      apply (Walk.cons_isPath_iff _ _).mpr
      refine ⟨hr, ?_⟩
      simp only [r, Walk.support_cons, List.mem_cons, not_or]
      exact ⟨by intro h; exact Sum.noConfusion h, by intro h; exact Sum.noConfusion h,
        fun mem ↦ hp.2 (qSupp a₁ mem)⟩
    · intro trail nodup
      have no := ((Walk.cons_isTrail_iff e p).mp trail).2
      have hr := clean ((Walk.isPath_def p).mpr nodup) no
      refine ⟨(Walk.cons_isTrail_iff _ _).mpr ⟨hr.isTrail, ?_⟩, hr.support_nodup⟩
      simp only [r, Walk.edges_cons, List.mem_cons, not_or]
      refine ⟨?_, ?_, fun mem ↦ no (qPorts e (q.snd_mem_support_of_mem_edges mem))⟩
      · intro eq
        rcases Sym2.eq_iff.mp eq with ⟨h, _⟩ | ⟨h, _⟩ <;> exact Sum.noConfusion h
      · intro eq
        rcases Sym2.eq_iff.mp eq with ⟨h, _⟩ | ⟨_, h⟩
        · exact Sum.noConfusion h
        · exact portsDistinct h
    · intro x y adj he
      have headOrTail : s(x, y) = s(u, v) ∨ s(x, y) ∈ p.edges := List.mem_cons.mp he
      rcases headOrTail with eq | mem
      · rcases Sym2.eq_iff.mp eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨by simp [Q, r], by simp [Q, r, a₁], by simp [Q, r, a₂, Sym2.eq_swap]⟩
        · exact ⟨by simp [Q, r, Sym2.eq_swap], by simp [Q, r, a₂, Sym2.eq_swap],
            by simp [Q, r, a₁]⟩
      · obtain ⟨crossEdge, fromEdge, toEdge⟩ := qCovers x y adj mem
        exact ⟨by simp [Q, r, crossEdge], by simp [Q, r, fromEdge], by simp [Q, r, toEdge]⟩

/-- A half-integral two-factor with disjoint half-weight cycles lifts to a
half-integral fractional perfect matching. The cross-port weights are unchanged,
and within a group every half-weight port uses the same filler. -/
theorem lift_half_integral_two_factor [Fintype V]
    (w : V → V → ℚ) (symm : ∀ u v, w u v = w v u)
    (off : ∀ u v, ¬ G.Adj u v → w u v = 0)
    (values : ∀ u v, w u v = 0 ∨ w u v = 1/2 ∨ w u v = 1)
    (rows : ∀ u, ∑ v, w u v = 2)
    {n : ℕ} {base : Fin n → V} (C : ∀ i, G.Walk (base i) (base i))
    (cycles : ∀ i, (C i).IsCycle)
    (apart : ∀ i j, i ≠ j → (C i).support.Disjoint (C j).support)
    (half : ∀ u v, w u v = 1/2 ↔ ∃ i, s(u, v) ∈ (C i).edges) :
    ∃ W : FactorMatchingVertex G → FactorMatchingVertex G → ℚ,
      (∀ x y, W x y = W y x) ∧
      (∀ x y, ¬ (factorMatchingGraph G).Adj x y → W x y = 0) ∧
      (∀ x y, W x y = 0 ∨ W x y = 1/2 ∨ W x y = 1) ∧
      (∀ x, ∑ y, W x y = 1) ∧
      (∀ u v (h : G.Adj u v), W (port h) (port h.symm) = w u v) ∧
      (∀ v, ((∀ u : G.neighborSet v, w v u ≠ 1/2) ∧
              ∀ i (u : G.neighborSet v), W (filler v i) (port u.property) ≠ 1/2) ∨
        ∃ i, ∀ j (u : G.neighborSet v),
          W (filler v j) (port u.property) = 1/2 ↔ j = i ∧ w v u = 1/2) ∧
      ∃ (liftBase : Fin n → FactorMatchingVertex G)
        (Q : ∀ i, (factorMatchingGraph G).Walk (liftBase i) (liftBase i)),
        (∀ i, (Q i).IsCycle ∧ (Q i).length = 3 * (C i).length ∧
          (∀ x ∈ (Q i).support, owner x ∈ (C i).support) ∧
          ∀ u v (h : G.Adj u v),
            s(port h, port h.symm) ∈ (Q i).edges ↔ s(u, v) ∈ (C i).edges) ∧
        (∀ i j, i ≠ j → (Q i).support.Disjoint (Q j).support) ∧
        ∀ x y, W x y = 1/2 ↔ ∃ i, s(x, y) ∈ (Q i).edges := by
  classical
  have halfCount (v : V) :
      {u : G.neighborSet v | w v u = 1/2}.ncard = 0 ∨
        {u : G.neighborSet v | w v u = 1/2}.ncard = 2 := by
    let H : Set (G.neighborSet v) := {u | w v u = 1/2}
    change H.ncard = 0 ∨ H.ncard = 2
    by_cases on : ∃ i, v ∈ (C i).support
    · obtain ⟨i, hi⟩ := on
      let S := (C i).toSubgraph.neighborSet v
      have equiv : H ≃ S :=
        { toFun := fun u ↦ ⟨u.val.val, by
            obtain ⟨j, edge⟩ := (half v u.val).mp u.property
            have eq : i = j := by
              by_contra ne
              exact List.disjoint_left.mp (apart i j ne) hi
                ((C j).fst_mem_support_of_mem_edges edge)
            subst j
            exact Subgraph.mem_edgeSet.mp ((C i).mem_edges_toSubgraph.mpr edge)⟩
          invFun := fun u ↦ ⟨⟨u.val, (C i).toSubgraph.adj_sub u.property⟩,
            (half v u.val).mpr ⟨i, (C i).mem_edges_toSubgraph.mp
              (Subgraph.mem_edgeSet.mpr u.property)⟩⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      exact Or.inr ((Nat.card_congr equiv).trans
        ((cycles i).ncard_neighborSet_toSubgraph_eq_two hi))
    · left
      have empty : H = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun u hu ↦ by
        obtain ⟨i, edge⟩ := (half v u.val).mp hu
        exact on ⟨i, (C i).fst_mem_support_of_mem_edges edge⟩
      simp [empty]
  have localRows (v : V) : ∑ u : G.neighborSet v, w v u = 2 := by
    rw [← rows v]
    have eq := Fintype.sum_subtype_add_sum_subtype (fun u : V ↦ G.Adj v u) (w v)
    have zero : ∑ u : {u : V // ¬ G.Adj v u}, w v u = 0 :=
      Finset.sum_eq_zero fun u _ ↦ off v u u.property
    rw [zero, add_zero] at eq
    exact eq
  have allocation (v : V) :=
    complete_port_group (fun u : G.neighborSet v ↦ w v u)
      (fun u ↦ values v u) (localRows v) (halfCount v)
  choose a aValues aRows aCols aHalf using allocation
  let rev (p : FactorPort G) : FactorPort G := ⟨p.2.val, ⟨p.1, p.2.property.symm⟩⟩
  have revRev (p : FactorPort G) : rev (rev p) = p := by cases p; rfl
  let inner (p : FactorPort G) (t : Σ v, Fin ((G.neighborSet v).ncard - 2)) : ℚ :=
    if h : t.1 = p.1 then a t.1 t.2 ⟨p.2.val, h.symm ▸ p.2.property⟩ else 0
  let W : FactorMatchingVertex G → FactorMatchingVertex G → ℚ
    | .inl p, .inl q => if q = rev p then w p.1 p.2 else 0
    | .inl p, .inr t | .inr t, .inl p => inner p t
    | .inr _, .inr _ => 0
  have innerSame (v : V) (u : G.neighborSet v) (i : Fin ((G.neighborSet v).ncard - 2)) :
      inner ⟨v, u⟩ ⟨v, i⟩ = a v i u := by simp [inner]
  have innerOff (p : FactorPort G) (t : Σ v, Fin ((G.neighborSet v).ncard - 2))
      (no : t.1 ≠ p.1) : inner p t = 0 := by simp [inner, no]
  have innerValues (p : FactorPort G) (t : Σ v, Fin ((G.neighborSet v).ncard - 2)) :
      inner p t = 0 ∨ inner p t = 1/2 ∨ inner p t = 1 := by
    unfold inner
    split
    · exact aValues _ _ _
    · exact Or.inl rfl
  have symmW : ∀ x y, W x y = W y x := by
    rintro (p | t) (q | s)
    · change (if q = rev p then w p.1 p.2 else 0) = if p = rev q then w q.1 q.2 else 0
      by_cases eq : q = rev p
      · subst q
        simpa only [revRev, if_pos rfl] using symm p.1 p.2
      · rw [if_neg eq, if_neg (fun h ↦ eq (by rw [h, revRev]))]
    · rfl
    · rfl
    · rfl
  have cross (u v) (h : G.Adj u v) : W (port h) (port h.symm) = w u v := by
    change (if ⟨v, ⟨u, h.symm⟩⟩ = rev ⟨u, ⟨v, h⟩⟩ then w u v else 0) = w u v
    rw [if_pos rfl]
  refine ⟨W, symmW, ?_, ?_, ?_, cross, ?_, ?_⟩
  · rintro (p | t) (q | s) no
    · exact if_neg (fun h ↦ no h.symm)
    · exact innerOff p s (fun h ↦ no h.symm)
    · exact innerOff q t (fun h ↦ no h.symm)
    · rfl
  · rintro (p | t) (q | s)
    · by_cases eq : q = rev p
      · simpa only [W, if_pos eq] using values p.1 p.2
      · exact Or.inl (if_neg eq)
    · exact innerValues p s
    · exact innerValues q t
    · exact Or.inl rfl
  · rintro (⟨v, u⟩ | ⟨v, i⟩)
    · rw [Fintype.sum_sum_type]
      change (∑ q : FactorPort G, if q = rev ⟨v, u⟩ then w v u else 0) +
        (∑ t, inner ⟨v, u⟩ t) = 1
      have same : (∑ t, inner ⟨v, u⟩ t) = ∑ i, a v i u := by
        rw [Fintype.sum_sigma]
        rw [Finset.sum_eq_single v]
        · exact Finset.sum_congr rfl fun j _ ↦ innerSame v u j
        · exact fun t _ ne ↦ Finset.sum_eq_zero fun j _ ↦ innerOff ⟨v, u⟩ ⟨t, j⟩ ne
        · simp
      simpa [same] using aCols v u
    · rw [Fintype.sum_sum_type]
      change (∑ p, inner p ⟨v, i⟩) + (∑ _ : Σ v, Fin ((G.neighborSet v).ncard - 2), 0) = 1
      rw [Finset.sum_const_zero, add_zero, Fintype.sum_sigma]
      rw [Finset.sum_eq_single v]
      · simpa only [innerSame] using aRows v i
      · exact fun t _ ne ↦ Finset.sum_eq_zero fun u _ ↦ innerOff ⟨t, u⟩ ⟨v, i⟩ ne.symm
      · simp
  · intro v
    change ((∀ u : G.neighborSet v, w v u ≠ 1/2) ∧
        ∀ i u, inner ⟨v, u⟩ ⟨v, i⟩ ≠ 1/2) ∨
      ∃ i, ∀ j u, inner ⟨v, u⟩ ⟨v, j⟩ = 1/2 ↔ j = i ∧ w v u = 1/2
    simp only [innerSame]
    exact aHalf v
  · have siteExists (v : V) (hv : ∃ u, w v u = 1/2) :
        ∃ i, ∀ j (u : G.neighborSet v),
          W (filler v j) (port u.property) = 1/2 ↔ j = i ∧ w v u = 1/2 := by
      rcases aHalf v with none | ⟨i, hi⟩
      · obtain ⟨u, hu⟩ := hv
        have adj : G.Adj v u := by
          by_contra no
          rw [off v u no] at hu
          norm_num at hu
        exact (none.1 ⟨u, adj⟩ hu).elim
      · exact ⟨i, fun j u ↦ by
          change inner ⟨v, u⟩ ⟨v, j⟩ = 1/2 ↔ _
          rw [innerSame, hi]⟩
    choose site siteHalf using siteExists
    have opened (i : Fin n) : ∃ u, w (base i) u = 1/2 := by
      have adj := (C i).toSubgraph_adj_snd (cycles i).not_nil
      exact ⟨_, (half _ _).mpr ⟨i, (C i).mem_edges_toSubgraph.mp
        (Subgraph.mem_edgeSet.mpr adj)⟩⟩
    choose Q len edges supp ports paths trails allEdges using fun i ↦
      lift_half_walk w W symm symmW cross site
        (fun v hv u e hu ↦ (siteHalf v hv _ ⟨u, e⟩).mpr ⟨rfl, hu⟩)
        (C i) (opened i) (opened i)
        (fun x y e ↦ (half x y).mpr ⟨i, e⟩)
    refine ⟨_, Q, ?_, (fun i j ne ↦
      List.disjoint_left.mpr fun x hx hy ↦
        List.disjoint_left.mp (apart i j ne) (supp i x hx) (supp j x hy)), ?_⟩
    · intro i
      have h := (Walk.isCycle_def (C i)).mp (cycles i)
      obtain ⟨trail, nodup⟩ := trails i h.1 h.2.2
      refine ⟨(Walk.isCycle_def (Q i)).mpr ⟨trail, ?_, nodup⟩, len i, supp i, ?_⟩
      · intro eq
        have length := len i
        rw [eq, Walk.length_nil] at length
        have := (cycles i).three_le_length
        omega
      · intro u v h
        exact ⟨fun e ↦ ports i h ((Q i).fst_mem_support_of_mem_edges e),
          fun e ↦ (allEdges i u v h e).1⟩
    · have coversInner (p : FactorPort G) (t : Σ v, Fin ((G.neighborSet v).ncard - 2))
          (hh : inner p t = 1/2) : ∃ i, s(Sum.inr t, Sum.inl p) ∈ (Q i).edges := by
        obtain ⟨v, u⟩ := p
        obtain ⟨x, j⟩ := t
        by_cases eq : x = v
        · subst x
          rcases aHalf v with none | ⟨k, hk⟩
          · exact (none.2 j u ((innerSame v u j) ▸ hh)).elim
          · have hu := ((hk j u).mp ((innerSame v u j) ▸ hh)).2
            have same := ((siteHalf v ⟨u, hu⟩ j u).mp hh).1
            obtain ⟨i, hi⟩ := (half v u).mp hu
            exact ⟨i, same.symm ▸ (allEdges i v u u.property hi).2.1⟩
        · exact (by rw [innerOff ⟨v, u⟩ ⟨x, j⟩ eq] at hh; norm_num at hh)
      intro x y
      refine ⟨?_, fun ⟨i, hi⟩ ↦ edges i x y hi⟩
      rintro hh
      rcases x with p | t <;> rcases y with q | s
      · change (if q = rev p then w p.1 p.2 else 0) = 1/2 at hh
        split_ifs at hh with eq
        · subst q
          obtain ⟨i, hi⟩ := (half p.1 p.2).mp hh
          exact ⟨i, (allEdges i p.1 p.2 p.2.property hi).1⟩
        · norm_num at hh
      · rw [Sym2.eq_swap]
        exact coversInner p s hh
      · exact coversInner q t hh
      · change (0 : ℚ) = 1/2 at hh
        norm_num at hh

section Augmentation

variable {K : SimpleGraph V} [Fintype V]

/-- A fractional perfect matching with `n` half-weight odd cycles can lose
two of the cycles if an integral matching misses fewer than `n` vertices. -/
theorem eliminate_two_half_cycles_of_smaller_matching_deficit
    (w : V → V → ℚ) (symm : ∀ u v, w u v = w v u)
    (off : ∀ u v, ¬ K.Adj u v → w u v = 0)
    (values : ∀ u v, w u v = 0 ∨ w u v = 1/2 ∨ w u v = 1)
    (rows : ∀ u, ∑ v, w u v = 1)
    {n : ℕ} {base : Fin n → V} (C : ∀ k, K.Walk (base k) (base k))
    (odd : ∀ k, (C k).IsCycle ∧ Odd (C k).length)
    (apart : ∀ k l, k ≠ l → (C k).support.Disjoint (C l).support)
    (half : ∀ u v, w u v = 1/2 ↔ ∃ k, s(u, v) ∈ (C k).edges)
    (N : K.Subgraph) (hn : N.IsMatching) (fewer : Fintype.card V - N.verts.ncard < n) :
    ∃ (i j : Fin n), i ≠ j ∧
      ∃ w' : V → V → ℚ, (∀ u v, w' u v = w' v u) ∧
        (∀ u v, ¬ K.Adj u v → w' u v = 0) ∧
        (∀ u v, w' u v = 0 ∨ w' u v = 1/2 ∨ w' u v = 1) ∧
        (∀ u, ∑ v, w' u v = 1) ∧
        ∀ u v, w' u v = 1/2 ↔ ∃ k, k ≠ i ∧ k ≠ j ∧ s(u, v) ∈ (C k).edges := by
  classical
  have uniqueCycle {k l : Fin n} {x : V} (hk : x ∈ (C k).support)
      (hl : x ∈ (C l).support) : k = l := by
    by_contra ne
    exact List.disjoint_left.mp (apart k l ne) hk hl
  have oneOnly {x y : V} (h : w x y = 1) : ∀ z, z ≠ y → w x z = 0 := by
    let f (z : V) : ℚ := if z = y then 1 else 0
    have le (z : V) : f z ≤ w x z := by
      by_cases eq : z = y
      · simp [f, eq, h]
      · rcases values x z with e | e | e <;> simp [f, eq, e]
    have total : ∑ z, f z = 1 := by simp [f]
    have eq := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (fun z _ ↦ le z)).mp
      (total.trans (rows x).symm)
    exact fun z ne ↦ (eq z (Finset.mem_univ z)).symm.trans (if_neg ne)
  have oneOff {x : V} : (∃ y, w x y = 1) ↔ ∀ k, x ∉ (C k).support := by
    constructor
    · rintro ⟨y, hy⟩ k hx
      have two := (odd k).1.ncard_neighborSet_toSubgraph_eq_two hx
      obtain ⟨z, hz⟩ := (Set.ncard_pos (Set.toFinite _)).mp (show
        0 < ((C k).toSubgraph.neighborSet x).ncard by omega)
      have h := (half x z).mpr ⟨k, (C k).mem_edges_toSubgraph.mp (Subgraph.mem_edgeSet.mpr hz)⟩
      by_cases eq : z = y
      · rw [eq, hy] at h
        norm_num at h
      · rw [oneOnly hy z eq] at h
        norm_num at h
    · intro no
      by_contra! empty
      have zero (y : V) : w x y = 0 := by
        rcases values x y with h | h | h
        · exact h
        · obtain ⟨k, e⟩ := (half x y).mp h
          exact (no k ((C k).fst_mem_support_of_mem_edges e)).elim
        · exact (empty y h).elim
      have h := rows x
      simp [zero] at h
  let I : K.Subgraph :=
    { verts := {x | ∃ y, w x y = 1}
      Adj := fun x y ↦ w x y = 1
      adj_sub := fun {x y} h ↦ by
        by_contra no
        rw [off x y no] at h
        norm_num at h
      edge_vert := fun h ↦ ⟨_, h⟩
      symm := fun x y h ↦ (symm y x).trans h }
  have iMatch : I.IsMatching := by
    rintro x ⟨y, hy⟩
    refine ⟨y, hy, fun z hz ↦ ?_⟩
    by_contra ne
    have : w x z = 1 := hz
    rw [oneOnly hy z ne] at this
    norm_num at this
  choose B bm bv bl using fun k ↦
    odd_cycle_matching_avoiding_vertex (C k) (odd k).1 (odd k).2 (C k).start_mem_support
  let U : K.Subgraph := ⨆ k, B k
  have uMatch : U.IsMatching := Subgraph.IsMatching.iSup bm (by
    intro i j ne
    rw [(bm i).support_eq_verts, (bm j).support_eq_verts, bv i, bv j]
    exact Set.disjoint_left.mpr fun _ hi hj ↦ List.disjoint_left.mp (apart i j ne) hi.1 hj.1)
  have uVerts (x : V) : x ∈ U.verts ↔ ∃ k, x ∈ (C k).support ∧ x ≠ base k := by
    simp only [U, Subgraph.verts_iSup, Set.mem_iUnion, bv, Set.mem_setOf_eq]
  let M := I ⊔ U
  have mMatch : M.IsMatching := iMatch.sup uMatch (by
    rw [iMatch.support_eq_verts, uMatch.support_eq_verts]
    exact Set.disjoint_left.mpr fun x hi hu ↦ by
      obtain ⟨k, hk, _⟩ := (uVerts x).mp hu
      exact oneOff.mp hi k hk)
  have missed (x : V) : x ∉ M.verts ↔ x ∈ Set.range base := by
    constructor
    · intro no
      have on : ∃ k, x ∈ (C k).support := by
        by_contra! empty
        exact no (Or.inl (oneOff.mpr empty))
      obtain ⟨k, hk⟩ := on
      refine ⟨k, ?_⟩
      by_contra ne
      exact no (Or.inr ((uVerts x).mpr ⟨k, hk, Ne.symm ne⟩))
    · rintro ⟨k, rfl⟩ (hi | hu)
      · exact oneOff.mp hi k (C k).start_mem_support
      · obtain ⟨l, hl, ne⟩ := (uVerts _).mp hu
        exact ne (congrArg base (uniqueCycle (C k).start_mem_support hl))
  have cardMissed : M.vertsᶜ.ncard = n := by
    have eq : M.vertsᶜ = Set.range base := Set.ext missed
    have inj : Function.Injective base := fun k l eq ↦
      uniqueCycle (C k).start_mem_support (eq.symm ▸ (C l).start_mem_support)
    rw [eq, Set.ncard_range_of_injective inj, Nat.card_fin]
  have more : M.verts.ncard < N.verts.ncard := by
    have total := Set.ncard_add_ncard_compl M.verts
    rw [cardMissed, Nat.card_eq_fintype_card] at total
    omega
  let D := M.spanningCoe ⊔ N.spanningCoe
  obtain ⟨alt, a, b, p, ne, ha, hb, path⟩ := exists_alternating_path_of_larger_matching M N
    mMatch hn more
  obtain ⟨i, rfl⟩ := (missed a).mp ha
  obtain ⟨j, rfl⟩ := (missed b).mp hb
  let label (x : V) : Option (Fin n) :=
    if h : ∃ k, x ∈ (C k).support then some h.choose else none
  have labeled (x : V) (k : Fin n) : label x = some k ↔ x ∈ (C k).support := by
    by_cases h : ∃ l, x ∈ (C l).support
    · simp only [label, dif_pos h, Option.some.injEq]
      exact ⟨fun e ↦ e ▸ h.choose_spec, fun hk ↦ uniqueCycle h.choose_spec hk⟩
    · simp [label, h, show x ∉ (C k).support from fun hk ↦ h ⟨k, hk⟩]
  obtain ⟨x, y, r, k, l, sub, kl, lx, ly, clear⟩ :=
    walk_exists_segment_between_distinct_labels label p
      ((labeled _ i).mpr (C i).start_mem_support) ((labeled _ j).mpr (C j).start_mem_support)
      (fun eq ↦ ne (congrArg base eq))
  have noLabel (z : V) (hz : z ∈ r.support) (zx : z ≠ x) (zy : z ≠ y) :
      ∀ t, z ∉ (C t).support := by
    intro t ht
    have wrong := (labeled z t).mpr ht
    rw [clear z hz zx zy] at wrong
    contradiction
  have xk := (labeled x k).mp lx
  have yl := (labeled y l).mp ly
  have xy : x ≠ y := fun eq ↦ kl (uniqueCycle xk (eq.symm ▸ yl))
  have confinement {z t : V} {s : Fin n} (zs : z ∈ (C s).support) (edge : M.Adj z t) :
      t ∈ (C s).support := by
    rcases edge with hi | hu
    · exact (oneOff.mp (I.edge_vert hi) s zs).elim
    · obtain ⟨a, ha⟩ := Subgraph.iSup_adj.mp hu
      have e := (C a).mem_edges_toSubgraph.mp (Subgraph.mem_edgeSet.mpr ((bl a).2 ha))
      have eq := uniqueCycle zs ((C a).fst_mem_support_of_mem_edges e)
      exact eq.symm ▸ (C a).snd_mem_support_of_mem_edges e
  have firstLast {z t : V} {s : Fin n} (zs : z ∈ (C s).support)
      (tz : t ∈ r.support) (ends : t = x ∨ t = y → t ∉ (C s).support) :
      ¬ M.Adj z t := by
    intro e
    have ht := confinement zs e
    by_cases hit : t = x ∨ t = y
    · exact ends hit ht
    · exact noLabel t tz (fun eq ↦ hit (Or.inl eq)) (fun eq ↦ hit (Or.inr eq)) s ht
  have first : ¬ M.Adj x (r.getVert 1) := by
    have pos : 0 < r.length := Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne xy)
    have adj := r.adj_getVert_succ (i := 0) pos
    rw [Walk.getVert_zero] at adj
    apply firstLast xk (r.getVert_mem_support _)
    rintro (eq | eq)
    · exact (adj.ne eq.symm).elim
    · exact eq.symm ▸ List.disjoint_left.mp (apart l k kl.symm) yl
  have last : ¬ M.Adj (r.getVert (r.length - 1)) y := by
    have pos : 0 < r.length := Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne xy)
    have adj := r.adj_getVert_succ (i := r.length - 1) (by omega)
    rw [show r.length - 1 + 1 = r.length by omega, r.getVert_length] at adj
    intro e
    apply firstLast yl (r.getVert_mem_support _) _ (M.symm e)
    rintro (eq | eq)
    · exact eq.symm ▸ List.disjoint_left.mp (apart k l kl) xk
    · exact (adj.ne eq).elim
  obtain ⟨oddLen, partners⟩ :=
    alternating_path_odd_and_internal_partners alt r (Walk.isPath_of_isSubwalk sub path) xy first last
  have le : D ≤ K := sup_le (fun _ _ h ↦ M.adj_sub h) (fun _ _ h ↦ N.adj_sub h)
  let q := r.mapLe le
  have suppEq : q.support = r.support := by simp [q, Walk.mapLe, Walk.support_map]
  have pth : q.IsPath := by
    rw [Walk.isPath_def, suppEq]
    exact (Walk.isPath_of_isSubwalk sub path).support_nodup
  have len : Odd q.length := by simpa [q, Walk.mapLe] using oddLen
  have partnerWeight (z : V) (hz : z ∈ r.support) (zx : z ≠ x) (zy : z ≠ y) :
      ∃ t ∈ r.support, w z t = 1 := by
    obtain ⟨t, ht, e⟩ := partners z hz zx zy
    refine ⟨t, ht, ?_⟩
    rcases (show M.Adj z t from e) with hi | hu
    · exact hi
    · obtain ⟨s, hs⟩ := Subgraph.iSup_adj.mp hu
      exact (noLabel z hz zx zy s ((C s).mem_verts_toSubgraph.mp ((bl s).1 ((B s).edge_vert hs)))).elim
  refine ⟨k, l, kl, eliminate_two_half_cycles_along_odd_path
    w symm off values rows C odd apart half kl q xk yl pth len ?_ ?_⟩
  · simpa only [suppEq] using noLabel
  · simpa only [suppEq] using partnerWeight

end Augmentation

/-- The cross-port restriction of a fractional perfect matching has weighted
degree two at every original vertex. -/
theorem project_half_integral_perfect_matching [Fintype V]
    (min : ∀ v, 2 ≤ (G.neighborSet v).ncard)
    (W : FactorMatchingVertex G → FactorMatchingVertex G → ℚ)
    (symm : ∀ x y, W x y = W y x)
    (off : ∀ x y, ¬ (factorMatchingGraph G).Adj x y → W x y = 0)
    (values : ∀ x y, W x y = 0 ∨ W x y = 1/2 ∨ W x y = 1)
    (rows : ∀ x, ∑ y, W x y = 1) :
    ∃ w : V → V → ℚ, (∀ u v, w u v = w v u) ∧
      (∀ u v, ¬ G.Adj u v → w u v = 0) ∧
      (∀ u v, w u v = 0 ∨ w u v = 1/2 ∨ w u v = 1) ∧
      (∀ u, ∑ v, w u v = 2) ∧
      ∀ u v (h : G.Adj u v), w u v = W (port h) (port h.symm) := by
  classical
  let w (u v : V) : ℚ := if h : G.Adj u v then W (port h) (port h.symm) else 0
  have restrict (u v : V) (h : G.Adj u v) : w u v = W (port h) (port h.symm) := dif_pos h
  have wOff (u v : V) (h : ¬ G.Adj u v) : w u v = 0 := dif_neg h
  refine ⟨w, ?_, wOff, ?_, ?_, restrict⟩
  · intro u v
    by_cases h : G.Adj u v
    · rw [restrict u v h, restrict v u h.symm, symm]
    · rw [wOff u v h, wOff v u (fun e ↦ h e.symm)]
  · intro u v
    by_cases h : G.Adj u v
    · rw [restrict u v h]
      exact values _ _
    · exact Or.inl (wOff u v h)
  · intro v
    let P := G.neighborSet v
    let F := Fin ((G.neighborSet v).ncard - 2)
    have rowPort (u : P) : w v u + ∑ i : F, W (port u.property) (filler v i) = 1 := by
      have eq := rows (port u.property)
      rw [Fintype.sum_sum_type] at eq
      have cross : (∑ q : FactorPort G, W (port u.property) (.inl q)) = w v u := by
        let q : FactorPort G := ⟨u.val, ⟨v, u.property.symm⟩⟩
        rw [Finset.sum_eq_single q, restrict v u u.property]
        · exact fun t _ ne ↦ off _ _ (fun e ↦ ne
            (show q = t from e).symm)
        · simp
      have inside : (∑ t : Σ v, Fin ((G.neighborSet v).ncard - 2),
          W (port u.property) (.inr t)) = ∑ i : F, W (port u.property) (filler v i) := by
        rw [Fintype.sum_sigma, Finset.sum_eq_single v]
        · exact fun t _ ne ↦ Finset.sum_eq_zero fun j _ ↦ off _ _
            (fun e ↦ ne (show v = t from e).symm)
        · simp
      -- The dependent sums are written over the same sigma types as in the graph.
      simpa only [cross, inside] using eq
    have rowFiller (i : F) : ∑ u : P, W (port u.property) (filler v i) = 1 := by
      have eq := rows (filler v i)
      rw [Fintype.sum_sum_type] at eq
      have zero : (∑ t : Σ v, Fin ((G.neighborSet v).ncard - 2), W (filler v i) (.inr t)) = 0 :=
        Finset.sum_eq_zero fun t _ ↦ off _ _ id
      rw [zero, add_zero, Fintype.sum_sigma, Finset.sum_eq_single v] at eq
      · simpa only [symm (filler v i)] using eq
      · exact fun t _ ne ↦ Finset.sum_eq_zero fun u _ ↦ off _ _ ne
      · simp
    have all := congrArg (fun f : P → ℚ ↦ ∑ u, f u) (funext rowPort)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one] at all
    rw [Finset.sum_comm (s := (Finset.univ : Finset P)) (t := (Finset.univ : Finset F))] at all
    simp only [rowFiller, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, ← Nat.card_eq_fintype_card, F, Nat.card_fin] at all
    have hs := Fintype.sum_subtype_add_sum_subtype (fun u : V ↦ G.Adj v u) (w v)
    have zero : ∑ u : {u : V // ¬ G.Adj v u}, w v u = 0 :=
      Finset.sum_eq_zero fun u _ ↦ wOff v u u.property
    rw [zero, add_zero] at hs
    rw [← hs]
    change (∑ u : P, w v u) = 2
    change (∑ u : P, w v u) + (((G.neighborSet v).ncard - 2 : ℕ) : ℚ) =
      ((G.neighborSet v).ncard : ℚ) at all
    rw [Nat.cast_sub (min v)] at all
    norm_num at all
    linarith only [all]

/-- A half-integral fractional two-factor whose half-weight edges form exactly
`n` vertex-disjoint simple odd cycles. -/
def HasHalfIntegralTwoFactorWithOddCycles [Fintype V] (G : SimpleGraph V) (n : ℕ) : Prop :=
  ∃ w : V → V → ℚ, (∀ u v, w u v = w v u) ∧
    (∀ u v, ¬ G.Adj u v → w u v = 0) ∧
    (∀ u v, w u v = 0 ∨ w u v = 1/2 ∨ w u v = 1) ∧
    (∀ u, ∑ v, w u v = 2) ∧
    ∃ (base : Fin n → V) (C : ∀ k, G.Walk (base k) (base k)),
      (∀ k, (C k).IsCycle ∧ Odd (C k).length) ∧
      (∀ k l, k ≠ l → (C k).support.Disjoint (C l).support) ∧
      ∀ u v, w u v = 1/2 ↔ ∃ k, s(u, v) ∈ (C k).edges

private theorem half_factor_after_removing_two_cycles [Fintype V]
    {n : ℕ} {base : Fin n → V} (C : ∀ k, G.Walk (base k) (base k))
    (odd : ∀ k, (C k).IsCycle ∧ Odd (C k).length)
    (apart : ∀ k l, k ≠ l → (C k).support.Disjoint (C l).support)
    {i j : Fin n} (ne : i ≠ j)
    (w : V → V → ℚ) (symm : ∀ u v, w u v = w v u)
    (off : ∀ u v, ¬ G.Adj u v → w u v = 0)
    (values : ∀ u v, w u v = 0 ∨ w u v = 1/2 ∨ w u v = 1)
    (rows : ∀ u, ∑ v, w u v = 2)
    (half : ∀ u v, w u v = 1/2 ↔ ∃ k, k ≠ i ∧ k ≠ j ∧ s(u, v) ∈ (C k).edges) :
    2 ≤ n ∧ HasHalfIntegralTwoFactorWithOddCycles G (n - 2) := by
  classical
  let R : Set (Fin n) := ({i, j} : Set (Fin n))ᶜ
  have pairCard : ({i, j} : Set (Fin n)).ncard = 2 := Set.ncard_pair ne
  have sizeR := Set.ncard_add_ncard_compl ({i, j} : Set (Fin n))
  rw [pairCard, Nat.card_fin] at sizeR
  change 2 + R.ncard = n at sizeR
  have e : Fin (n - 2) ≃ R := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]
    change n - 2 = R.ncard
    omega)
  let index (k : Fin (n - 2)) := (e k).val
  have injective : Function.Injective index := fun _ _ eq ↦ e.injective (Subtype.ext eq)
  refine ⟨by omega, w, symm, off, values, rows, base ∘ index, (fun k ↦ C (index k)),
    (fun k ↦ odd (index k)), (fun k l kl ↦ apart (index k) (index l) (fun h ↦ kl (injective h))),
    ?_⟩
  intro u v
  rw [half]
  constructor
  · rintro ⟨k, ki, kj, edge⟩
    let t : R := ⟨k, by simpa [R] using And.intro ki kj⟩
    refine ⟨e.symm t, ?_⟩
    have eq : index (e.symm t) = k := congrArg Subtype.val (e.apply_symm_apply t)
    change s(u, v) ∈ (C (index (e.symm t))).edges
    rwa [eq]
  · rintro ⟨k, edge⟩
    have mem : index k ∈ R := (e k).property
    have h : index k ≠ i ∧ index k ≠ j := by
      simpa only [R, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] using mem
    exact ⟨index k, h.1, h.2, edge⟩

/-- After lifting to the port–filler graph, augmentation consumes two cycles;
restriction to the cross-port edges carries precisely the surviving cycles back. -/
theorem reduce_half_integral_two_factor_odd_cycle_count [Fintype V]
    (min : ∀ v, 2 ≤ (G.neighborSet v).ncard) {n : ℕ}
    (feasible : HasHalfIntegralTwoFactorWithOddCycles G n)
    (N : (factorMatchingGraph G).Subgraph) (hn : N.IsMatching)
    (fewer : Nat.card {z : FactorMatchingVertex G // z ∉ N.verts} < n) :
    2 ≤ n ∧ HasHalfIntegralTwoFactorWithOddCycles G (n - 2) := by
  classical
  obtain ⟨w, symm, off, values, rows, base, C, odd, apart, half⟩ := feasible
  obtain ⟨W, Symm, Off, Values, Rows, _, _, liftBase, Q, lifts, qApart, qHalf⟩ :=
    lift_half_integral_two_factor w symm off values rows C (fun k ↦ (odd k).1) apart half
  have qOdd (k : Fin n) : (Q k).IsCycle ∧ Odd (Q k).length := by
    refine ⟨(lifts k).1, ?_⟩
    rw [(lifts k).2.1]
    exact (show Odd (3 : ℕ) by decide).mul (odd k).2
  have size := Set.ncard_add_ncard_compl N.verts
  rw [Nat.card_eq_fintype_card] at size
  change N.verts.ncard + Nat.card {z : FactorMatchingVertex G // z ∉ N.verts} = _ at size
  obtain ⟨i, j, ne, W', Symm', Off', Values', Rows', qHalf'⟩ :=
    eliminate_two_half_cycles_of_smaller_matching_deficit W Symm Off Values Rows Q qOdd
      qApart qHalf N hn (by omega)
  obtain ⟨w', symm', off', values', rows', cross'⟩ :=
    project_half_integral_perfect_matching min W' Symm' Off' Values' Rows'
  apply half_factor_after_removing_two_cycles C odd apart ne w' symm' off' values' rows'
  intro u v
  by_cases adj : G.Adj u v
  · rw [cross' u v adj, qHalf']
    constructor
    · exact fun ⟨k, ki, kj, edge⟩ ↦ ⟨k, ki, kj, ((lifts k).2.2.2 u v adj).mp edge⟩
    · exact fun ⟨k, ki, kj, edge⟩ ↦ ⟨k, ki, kj, ((lifts k).2.2.2 u v adj).mpr edge⟩
  · rw [off' u v adj]
    constructor
    · norm_num
    · rintro ⟨k, _, _, edge⟩
      exact (adj ((C k).adj_of_mem_edges edge)).elim

/-- In every half-integral two-factor attaining the minimum number of
half-weight odd cycles, no original edge joins two distinct such cycles. -/
theorem half_integral_two_factor_minimum_cycles_separated [Fintype V]
    {w : V → V → ℚ} (symm : ∀ u v, w u v = w v u)
    (off : ∀ u v, ¬ G.Adj u v → w u v = 0)
    (values : ∀ u v, w u v = 0 ∨ w u v = 1/2 ∨ w u v = 1)
    (rows : ∀ u, ∑ v, w u v = 2)
    {n : ℕ} {base : Fin n → V} (C : ∀ k, G.Walk (base k) (base k))
    (odd : ∀ k, (C k).IsCycle ∧ Odd (C k).length)
    (apart : ∀ k l, k ≠ l → (C k).support.Disjoint (C l).support)
    (half : ∀ u v, w u v = 1/2 ↔ ∃ k, s(u, v) ∈ (C k).edges)
    (least : IsLeast {k | HasHalfIntegralTwoFactorWithOddCycles G k} n) :
    ∀ i j, i ≠ j → ∀ u ∈ (C i).support, ∀ v ∈ (C j).support, ¬ G.Adj u v := by
  intro i j ne u hu v hv edge
  obtain ⟨w', symm', off', values', rows', _, half'⟩ :=
    flip_half_weight_odd_cycles_at_connector (f := fun _ ↦ 2)
      symm off values rows C odd apart half ne hu hv edge
  obtain ⟨two, reduced⟩ :=
    half_factor_after_removing_two_cycles C odd apart ne w' symm' off' values' rows' half'
  have bound : n ≤ n - 2 := least.2 reduced
  omega

/-- For a graph with a half-integral fractional two-factor, the minimum
number of half-weight odd cycles is twice the minimum path-component count. -/
theorem least_half_integral_two_factor_odd_cycle_count [Fintype V]
    (min : ∀ v, 2 ≤ (G.neighborSet v).ncard)
    (feasible : ∃ w : V → V → ℚ, (∀ u v, w u v = w v u) ∧
      (∀ u v, ¬ G.Adj u v → w u v = 0) ∧
      (∀ u v, w u v = 0 ∨ w u v = 1/2 ∨ w u v = 1) ∧
      (∀ u, ∑ v, w u v = 2))
    (p : ℕ) (least : IsLeast {k : ℕ | ∃ J : SimpleGraph V, J ≤ G ∧
      (∀ v, (J.neighborSet v).ncard ≤ 2) ∧ k = pathComponentCount J} p) :
    IsLeast {n | HasHalfIntegralTwoFactorWithOddCycles G n} (2 * p) := by
  classical
  have existsCycles : ∃ n, HasHalfIntegralTwoFactorWithOddCycles G n := by
    obtain ⟨w, symm, off, vals, rows, n, base, C, odd, apart, half, _⟩ :=
      half_integral_factor_separated_odd_cycles G (fun _ ↦ 2) feasible
    exact ⟨n, w, symm, off, vals, rows, base, C, odd, apart, half⟩
  have lower {n : ℕ} (good : HasHalfIntegralTwoFactorWithOddCycles G n) : 2 * p ≤ n := by
    obtain ⟨w, symm, off, vals, rows, base, C, odd, apart, half⟩ := good
    obtain ⟨J, le, _, degree, count⟩ :=
      round_half_factor_with_prescribed_endpoints w symm off vals rows C odd apart half
        base (fun k ↦ (C k).start_mem_support)
    have two (v : V) : (J.neighborSet v).ncard ≤ 2 := by rw [degree]; split <;> omega
    exact (Nat.mul_le_mul_left 2 (least.2 ⟨J, le, two, rfl⟩)).trans_eq count
  obtain ⟨J, le, two, eq⟩ := least.1
  obtain ⟨N, hn, filled, proj⟩ := exists_factorMatching_of_spanning_degree_le_two le two
  have deficit := factorMatching_unmatched_vertices_eq_total_deficit min N hn filled
  rw [proj, total_degree_deficit_eq_twice_pathComponentCount J two, ← eq] at deficit
  let n := Nat.find existsCycles
  have best : HasHalfIntegralTwoFactorWithOddCycles G n := Nat.find_spec existsCycles
  have upper : n ≤ 2 * p := by
    by_contra! gt
    obtain ⟨two, reduced⟩ := reduce_half_integral_two_factor_odd_cycle_count min best N hn
      (deficit.trans_lt gt)
    have bad := Nat.find_min' existsCycles reduced
    change n ≤ n - 2 at bad
    omega
  have same := (lower best).antisymm upper
  exact ⟨same.symm ▸ best, fun _ h ↦ lower h⟩

/-- The equality of the two minimum counts applies to every order-minimal
counterexample, which already has a half-integral fractional two-factor. -/
theorem least_half_integral_two_factor_odd_cycle_count_of_minimal [Fintype V]
    (m : IsOrderMinimalCounterexample G) (p : ℕ)
    (least : IsLeast {k : ℕ | ∃ J : SimpleGraph V, J ≤ G ∧
      (∀ v, (J.neighborSet v).ncard ≤ 2) ∧ k = pathComponentCount J} p) :
    IsLeast {n | HasHalfIntegralTwoFactorWithOddCycles G n} (2 * p) :=
  least_half_integral_two_factor_odd_cycle_count (fun v ↦ (by decide : 2 ≤ 3).trans (m.2.2.1 v))
    (half_integral_two_factor m) p least

/-- The half-weight edges of a two-factor in an order-minimal counterexample
can form exactly `2*p` vertex-disjoint odd cycles with no edges between them. -/
theorem exists_half_integral_two_factor_with_twice_path_count_separated [Fintype V]
    (m : IsOrderMinimalCounterexample G) (p : ℕ)
    (least : IsLeast {k : ℕ | ∃ J : SimpleGraph V, J ≤ G ∧
      (∀ v, (J.neighborSet v).ncard ≤ 2) ∧ k = pathComponentCount J} p) :
    ∃ w : V → V → ℚ, (∀ u v, w u v = w v u) ∧
      (∀ u v, ¬ G.Adj u v → w u v = 0) ∧
      (∀ u v, w u v = 0 ∨ w u v = 1/2 ∨ w u v = 1) ∧
      (∀ u, ∑ v, w u v = 2) ∧
      ∃ (base : Fin (2 * p) → V) (C : ∀ k, G.Walk (base k) (base k)),
        (∀ k, (C k).IsCycle ∧ Odd (C k).length) ∧
        (∀ i j, i ≠ j → (C i).support.Disjoint (C j).support) ∧
        (∀ u v, w u v = 1/2 ↔ ∃ k, s(u, v) ∈ (C k).edges) ∧
        ∀ i j, i ≠ j → ∀ u ∈ (C i).support, ∀ v ∈ (C j).support, ¬ G.Adj u v := by
  have minimum := least_half_integral_two_factor_odd_cycle_count_of_minimal m p least
  obtain ⟨w, symm, off, values, rows, base, C, odd, apart, half⟩ := minimum.1
  exact ⟨w, symm, off, values, rows, base, C, odd, apart, half,
    half_integral_two_factor_minimum_cycles_separated symm off values rows C odd apart half minimum⟩

/-- A chord lets us strictly shorten the total length at the same cycle count. -/
theorem shorten_half_integral_two_factor_at_chord [Fintype V]
    {w : V → V → ℚ} (symm : ∀ u v, w u v = w v u)
    (off : ∀ u v, ¬ G.Adj u v → w u v = 0)
    (values : ∀ u v, w u v = 0 ∨ w u v = 1/2 ∨ w u v = 1)
    (rows : ∀ u, ∑ v, w u v = 2)
    {n : ℕ} {base : Fin n → V} (C : ∀ k, G.Walk (base k) (base k))
    (odd : ∀ k, (C k).IsCycle ∧ Odd (C k).length)
    (apart : ∀ k l, k ≠ l → (C k).support.Disjoint (C l).support)
    (half : ∀ u v, w u v = 1/2 ↔ ∃ k, s(u, v) ∈ (C k).edges)
    (i : Fin n) {x y : V} (hx : x ∈ (C i).support) (hy : y ∈ (C i).support)
    (edge : G.Adj x y) (chord : s(x, y) ∉ (C i).edges) :
    ∃ w' : V → V → ℚ, (∀ u v, w' u v = w' v u) ∧
      (∀ u v, ¬ G.Adj u v → w' u v = 0) ∧
      (∀ u v, w' u v = 0 ∨ w' u v = 1/2 ∨ w' u v = 1) ∧
      (∀ u, ∑ v, w' u v = 2) ∧
      ∃ (base' : Fin n → V) (C' : ∀ k, G.Walk (base' k) (base' k)),
        (∀ k, (C' k).IsCycle ∧ Odd (C' k).length) ∧
        (∀ k l, k ≠ l → (C' k).support.Disjoint (C' l).support) ∧
        (∀ u v, w' u v = 1/2 ↔ ∃ k, s(u, v) ∈ (C' k).edges) ∧
        (∑ k, (C' k).length) < ∑ k, (C k).length := by
  classical
  have unique {k l : Fin n} {v : V} (hk : v ∈ (C k).support) (hl : v ∈ (C l).support) :
      k = l := by
    by_contra ne
    exact List.disjoint_left.mp (apart k l ne) hk hl
  have integral : w x y ≠ 1/2 := by
    intro hw
    obtain ⟨k, hk⟩ := (half x y).mp hw
    have eq := unique hx ((C k).fst_mem_support_of_mem_edges hk)
    exact chord (eq.symm ▸ hk)
  obtain ⟨w', root, D, symm', off', values', rows', simple, oddD, shorter, inside, changed⟩ :=
    shorten_half_weight_cycle_at_chord (f := fun _ ↦ 2) symm off values rows
      (C i) (odd i).1 (odd i).2 (fun u v h ↦ (half u v).mpr ⟨i, h⟩) hx hy edge chord integral
  let base' (k : Fin n) := if k = i then root else base k
  let C' (k : Fin n) : G.Walk (base' k) (base' k) :=
    if h : k = i then D.copy (if_pos h).symm (if_pos h).symm
    else (C k).copy (if_neg h).symm (if_neg h).symm
  have atI : C' i = D.copy (if_pos rfl).symm (if_pos rfl).symm := dif_pos rfl
  have outside {k : Fin n} (h : k ≠ i) :
      C' k = (C k).copy (if_neg h).symm (if_neg h).symm := dif_neg h
  have smaller (k : Fin n) : (C' k).support ⊆ (C k).support := by
    by_cases h : k = i
    · subst k
      simpa only [atI, Walk.support_copy] using inside
    · simpa only [outside h, Walk.support_copy] using
        (List.Subset.refl (C k).support)
  refine ⟨w', symm', off', values', rows', base', C', ?_,
    (fun k l ne ↦ List.disjoint_left.mpr fun z hk hl ↦
      List.disjoint_left.mp (apart k l ne) (smaller k hk) (smaller l hl)), ?_, ?_⟩
  · intro k
    by_cases h : k = i
    · subst k
      simpa only [atI, Walk.isCycle_copy, Walk.length_copy] using And.intro simple oddD
    · simpa only [outside h, Walk.isCycle_copy, Walk.length_copy] using odd k
  · intro u v
    rw [changed, half]
    constructor
    · rintro (hd | ⟨⟨k, hk⟩, miss⟩)
      · exact ⟨i, by rwa [atI, Walk.edges_copy]⟩
      · have h : k ≠ i := fun eq ↦ miss (eq ▸ hk)
        exact ⟨k, by rwa [outside h, Walk.edges_copy]⟩
    · rintro ⟨k, hk⟩
      by_cases h : k = i
      · subst k
        exact Or.inl (by simpa only [atI, Walk.edges_copy] using hk)
      · rw [outside h, Walk.edges_copy] at hk
        exact Or.inr ⟨⟨k, hk⟩, fun hi ↦ h
          (unique ((C k).fst_mem_support_of_mem_edges hk) ((C i).fst_mem_support_of_mem_edges hi))⟩
  · apply Finset.sum_lt_sum
    · intro k _
      by_cases h : k = i
      · subst k
        simpa only [atI, Walk.length_copy] using shorter.le
      · rw [outside h, Walk.length_copy]
    · exact ⟨i, Finset.mem_univ i, by simpa only [atI, Walk.length_copy] using shorter⟩

/-- At the minimum cycle count, minimizing total half-weight cycle length
gives induced cycles. The same cycles have no edges between distinct supports. -/
theorem exists_half_integral_two_factor_with_minimum_induced_cycles [Fintype V]
    {n : ℕ} (least : IsLeast {k | HasHalfIntegralTwoFactorWithOddCycles G k} n) :
    ∃ w : V → V → ℚ, (∀ u v, w u v = w v u) ∧
      (∀ u v, ¬ G.Adj u v → w u v = 0) ∧
      (∀ u v, w u v = 0 ∨ w u v = 1/2 ∨ w u v = 1) ∧
      (∀ u, ∑ v, w u v = 2) ∧
      ∃ (base : Fin n → V) (C : ∀ k, G.Walk (base k) (base k)),
        (∀ k, (C k).IsCycle ∧ Odd (C k).length) ∧
        (∀ i j, i ≠ j → (C i).support.Disjoint (C j).support) ∧
        (∀ u v, w u v = 1/2 ↔ ∃ k, s(u, v) ∈ (C k).edges) ∧
        (∀ k, ∀ u ∈ (C k).support, ∀ v ∈ (C k).support, G.Adj u v → s(u, v) ∈ (C k).edges) ∧
        ∀ i j, i ≠ j → ∀ u ∈ (C i).support, ∀ v ∈ (C j).support, ¬ G.Adj u v := by
  classical
  let FeasibleLength (m : ℕ) :=
    ∃ w : V → V → ℚ, (∀ u v, w u v = w v u) ∧
      (∀ u v, ¬ G.Adj u v → w u v = 0) ∧
      (∀ u v, w u v = 0 ∨ w u v = 1/2 ∨ w u v = 1) ∧
      (∀ u, ∑ v, w u v = 2) ∧
      ∃ (base : Fin n → V) (C : ∀ k, G.Walk (base k) (base k)),
        (∀ k, (C k).IsCycle ∧ Odd (C k).length) ∧
        (∀ i j, i ≠ j → (C i).support.Disjoint (C j).support) ∧
        (∀ u v, w u v = 1/2 ↔ ∃ k, s(u, v) ∈ (C k).edges) ∧ m = ∑ k, (C k).length
  have someLength : ∃ m, FeasibleLength m := by
    obtain ⟨w, symm, off, values, rows, base, C, odd, apart, half⟩ := least.1
    exact ⟨_, w, symm, off, values, rows, base, C, odd, apart, half, rfl⟩
  obtain ⟨w, symm, off, values, rows, base, C, odd, apart, half, length⟩ :=
    Nat.find_spec someLength
  refine ⟨w, symm, off, values, rows, base, C, odd, apart, half, ?_,
    half_integral_two_factor_minimum_cycles_separated symm off values rows C odd apart half least⟩
  intro k u hu v hv edge
  by_contra chord
  obtain ⟨w', symm', off', values', rows', base', C', odd', apart', half', shorter⟩ :=
    shorten_half_integral_two_factor_at_chord symm off values rows C odd apart half k
      hu hv edge chord
  exact (not_lt_of_ge (Nat.find_min' someLength
    ⟨w', symm', off', values', rows', base', C', odd', apart', half', rfl⟩))
    (shorter.trans_eq length.symm)

/-- An order-minimal counterexample has a fixed family of `2*p` separated
induced odd cycles. Choosing one vertex per cycle prescribes exactly the
endpoints of a spanning path-and-cycle decomposition with `p` paths. -/
theorem exists_optimal_path_decomposition_with_prescribed_cycle_endpoints [Fintype V]
    (m : IsOrderMinimalCounterexample G) (p : ℕ)
    (least : IsLeast {k : ℕ | ∃ J : SimpleGraph V, J ≤ G ∧
      (∀ v, (J.neighborSet v).ncard ≤ 2) ∧ k = pathComponentCount J} p) :
    ∃ (base : Fin (2 * p) → V) (C : ∀ k, G.Walk (base k) (base k)),
      (∀ k, (C k).IsCycle ∧ Odd (C k).length) ∧
      (∀ i j, i ≠ j → (C i).support.Disjoint (C j).support) ∧
      (∀ k, ∀ u ∈ (C k).support, ∀ v ∈ (C k).support, G.Adj u v → s(u, v) ∈ (C k).edges) ∧
      (∀ i j, i ≠ j → ∀ u ∈ (C i).support, ∀ v ∈ (C j).support, ¬ G.Adj u v) ∧
      ∀ (pick : Fin (2 * p) → V), (∀ k, pick k ∈ (C k).support) →
        ∃ J : SimpleGraph V, J ≤ G ∧ pathComponentCount J = p ∧
          ∀ v, (J.neighborSet v).ncard = if v ∈ Set.range pick then 1 else 2 := by
  obtain ⟨w, symm, off, values, rows, base, C, odd, apart, half, induced, separated⟩ :=
    exists_half_integral_two_factor_with_minimum_induced_cycles
      (least_half_integral_two_factor_odd_cycle_count_of_minimal m p least)
  refine ⟨base, C, odd, apart, induced, separated, fun pick picked ↦ ?_⟩
  obtain ⟨J, le, _, degrees, count⟩ :=
    round_half_factor_with_prescribed_endpoints w symm off values rows C odd apart half pick picked
  exact ⟨J, le, by omega, degrees⟩

end Erdos64.ShortCycleReductions
