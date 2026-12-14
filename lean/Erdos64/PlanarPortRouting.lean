import Erdos64.PlanarOuterFace

namespace Erdos64.PlanarSixHub

open Set

private theorem arc_complement_preconnected {x y : ℝ × ℝ} (p : Path x y)
    (inj : Function.Injective p) : IsPreconnected (range p)ᶜ := by
  let chart : (ℝ × ℝ) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    (Homeomorph.piFinTwo (fun _ : Fin 2 ↦ ℝ)).symm.trans (PiLp.homeomorph _ _).symm
  have arc : IsSimpleArc (chart '' range p) := by
    refine ⟨chart ∘ p.extend, ?_, chart.continuous.comp p.continuous_extend, ?_⟩
    · calc
        chart '' range p = chart '' (p.extend '' Icc 0 1) :=
          congrArg (fun A ↦ chart '' A) (p.image_extend_of_subset Subset.rfl).symm
        _ = _ := image_image _ _ _
    · intro s hs t ht eq
      have e := chart.injective eq
      rw [p.extend_extends hs, p.extend_extends ht] at e
      exact congrArg Subtype.val (inj e)
  apply isPreconnected_of_forall_pair
  intro a ha b hb
  by_cases ne : a = b
  · subst b
    exact ⟨{a}, singleton_subset_iff.mpr ha, mem_singleton _, mem_singleton _,
      isPreconnected_singleton⟩
  have off {v : ℝ × ℝ} (hv : v ∉ range p) : chart v ∉ chart '' range p := by
    rintro ⟨z, hz, eq⟩
    exact hv (chart.injective eq ▸ hz)
  obtain ⟨P, ends, avoids⟩ :=
    JordanCurveTheorem.simple_arc_conn_complement arc (off ha) (off hb)
      (fun e ↦ ne (chart.injective e))
  refine ⟨chart.symm '' P, ?_, ⟨chart a, isSimpleArcEnd_mem_left ends, chart.symm_apply_apply a⟩,
    ⟨chart b, isSimpleArcEnd_mem_right ends, chart.symm_apply_apply b⟩,
    (isSimpleArc_isConnected (isSimpleArcEnd_isSimpleArc ends)).isPreconnected.image _
      chart.symm.continuous.continuousOn⟩
  rintro _ ⟨z, hz, rfl⟩ hit
  exact disjoint_left.mp avoids ⟨_, hit, chart.apply_symm_apply z⟩ hz

/-- The planar nonseparating-union lemma without a choice of bounded side.
At most one of two distinct complementary components can be unbounded. -/
private theorem mem_component_plane_union {S K : Set (ℝ × ℝ)} (cS : IsCompact S)
    (cK : IsCompact K) (overlap : IsPreconnected (S ∩ K)) {a b : ℝ × ℝ}
    (sameS : b ∈ connectedComponentIn Sᶜ a) (sameK : b ∈ connectedComponentIn Kᶜ a) :
    b ∈ connectedComponentIn (S ∪ K)ᶜ a := by
  let e := Complex.equivRealProdCLM.symm.toHomeomorph
  let T := S ∪ K
  have aS := connectedComponentIn_nonempty_iff.mp ⟨b, sameS⟩
  have aK := connectedComponentIn_nonempty_iff.mp ⟨b, sameK⟩
  have bS := connectedComponentIn_subset _ _ sameS
  have bK := connectedComponentIn_subset _ _ sameK
  have liftComp {P : Set (ℝ × ℝ)} {x : ℝ × ℝ} (hx : x ∈ Pᶜ) :
      e '' connectedComponentIn Pᶜ x = connectedComponentIn (e '' P)ᶜ (e x) := by
    rw [e.image_connectedComponentIn hx, e.image_compl]
  have applyBounded {x y : ℝ × ℝ} (xx : x ∈ Tᶜ)
      (ys : y ∈ connectedComponentIn Sᶜ x) (yk : y ∈ connectedComponentIn Kᶜ x)
      (bd : Bornology.IsBounded (connectedComponentIn Tᶜ x)) :
      y ∈ connectedComponentIn Tᶜ x := by
    have hs := liftComp (show x ∈ Sᶜ from fun h ↦ xx (Or.inl h))
    have hk := liftComp (show x ∈ Kᶜ from fun h ↦ xx (Or.inr h))
    have hbdd := Complex.equivRealProdCLM.symm.lipschitz.isBounded_image bd
    change Bornology.IsBounded (e '' connectedComponentIn Tᶜ x) at hbdd
    rw [liftComp xx] at hbdd
    have inter : IsPreconnected (e '' S ∩ e '' K) := by
      rw [← image_inter e.injective]
      exact overlap.image _ e.continuous.continuousOn
    have joined := mem_component_of_nonseparating_union
      (cS.image e.continuous).isClosed (cK.image e.continuous).isClosed inter
      (hs ▸ mem_image_of_mem e ys) (hk ▸ mem_image_of_mem e yk)
      ((image_union e S K) ▸ hbdd)
    rw [← image_union, ← liftComp xx] at joined
    obtain ⟨v, hv, eq⟩ := joined
    exact e.injective eq ▸ hv
  have aa : a ∈ Tᶜ := fun h ↦ h.elim aS aK
  have bb : b ∈ Tᶜ := fun h ↦ h.elim bS bK
  by_cases ha : Bornology.IsBounded (connectedComponentIn Tᶜ a)
  · exact applyBounded aa sameS sameK ha
  by_cases hb : Bornology.IsBounded (connectedComponentIn Tᶜ b)
  · have back := applyBounded bb (connectedComponentIn_eq sameS ▸ mem_connectedComponentIn aS)
      (connectedComponentIn_eq sameK ▸ mem_connectedComponentIn aK) hb
    exact connectedComponentIn_eq back ▸ mem_connectedComponentIn bb
  obtain ⟨_, _, unique⟩ := existsUnique_unbounded_plane_component (cS.union cK).isBounded
  have eq := (unique _ ⟨⟨a, aa, rfl⟩, ha⟩).trans (unique _ ⟨⟨b, bb, rfl⟩, hb⟩).symm
  exact eq.symm ▸ mem_connectedComponentIn bb

/-- A finite disjoint family of arcs attached only at their starts does not
split any complementary component of the original compact obstacle. -/
theorem mem_component_avoiding_attached_arcs {K : Set (ℝ × ℝ)} (compact : IsCompact K)
    {ι : Type*} (start tip : ι → ℝ × ℝ) (arc : ∀ i, Path (start i) (tip i))
    (simple : ∀ i, Function.Injective (arc i))
    (attach : ∀ i, K ∩ range (arc i) = {start i})
    (disjoint : Pairwise (fun i j ↦ Disjoint (range (arc i)) (range (arc j))))
    (s : Finset ι) {a b : ℝ × ℝ} (same : b ∈ connectedComponentIn Kᶜ a)
    (offA : ∀ i ∈ s, a ∉ range (arc i)) (offB : ∀ i ∈ s, b ∉ range (arc i)) :
    b ∈ connectedComponentIn (K ∪ ⋃ i ∈ s, range (arc i))ᶜ a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using same
  | @insert i s ni ih =>
    let L := K ∪ ⋃ j ∈ s, range (arc j)
    have cL : IsCompact L := compact.union
      (s.finite_toSet.isCompact_biUnion fun j _ ↦ isCompact_range (arc j).continuous)
    have old := ih (fun j hj ↦ offA j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ offB j (Finset.mem_insert_of_mem hj))
    have meet : L ∩ range (arc i) = {start i} := by
      apply Subset.antisymm
      · rintro z ⟨hz | hz, atArc⟩
        · exact attach i ▸ ⟨hz, atArc⟩
        · obtain ⟨j, hj, inArc⟩ := mem_iUnion₂.mp hz
          have ne : j ≠ i := fun e ↦ ni (e ▸ hj)
          exact (disjoint_left.mp (disjoint ne) inArc atArc).elim
      · intro z hz
        have h : z ∈ K ∩ range (arc i) := attach i ▸ hz
        exact ⟨Or.inl h.1, h.2⟩
    have joinArc := (arc_complement_preconnected (arc i) (simple i)).subset_connectedComponentIn
      (offA i (Finset.mem_insert_self i s)) Subset.rfl (offB i (Finset.mem_insert_self i s))
    have joined := mem_component_plane_union cL (isCompact_range (arc i).continuous)
      (meet ▸ isPreconnected_singleton) old joinArc
    rw [Finset.set_biUnion_insert]
    convert joined using 2
    dsimp [L]
    ac_rfl

private theorem intervalSlice_range {s t : unitInterval} (lt : s < t) :
    range (intervalSlice s t) = Icc s t := by
  have st : s.val < t.val := lt
  apply Subset.antisymm
  · rintro _ ⟨v, rfl⟩
    change s.val ≤ (1 - v.val) * s.val + v.val * t.val ∧
      (1 - v.val) * s.val + v.val * t.val ≤ t.val
    rw [show (1 - v.val) * s.val + v.val * t.val = s.val + (t.val - s.val) * v.val by ring]
    exact ⟨le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr st.le) v.property.1),
      by nlinarith [v.property.2]⟩
  · intro v hv
    have pos := sub_pos.mpr st
    have sv : s.val ≤ v.val := hv.1
    have vt : v.val ≤ t.val := hv.2
    refine ⟨⟨(v.val - s.val) / (t.val - s.val), div_nonneg (sub_nonneg.mpr sv) pos.le,
      (div_le_one pos).mpr (sub_le_sub_right vt _)⟩, Subtype.ext ?_⟩
    dsimp [intervalSlice]
    field_simp
    ring

private def affineSubpath {X : Type*} [TopologicalSpace X] {x y : X} (p : Path x y)
    (s t : unitInterval) : Path (p s) (p t) :=
  ⟨pathSlice p.toContinuousMap s t, by simp [pathSlice], by simp [pathSlice]⟩

private theorem pathSlice_range {X : Type*} [TopologicalSpace X] {x y : X} (p : Path x y)
    {s t : unitInterval} (lt : s < t) : range (affineSubpath p s t) = p '' Icc s t := by
  change range (p ∘ intervalSlice s t) = _
  rw [range_comp, intervalSlice_range lt]

private theorem pathSlice_injective {X : Type*} [TopologicalSpace X] {x y : X}
    {p : Path x y} (inj : Function.Injective p) {s t : unitInterval} (lt : s < t) :
    Function.Injective (affineSubpath p s t) := by
  intro a b eq
  have h := congrArg Subtype.val (inj eq)
  change (1 - a.val) * s.val + a.val * t.val = (1 - b.val) * s.val + b.val * t.val at h
  have eq' : (t.val - s.val) * a.val = (t.val - s.val) * b.val := by linarith
  exact Subtype.ext (mul_left_cancel₀ (sub_ne_zero.mpr (show s.val < t.val from lt).ne')
    eq')

private theorem injective_join {X : Type*} [TopologicalSpace X] {x y z : X}
    {p : Path x y} {q : Path y z} (hp : Function.Injective p) (hq : Function.Injective q)
    (meet : range p ∩ range q ⊆ {y}) : Function.Injective (p.trans q) := by
  suffices ∀ s t : unitInterval, s ≤ t → p.trans q s = p.trans q t → s = t by
    intro s t eq
    exact (le_total s t).elim (fun h ↦ this s t h eq) (fun h ↦ (this t s h eq.symm).symm)
  intro s t st eq
  have st' : s.val ≤ t.val := st
  rw [Path.trans_apply, Path.trans_apply] at eq
  rcases le_or_gt t.val (1 / 2) with h | h
  · rw [dif_pos (st'.trans h), dif_pos h] at eq
    have v := congrArg Subtype.val (hp eq)
    exact Subtype.ext (by change 2 * s.val = 2 * t.val at v; linarith)
  rcases le_or_gt s.val (1 / 2) with k | k
  · rw [dif_pos k, dif_neg h.not_ge] at eq
    have same := meet ⟨mem_range_self _, ⟨_, eq.symm⟩⟩
    have v := congrArg Subtype.val (hq (eq.symm.trans (same.trans q.source.symm)))
    change 2 * t.val - 1 = 0 at v
    linarith
  · rw [dif_neg k.not_ge, dif_neg h.not_ge] at eq
    have v := congrArg Subtype.val (hq eq)
    exact Subtype.ext (by change 2 * s.val - 1 = 2 * t.val - 1 at v; linarith)

/-- Follow a nontrivial initial part of the old arc, then the new arc
after its last contact with the old one. -/
private theorem extend_arc_at_last_contact {X : Type*} [TopologicalSpace X] [T2Space X]
    {x y z : X} (p : Path x y) (q : Path y z) (hp : Function.Injective p)
    (hq : Function.Injective q) (xOff : x ∉ range q) (zOff : z ∉ range p) :
    ∃ (r : Path x z) (u : unitInterval), 0 < u ∧ Function.Injective r ∧
      p '' Icc 0 u ⊆ range r ∧ range r ⊆ range p ∪ range q := by
  have closed : IsClosed (q ⁻¹' range p) := (isCompact_range p.continuous).isClosed.preimage
    q.continuous
  have hits : (q ⁻¹' range p).Nonempty := ⟨0, ⟨1, p.target.trans q.source.symm⟩⟩
  obtain ⟨t, ht, last⟩ := closed.isCompact.exists_isGreatest hits
  obtain ⟨u, eq⟩ := ht
  have uPos : 0 < u := by
    rcases lt_or_eq_of_le (show (0 : unitInterval) ≤ u from u.property.1) with h | h
    · exact h
    · exact (xOff ⟨t, eq.symm.trans (h.symm ▸ p.source)⟩).elim
  have tEnd : t < 1 := by
    rcases lt_or_eq_of_le (show t ≤ (1 : unitInterval) from t.property.2) with h | h
    · exact h
    · exact (zOff ⟨u, eq.trans (h.symm ▸ q.target)⟩).elim
  let L := (affineSubpath p 0 u).cast p.source.symm eq.symm
  let R := (affineSubpath q t 1).cast rfl q.target.symm
  have LR : range L = p '' Icc 0 u := pathSlice_range p uPos
  have RR : range R = q '' Icc t 1 := pathSlice_range q tEnd
  have meet : range L ∩ range R ⊆ {q t} := by
    rw [LR, RR]
    rintro w ⟨⟨a, _, ha⟩, b, hb, rfl⟩
    have bHit : b ∈ q ⁻¹' range p := ⟨a, ha⟩
    have e := (last bHit).antisymm hb.1
    exact congrArg q e
  refine ⟨L.trans R, u, uPos, injective_join (pathSlice_injective hp uPos)
    (pathSlice_injective hq tEnd) meet, ?_, ?_⟩
  · rw [Path.trans_range, LR]
    exact subset_union_left
  · rw [Path.trans_range, LR, RR]
    exact union_subset_union (image_subset_range _ _) (image_subset_range _ _)

private structure AccessPath (K : Set (ℝ × ℝ)) (z start : ℝ × ℝ) where
  tip : ℝ × ℝ
  path : Path start tip
  simple : Function.Injective path
  attached : K ∩ range path = {start}
  enters : range path \ {start} ⊆ connectedComponentIn Kᶜ z

private theorem AccessPath.tip_in_face {K : Set (ℝ × ℝ)} {z start : ℝ × ℝ}
    (p : AccessPath K z start) : p.tip ∈ connectedComponentIn Kᶜ z := by
  apply p.enters
  refine ⟨⟨1, p.path.target⟩, ?_⟩
  intro eq
  have h := congrArg Subtype.val (p.simple (p.path.target.trans (eq.trans p.path.source.symm)))
  exact (one_ne_zero : (1 : ℝ) ≠ 0) h

private theorem extend_one_access {K : Set (ℝ × ℝ)} (compact : IsCompact K)
    {z : ℝ × ℝ} {ι : Type*} [Fintype ι] (start : ι → ℝ × ℝ)
    (p : ∀ i, AccessPath K z (start i))
    (disj : Pairwise (fun i j ↦ Disjoint (range (p i).path) (range (p j).path)))
    (i : ι) {y : ℝ × ℝ} (yF : y ∈ connectedComponentIn Kᶜ z)
    (avoid : ∀ j, y ∉ range (p j).path) :
    ∃ q : AccessPath K z (start i), q.tip = y ∧
      ∀ j ≠ i, Disjoint (range q.path) (range (p j).path) := by
  classical
  let s := Finset.univ.erase i
  let L := K ∪ ⋃ j ∈ s, range (p j).path
  let x := (p i).tip
  have oldEnd : x ∈ range (p i).path := ⟨1, (p i).path.target⟩
  have avoidOld (j : ι) (hj : j ∈ s) : x ∉ range (p j).path :=
    fun h ↦ disjoint_left.mp (disj (Finset.mem_erase.mp hj).1.symm) oldEnd h
  have off : y ∈ connectedComponentIn Kᶜ x := connectedComponentIn_eq (p i).tip_in_face ▸ yF
  have joined : y ∈ connectedComponentIn Lᶜ x :=
    mem_component_avoiding_attached_arcs compact start (fun j ↦ (p j).tip) (fun j ↦ (p j).path)
      (fun j ↦ (p j).simple) (fun j ↦ (p j).attached) disj s off avoidOld (fun j _ ↦ avoid j)
  have cL : IsCompact L := compact.union
    (s.finite_toSet.isCompact_biUnion fun j _ ↦ isCompact_range (p j).path.continuous)
  have atL : x ∈ Lᶜ := connectedComponentIn_nonempty_iff.mp ⟨y, joined⟩
  have openC : IsOpen (connectedComponentIn Lᶜ x) := cL.isClosed.isOpen_compl.connectedComponentIn
  obtain ⟨route, inC⟩ := (openC.isConnected_iff_isPathConnected.mp
    (isConnected_connectedComponentIn_iff.mpr atL)).joinedIn x (mem_connectedComponentIn atL) y joined
  have xy : x ≠ y := fun eq ↦ avoid i (eq ▸ oldEnd)
  obtain ⟨r, simple, sub⟩ := exists_injective_path_subset route xy
  have rC : range r ⊆ connectedComponentIn Lᶜ x := by
    intro v hv
    obtain ⟨t, rfl⟩ := sub hv
    exact inC t
  have rOff : range r ⊆ Lᶜ := rC.trans (connectedComponentIn_subset _ _)
  have xStart : start i ∈ K := by
    have h : start i ∈ K ∩ range (p i).path := (p i).attached ▸ mem_singleton _
    exact h.1
  have startOff : start i ∉ range r := fun h ↦ rOff h (Or.inl xStart)
  obtain ⟨arc, _, _, inj, _, sub'⟩ :=
    extend_arc_at_last_contact (p i).path r (p i).simple simple startOff (avoid i)
  have attached : K ∩ range arc = {start i} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨xStart, ⟨0, arc.source⟩⟩)
    rintro v ⟨hK, hv⟩
    rcases sub' hv with h | h
    · exact (p i).attached ▸ ⟨hK, h⟩
    · exact (rOff h (Or.inl hK)).elim
  have rF : range r ⊆ connectedComponentIn Kᶜ z := by
    rw [connectedComponentIn_eq (p i).tip_in_face]
    exact rC.trans (connectedComponentIn_mono x (compl_subset_compl.mpr subset_union_left))
  refine ⟨⟨y, arc, inj, attached, ?_⟩, rfl, ?_⟩
  · rintro v ⟨hv, notStart⟩
    rcases sub' hv with h | h
    · exact (p i).enters ⟨h, notStart⟩
    · exact rF h
  · intro j ne
    apply disjoint_left.mpr
    intro v hv hj
    rcases sub' hv with h | h
    · exact disjoint_left.mp (disj ne.symm) h hj
    · exact rOff h (Or.inr (mem_iUnion₂.mpr ⟨j, Finset.mem_erase.mpr ⟨ne, Finset.mem_univ j⟩, hj⟩))

/-- A finite disjoint family of simple initial arcs at ports on an exterior
face can be routed to the same circle. The interiors stay in the face and
strictly inside the circle, and the exit points are distinct. -/
theorem exists_disjoint_access_to_circle {K : Set (ℝ × ℝ)} (compact : IsCompact K)
    {z : ℝ × ℝ} {R level : ℝ} (Rlt : R < level)
    (exterior : ∀ p : ℝ × ℝ, R < ‖Complex.equivRealProdCLM.symm p‖ →
      p ∈ connectedComponentIn Kᶜ z)
    {ι : Type*} [Finite ι] (start : ι → ℝ × ℝ) (startK : ∀ i, start i ∈ K)
    (inside : ∀ i, ‖Complex.equivRealProdCLM.symm (start i)‖ < level)
    (arc : ι → ℝ → ℝ × ℝ)
    (access : ∀ i, ContinuousOn (arc i) (Icc 0 1) ∧ InjOn (arc i) (Icc 0 1) ∧
      arc i 0 = start i ∧ arc i '' Ioc 0 1 ⊆ connectedComponentIn Kᶜ z)
    (disjoint : Pairwise (fun i j ↦ Disjoint (arc i '' Icc 0 1) (arc j '' Icc 0 1))) :
    ∃ out : ι → ℝ → ℝ × ℝ,
      (∀ i, Continuous (out i) ∧ InjOn (out i) (Icc 0 1) ∧ out i 0 = start i ∧
        out i '' Ioc 0 1 ⊆ connectedComponentIn Kᶜ z ∧
        ‖Complex.equivRealProdCLM.symm (out i 1)‖ = level ∧
        ∀ t ∈ Ico (0 : ℝ) 1, ‖Complex.equivRealProdCLM.symm (out i t)‖ < level) ∧
      Pairwise (fun i j ↦ Disjoint (out i '' Icc 0 1) (out j '' Icc 0 1)) := by
  classical
  letI := Fintype.ofFinite ι
  let p₀ (i : ι) : Path (start i) (arc i 1) := Path.ofLine (access i).1 (access i).2.2.1 rfl
  have ran₀ (i : ι) : range (p₀ i) = arc i '' Icc 0 1 := by
    ext v
    exact ⟨fun ⟨t, h⟩ ↦ ⟨t.val, t.property, h⟩, fun ⟨t, ht, h⟩ ↦ ⟨⟨t, ht⟩, h⟩⟩
  have enters₀ (i : ι) : range (p₀ i) \ {start i} ⊆ connectedComponentIn Kᶜ z := by
    rw [ran₀]
    rintro v ⟨⟨t, ht, rfl⟩, off⟩
    have pos := lt_of_le_of_ne ht.1 (fun eq ↦ off (eq ▸ (access i).2.2.1))
    exact (access i).2.2.2 ⟨t, ⟨pos, ht.2⟩, rfl⟩
  let initial (i : ι) : AccessPath K z (start i) :=
    ⟨arc i 1, p₀ i, fun a b h ↦ Subtype.ext ((access i).2.1 a.property b.property h),
      by
        refine Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨startK i, ⟨0, (p₀ i).source⟩⟩)
        intro v hv
        by_contra off
        exact connectedComponentIn_subset _ _ (enters₀ i ⟨hv.2, off⟩) hv.1,
      enters₀ i⟩
  let radius (y : ℝ × ℝ) := ‖Complex.equivRealProdCLM.symm y‖
  have route (s : Finset ι) : ∃ p : ∀ i, AccessPath K z (start i),
      Pairwise (fun i j ↦ Disjoint (range (p i).path) (range (p j).path)) ∧
      ∀ i ∈ s, level ≤ radius (p i).tip := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨initial, ?_, by simp⟩
      intro i j ne
      change Disjoint (range (p₀ i)) (range (p₀ j))
      rw [ran₀, ran₀]
      exact disjoint ne
    | @insert i s ni ih =>
      obtain ⟨p, disj, reached⟩ := ih
      let A := ⋃ j, range (p j).path
      have cA : IsCompact A := isCompact_iUnion fun j ↦ isCompact_range (p j).path.continuous
      obtain ⟨M, bound⟩ := cA.isBounded.subset_closedBall (0 : ℝ × ℝ)
      let v := max M (max 0 level) + 1
      let y : ℝ × ℝ := (v, 0)
      have vPos : 0 < v := by dsimp [v]; linarith [le_max_right M (max 0 level), le_max_left 0 level]
      have large : level < v := by dsimp [v]; linarith [le_max_right M (max 0 level), le_max_right 0 level]
      have size : radius y = v := by
        change ‖Complex.equivRealProdCLM.symm (v, 0)‖ = v
        rw [show Complex.equivRealProdCLM.symm (v, 0) = (v : ℂ) by apply Complex.ext <;> rfl,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos vPos]
      have yOutside : y ∉ A := by
        intro hit
        have h := Metric.mem_closedBall.mp (bound hit)
        rw [dist_zero_right] at h
        have yn : ‖y‖ = v := by change max ‖v‖ ‖(0 : ℝ)‖ = v; simp [Real.norm_eq_abs, abs_of_pos vPos, vPos.le]
        rw [yn] at h
        exact (show M < v by dsimp [v]; linarith [le_max_left M (max 0 level)]).not_ge h
      obtain ⟨q, tip, sep⟩ := extend_one_access compact start p disj i
        (exterior y (show R < radius y by rw [size]; exact Rlt.trans large))
        (fun j hj ↦ yOutside (mem_iUnion.mpr ⟨j, hj⟩))
      let new := Function.update p i q
      have atI : new i = q := Function.update_self i q p
      have atOther {j : ι} (ne : j ≠ i) : new j = p j := Function.update_of_ne ne q p
      refine ⟨new, ?_, ?_⟩
      · intro j k ne
        by_cases hj : j = i
        · subst j
          rw [atI, atOther ne.symm]
          exact sep k ne.symm
        by_cases hk : k = i
        · subst k
          rw [atI, atOther ne]
          exact (sep j ne).symm
        · rw [atOther hj, atOther hk]
          exact disj ne
      · intro j hj
        rcases Finset.mem_insert.mp hj with h | h
        · subst j
          rw [atI, tip, size]
          exact large.le
        · have ne : j ≠ i := fun eq ↦ ni (eq ▸ h)
          rw [atOther ne]
          exact reached j h
  obtain ⟨p, pairwise, reached⟩ := route Finset.univ
  have ran (i : ι) : (p i).path.extend '' Icc 0 1 = range (p i).path :=
    (p i).path.image_extend_of_subset Subset.rfl
  refine trim_disjoint_access radius (Complex.equivRealProdCLM.symm.continuous.norm) level
    start (connectedComponentIn Kᶜ z) (fun i ↦ (p i).path.extend) ?_ ?_ inside ?_
  · intro i
    refine ⟨(p i).path.continuous_extend, ?_, (p i).path.extend_zero, ?_⟩
    · intro a ha b hb eq
      change (p i).path.extend a = (p i).path.extend b at eq
      rw [(p i).path.extend_extends ha, (p i).path.extend_extends hb] at eq
      exact congrArg Subtype.val ((p i).simple eq)
    · rintro _ ⟨t, ht, rfl⟩
      apply (p i).enters
      change (p i).path.extend t ∈ range (p i).path \ {start i}
      have param := Ioc_subset_Icc_self ht
      rw [(p i).path.extend_extends param]
      refine ⟨mem_range_self _, fun h ↦ ?_⟩
      have eq := congrArg Subtype.val ((p i).simple (h.trans (p i).path.source.symm))
      exact ht.1.ne' eq
  · intro i j ne
    rw [ran i, ran j]
    exact pairwise ne
  · intro i
    change level ≤ radius ((p i).path.extend 1)
    rw [(p i).path.extend_one]
    exact reached i (Finset.mem_univ i)

/-- Put a specified face outside a disk containing the entire drawing, and
route disjoint arcs from all its specified bivalent ports to that disk's circle. -/
theorem CurveEmbedding.exists_bivalent_circle_access {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (E : CurveEmbedding G)
    {ι : Type*} [Finite ι] (port : ι ↪ V) (degree : ∀ i, G.degree (port i) = 2)
    {z : ℝ × ℝ} (off : z ∉ E.trace)
    (front : ∀ i, E.point (port i) ∈ frontier (connectedComponentIn E.traceᶜ z)) :
    ∃ (D : CurveEmbedding G) (w : ℝ × ℝ) (r : ℝ) (out : ι → ℝ → ℝ × ℝ),
      w ∉ D.trace ∧ 0 < r ∧
      (∀ p ∈ D.trace, ‖Complex.equivRealProdCLM.symm p‖ < r) ∧
      (∀ i, Continuous (out i) ∧ InjOn (out i) (Icc 0 1) ∧ out i 0 = D.point (port i) ∧
        out i '' Ioc 0 1 ⊆ connectedComponentIn D.traceᶜ w ∧
        ‖Complex.equivRealProdCLM.symm (out i 1)‖ = r ∧
        ∀ t ∈ Ico (0 : ℝ) 1, ‖Complex.equivRealProdCLM.symm (out i t)‖ < r) ∧
      Pairwise (fun i j ↦ Disjoint (out i '' Icc 0 1) (out j '' Icc 0 1)) := by
  obtain ⟨D, w, R, arc, hw, pos, exterior, access, disjoint⟩ :=
    E.exists_outer_face_with_bivalent_access port degree off front
  have compact := D.trace_compact.image Complex.equivRealProdCLM.symm.continuous
  obtain ⟨r, lt, cover⟩ := compact.isBounded.subset_ball_lt R (0 : ℂ)
  have traceInside (p : ℝ × ℝ) (hp : p ∈ D.trace) :
      ‖Complex.equivRealProdCLM.symm p‖ < r := by
    simpa only [Metric.mem_ball, dist_zero_right] using
      (cover (mem_image_of_mem Complex.equivRealProdCLM.symm hp))
  have startK (i : ι) : D.point (port i) ∈ D.trace := Or.inl (mem_range_self _)
  obtain ⟨out, h, d⟩ := exists_disjoint_access_to_circle D.trace_compact lt exterior
    (fun i ↦ D.point (port i)) startK (fun i ↦ traceInside _ (startK i)) arc access disjoint
  exact ⟨D, w, r, out, hw, pos.trans lt, traceInside, h, d⟩

end Erdos64.PlanarSixHub
