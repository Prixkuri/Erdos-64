import Erdos64.PlanarRotation

namespace Erdos64.PlanarSixHub

open Set SimpleGraph
open scoped Classical

variable {V : Type*} {G : SimpleGraph V}

/-- A plane drawing with arbitrary embedded arcs as edges. The two directions
of each edge have reversed parameterizations. Open arcs avoid every vertex
and are disjoint for different unoriented edges. -/
structure CurveEmbedding (G : SimpleGraph V) where
  point : V → ℝ × ℝ
  injective : Function.Injective point
  arc : ∀ ⦃u v⦄, G.Adj u v → ℝ → ℝ × ℝ
  continuousOn : ∀ ⦃u v⦄ (e : G.Adj u v), ContinuousOn (arc e) (Icc 0 1)
  injOn : ∀ ⦃u v⦄ (e : G.Adj u v), InjOn (arc e) (Icc 0 1)
  start : ∀ ⦃u v⦄ (e : G.Adj u v), arc e 0 = point u
  finish : ∀ ⦃u v⦄ (e : G.Adj u v), arc e 1 = point v
  reverse : ∀ ⦃u v⦄ (e : G.Adj u v) ⦃t : ℝ⦄, t ∈ Icc 0 1 → arc e.symm (1 - t) = arc e t
  avoidsVertex : ∀ ⦃u v⦄ (e : G.Adj u v) (w : V), point w ∉ arc e '' Ioo 0 1
  disjointInterior : ∀ ⦃u v w z⦄ (e : G.Adj u v) (f : G.Adj w z),
    DistinctEdges u v w z → Disjoint (arc e '' Ioo 0 1) (arc f '' Ioo 0 1)

namespace CurveEmbedding

/-- Keep all vertices and the original arcs of the retained edges. -/
def restrictEdges (E : CurveEmbedding G) {H : SimpleGraph V} (h : H ≤ G) :
    CurveEmbedding H where
  point := E.point
  injective := E.injective
  arc := fun _ _ e ↦ E.arc (h e)
  continuousOn := fun _ _ e ↦ E.continuousOn (h e)
  injOn := fun _ _ e ↦ E.injOn (h e)
  start := fun _ _ e ↦ E.start (h e)
  finish := fun _ _ e ↦ E.finish (h e)
  reverse := fun _ _ e _ ht ↦ E.reverse (h e) ht
  avoidsVertex := fun _ _ e w ↦ E.avoidsVertex (h e) w
  disjointInterior := fun _ _ _ _ e f distinct ↦ E.disjointInterior (h e) (h f) distinct

/-- The occupied set of the drawing, including isolated vertices. -/
def trace (E : CurveEmbedding G) : Set (ℝ × ℝ) :=
  range E.point ∪ ⋃ e : {uv : V × V // G.Adj uv.1 uv.2}, E.arc e.property '' Icc 0 1

theorem trace_compact [Finite V] (E : CurveEmbedding G) : IsCompact E.trace :=
  (Set.finite_range E.point).isCompact.union
    (isCompact_iUnion fun e ↦ isCompact_Icc.image_of_continuousOn (E.continuousOn e.property))

/-- Restrict the drawing to an induced subgraph, without moving any arc. -/
def induce (E : CurveEmbedding G) (U : Set V) : CurveEmbedding (G.induce U) where
  point v := E.point v.val
  injective := fun _ _ h ↦ Subtype.ext (E.injective h)
  arc := fun _ _ h ↦ E.arc h
  continuousOn := fun _ _ h ↦ E.continuousOn h
  injOn := fun _ _ h ↦ E.injOn h
  start := fun _ _ h ↦ E.start h
  finish := fun _ _ h ↦ E.finish h
  reverse := fun _ _ h _ ht ↦ E.reverse h ht
  avoidsVertex := fun _ _ h w ↦ E.avoidsVertex h w.val
  disjointInterior := fun _ _ _ _ h j different ↦ E.disjointInterior h j
    ⟨fun eq ↦ different.1 ⟨Subtype.ext eq.1, Subtype.ext eq.2⟩,
      fun eq ↦ different.2 ⟨Subtype.ext eq.1, Subtype.ext eq.2⟩⟩

/-- The union of the three closed edge arcs. -/
def triangleTrace (E : CurveEmbedding G) {x p q : V}
    (xp : G.Adj x p) (xq : G.Adj x q) (pq : G.Adj p q) : Set (ℝ × ℝ) :=
  E.arc xp '' Icc 0 1 ∪ (E.arc xq '' Icc 0 1 ∪ E.arc pq '' Icc 0 1)

/-- Restriction leaves the trace of a retained triangle unchanged. -/
theorem induce_triangleTrace (E : CurveEmbedding G) (U : Set V) {x p q : U}
    (xp : (G.induce U).Adj x p) (xq : (G.induce U).Adj x q) (pq : (G.induce U).Adj p q) :
    (E.induce U).triangleTrace xp xq pq = E.triangleTrace xp xq pq := rfl

variable (E : CurveEmbedding G)

/-- Reversing the parameterization leaves the closed arc unchanged. -/
theorem reverse_arc_image {u v : V} (e : G.Adj u v) :
    E.arc e.symm '' Icc 0 1 = E.arc e '' Icc 0 1 := by
  have inclusion {a b : V} (h : G.Adj a b) : E.arc h '' Icc 0 1 ⊆ E.arc h.symm '' Icc 0 1 := by
    rintro y ⟨t, ht, rfl⟩
    exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, E.reverse h ht⟩
  exact (inclusion e.symm).antisymm (inclusion e)

/-- Cyclically relabeling the corners does not change the triangle trace. -/
theorem triangleTrace_cycle {x p q : V} (xp : G.Adj x p) (xq : G.Adj x q) (pq : G.Adj p q) :
    E.triangleTrace pq xp.symm xq.symm = E.triangleTrace xp xq pq := by
  unfold triangleTrace
  rw [E.reverse_arc_image xp, E.reverse_arc_image xq]
  ac_rfl

/-- Exchanging the two other corners preserves the triangle trace. -/
theorem triangleTrace_swap {x p q : V} (xp : G.Adj x p) (xq : G.Adj x q) (pq : G.Adj p q) :
    E.triangleTrace xq xp pq.symm = E.triangleTrace xp xq pq := by
  unfold triangleTrace
  rw [E.reverse_arc_image pq]
  ac_rfl

/-- A triangle trace is compact because each of its three arcs is a
continuous image of the closed parameter interval. -/
theorem triangleTrace_compact {x p q : V}
    (xp : G.Adj x p) (xq : G.Adj x q) (pq : G.Adj p q) :
    IsCompact (E.triangleTrace xp xq pq) :=
  (isCompact_Icc.image_of_continuousOn (E.continuousOn xp)).union
    ((isCompact_Icc.image_of_continuousOn (E.continuousOn xq)).union
      (isCompact_Icc.image_of_continuousOn (E.continuousOn pq)))

theorem mem_closedArc {u v : V} (e : G.Adj u v) {z : ℝ × ℝ} :
    z ∈ E.arc e '' Icc 0 1 ↔ z = E.point u ∨ z = E.point v ∨ z ∈ E.arc e '' Ioo 0 1 := by
  constructor
  · rintro ⟨t, ⟨lo, hi⟩, rfl⟩
    rcases eq_or_lt_of_le lo with eq | lt
    · exact Or.inl (by rw [← eq, E.start])
    rcases lt_or_eq_of_le hi with lt' | eq
    · exact Or.inr (Or.inr ⟨t, ⟨lt, lt'⟩, rfl⟩)
    · exact Or.inr (Or.inl (by rw [eq, E.finish]))
  · rintro (rfl | rfl | ⟨t, ht, rfl⟩)
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, E.start e⟩
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, E.finish e⟩
    · exact ⟨t, Ioo_subset_Icc_self ht, rfl⟩

/-- The only graph vertices on a triangle trace are its three corners. -/
theorem point_mem_triangleTrace {x p q w : V}
    (xp : G.Adj x p) (xq : G.Adj x q) (pq : G.Adj p q) :
    E.point w ∈ E.triangleTrace xp xq pq ↔ w = x ∨ w = p ∨ w = q := by
  simp only [triangleTrace, mem_union, E.mem_closedArc, E.injective.eq_iff,
    E.avoidsVertex, or_false]
  tauto

theorem interior_disjoint_closedArc {u v w z : V} (e : G.Adj u v) (f : G.Adj w z)
    (different : DistinctEdges u v w z) :
    Disjoint (E.arc e '' Ioo 0 1) (E.arc f '' Icc 0 1) := by
  refine Set.disjoint_left.mpr fun {_} h₁ h₂ ↦ ?_
  rcases (E.mem_closedArc f).mp h₂ with rfl | rfl | mem
  · exact E.avoidsVertex e w h₁
  · exact E.avoidsVertex e z h₁
  · exact Set.disjoint_left.mp (E.disjointInterior e f different) h₁ mem

theorem interior_preconnected {u v : V} (e : G.Adj u v) :
    IsPreconnected (E.arc e '' Ioo 0 1) :=
  isPreconnected_Ioo.image _ ((E.continuousOn e).mono Ioo_subset_Icc_self)

theorem closedArc_subset_closure_interior {u v : V} (e : G.Adj u v) :
    E.arc e '' Icc 0 1 ⊆ closure (E.arc e '' Ioo 0 1) := by
  have closed : closure (Ioo (0 : ℝ) 1) = Icc 0 1 := closure_Ioo zero_ne_one
  rw [← closed]
  exact ContinuousOn.image_closure (closed.symm ▸ E.continuousOn e)

end CurveEmbedding

/-- A plane chart isotopic to the identity. Both the maps and their inverses
vary continuously, fixing the choice of orientation of the chart. -/
structure OrientedPlaneChart where
  homeo : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)
  isotopy : ∃ path : (↑(Icc (0 : ℝ) 1)) → (ℝ × ℝ) ≃ₜ (ℝ × ℝ),
    Continuous (fun t : (↑(Icc (0 : ℝ) 1)) × (ℝ × ℝ) ↦ path t.1 t.2) ∧
    Continuous (fun t : (↑(Icc (0 : ℝ) 1)) × (ℝ × ℝ) ↦ (path t.1).symm t.2) ∧
    path ⟨0, ⟨le_rfl, zero_le_one⟩⟩ = Homeomorph.refl _ ∧
    path ⟨1, ⟨zero_le_one, le_rfl⟩⟩ = homeo

/-- In an oriented chart the initial image of each incident arc is a
nondegenerate segment, with different outward rays for different neighbors. -/
structure LocalCurveRays (E : CurveEmbedding G) (v : V) where
  chart : OrientedPlaneChart
  tip : G.neighborSet v → ℝ × ℝ
  away : ∀ a, tip a ≠ chart.homeo (E.point v)
  distinct : Function.Injective (fun a ↦ rayAngle (chart.homeo (E.point v)) (tip a))
  initial : ∀ a, ∃ t ∈ Ioc (0 : ℝ) 1,
    chart.homeo '' (E.arc a.property '' Icc 0 t) =
      linePoint (chart.homeo (E.point v)) (tip a) '' Icc 0 1

/-- Close to a charted vertex, only its initial rays and the vertex itself
can meet the drawing. Finiteness allows all other pieces to be excluded by
one neighborhood. -/
theorem LocalCurveRays.trace_near_vertex [Finite V] {E : CurveEmbedding G} {x : V}
    (R : LocalCurveRays E x) :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ R.chart.homeo (E.point x) ∈ U ∧
      ∀ z ∈ U, z ∈ R.chart.homeo '' E.trace →
        z = R.chart.homeo (E.point x) ∨ ∃ a : G.neighborSet x,
          z ∈ linePoint (R.chart.homeo (E.point x)) (R.tip a) '' Icc 0 1 := by
  classical
  choose t ht initial using R.initial
  let f := R.chart.homeo
  let N := {uv : V × V // G.Adj uv.1 uv.2 ∧ uv.1 ≠ x ∧ uv.2 ≠ x}
  let nonincident := ⋃ e : N, E.arc e.property.1 '' Icc 0 1
  let tails := ⋃ a : G.neighborSet x, E.arc a.property '' Icc (t a) 1
  let bad := E.point '' ({x}ᶜ : Set V) ∪ (nonincident ∪ tails)
  have compact : IsCompact bad := by
    exact ((Set.toFinite _).image E.point).isCompact.union
      ((isCompact_iUnion fun e : N ↦ isCompact_Icc.image_of_continuousOn
        (E.continuousOn e.property.1)).union
        (isCompact_iUnion fun a ↦ isCompact_Icc.image_of_continuousOn
          ((E.continuousOn a.property).mono (Icc_subset_Icc_left (ht a).1.le))))
  have avoid : E.point x ∉ bad := by
    rintro (⟨y, hy, eq⟩ | hn | ht')
    · exact hy (E.injective eq)
    · obtain ⟨e, he⟩ := mem_iUnion.mp hn
      rcases (E.mem_closedArc e.property.1).mp he with eq | eq | h
      · exact e.property.2.1 (E.injective eq).symm
      · exact e.property.2.2 (E.injective eq).symm
      · exact E.avoidsVertex e.property.1 x h
    · obtain ⟨a, ha⟩ := mem_iUnion.mp ht'
      obtain ⟨s, hs, eq⟩ := ha
      have s0 : 0 < s := (ht a).1.trans_le hs.1
      exact s0.ne' (E.injOn a.property ⟨s0.le, hs.2⟩ ⟨le_rfl, zero_le_one⟩
        (eq.trans (E.start a.property).symm))
  refine ⟨(f '' bad)ᶜ, (compact.image f.continuous).isClosed.isOpen_compl, ?_, ?_⟩
  · rintro ⟨z, hz, eq⟩
    exact avoid (f.injective eq ▸ hz)
  rintro _ hz ⟨z, trace, rfl⟩
  have off : z ∉ bad := fun h ↦ hz ⟨z, h, rfl⟩
  have incident {v : V} (e : G.Adj x v) (h : z ∈ E.arc e '' Icc 0 1) :
      ∃ a : G.neighborSet x, f z ∈ linePoint (f (E.point x)) (R.tip a) '' Icc 0 1 := by
    let a : G.neighborSet x := ⟨v, e⟩
    obtain ⟨s, hs, eq⟩ := h
    have before : s ≤ t a := by
      by_contra! later
      exact off (Or.inr (Or.inr (mem_iUnion.mpr ⟨a, s, ⟨later.le, hs.2⟩, eq⟩)))
    refine ⟨a, ?_⟩
    exact (initial a) ▸ (show f z ∈ f '' (E.arc a.property '' Icc 0 (t a)) from
      ⟨z, ⟨s, ⟨hs.1, before⟩, eq⟩, rfl⟩)
  rcases trace with ⟨v, rfl⟩ | h
  · have eq : v = x := by
      by_contra ne
      exact off (Or.inl ⟨v, ne, rfl⟩)
    exact Or.inl (congrArg (f ∘ E.point) eq)
  · obtain ⟨⟨⟨u, v⟩, e⟩, he⟩ := mem_iUnion.mp h
    by_cases eu : u = x
    · subst u
      exact Or.inr (incident e he)
    by_cases ev : v = x
    · subst v
      exact Or.inr (incident e.symm ((E.reverse_arc_image e).symm ▸ he))
    exact (off (Or.inr (Or.inl (mem_iUnion.mpr ⟨⟨(u, v), e, eu, ev⟩, he⟩)))).elim

/-- An angular sector that contains a ray also contains points on the
corresponding open edge arc arbitrarily close to the base vertex. -/
theorem LocalCurveRays.openArc_meets_raySector {E : CurveEmbedding G} {x : V}
    (R : LocalCurveRays E x) (a : G.neighborSet x) (b : ℝ × ℝ) {r l u : ℝ}
    (hr : 0 < r)
    (angle : let o := R.chart.homeo (E.point x)
      ccwDistance (rayAngle o b) (rayAngle o (R.tip a)) ∈ Ioo l u) :
    ∃ z ∈ E.arc a.property '' Ioo 0 1,
      R.chart.homeo z ∈ raySector (R.chart.homeo (E.point x)) b r l u := by
  let f := R.chart.homeo
  let o := f (E.point x)
  obtain ⟨t, ht, initial⟩ := R.initial a
  let rad (s : ℝ) := rayRadius o (f (E.arc a.property s))
  have cont : ContinuousOn rad (Icc 0 1) :=
    ((continuous_rayRadius o).comp f.continuous).comp_continuousOn (E.continuousOn a.property)
  have atZero : rad 0 = 0 := by
    change rayRadius o (f (E.arc a.property 0)) = 0
    rw [E.start]
    exact rayRadius_self o
  obtain ⟨ε, εpos, near⟩ := Metric.continuousWithinAt_iff.mp
    (cont 0 ⟨le_rfl, zero_le_one⟩) r hr
  let s := min t ε / 2
  have s0 : 0 < s := half_pos (lt_min ht.1 εpos)
  have st : s < t := (half_lt_self (lt_min ht.1 εpos)).trans_le (min_le_left _ _)
  have sε : s < ε := (half_lt_self (lt_min ht.1 εpos)).trans_le (min_le_right _ _)
  have hs : s ∈ Ioo (0 : ℝ) 1 := ⟨s0, st.trans_le ht.2⟩
  have close := near (Ioo_subset_Icc_self hs) (show dist s 0 < ε by
    rwa [Real.dist_eq, sub_zero, abs_of_pos s0])
  rw [Real.dist_eq, atZero, sub_zero, abs_of_nonneg (show 0 ≤ rad s from norm_nonneg _)] at close
  have away : f (E.arc a.property s) ≠ o := fun eq ↦ s0.ne'
    (E.injOn a.property (Ioo_subset_Icc_self hs) ⟨le_rfl, zero_le_one⟩
      ((f.injective eq).trans (E.start a.property).symm))
  have pos : 0 < rad s :=
    lt_of_le_of_ne (norm_nonneg _) (fun h ↦ away (rayRadius_eq_zero.mp h.symm))
  have mem : f (E.arc a.property s) ∈ linePoint o (R.tip a) '' Icc 0 1 := by
    exact initial ▸ (show f (E.arc a.property s) ∈
      f '' (E.arc a.property '' Icc 0 t) from ⟨_, ⟨s, ⟨s0.le, st.le⟩, rfl⟩, rfl⟩)
  obtain ⟨v, hv, hv'⟩ := mem
  have vpos : 0 < v := lt_of_le_of_ne hv.1 fun eq ↦ away (by
    rw [← hv', ← eq]
    simp [linePoint])
  refine ⟨E.arc a.property s, ⟨s, hs, rfl⟩, ⟨⟨pos, close⟩, ?_⟩⟩
  change ccwDistance (rayAngle o b) (rayAngle o (f (E.arc a.property s))) ∈ Ioo l u
  rwa [← hv', rayAngle_linePoint o (R.tip a) vpos]

/-- A curve embedding equipped with oriented local charts that exhibit the
geometric rotation. Existence of these charts for an arbitrary curve embedding
is not built into `CurveEmbedding`. -/
structure ChartedCurveEmbedding (G : SimpleGraph V) extends CurveEmbedding G where
  rays : ∀ v, LocalCurveRays toCurveEmbedding v

namespace ChartedCurveEmbedding

variable (E : ChartedCurveEmbedding G)

/-- The induced pieces use the original arcs and the same charts at the
retained vertices, with the missing rays omitted. -/
def induce (U : Set V) : ChartedCurveEmbedding (G.induce U) where
  toCurveEmbedding := E.toCurveEmbedding.induce U
  rays v :=
    { chart := (E.rays v.val).chart
      tip := (E.rays v.val).tip ∘ inducedNeighbor v
      away := fun a ↦ (E.rays v.val).away (inducedNeighbor v a)
      distinct := (E.rays v.val).distinct.comp (inducedNeighbor v).injective
      initial := fun a ↦ (E.rays v.val).initial (inducedNeighbor v a) }

/-- Counterclockwise successor of the initial edge rays in the oriented chart. -/
noncomputable def rotation [∀ v, Fintype (G.neighborSet v)] (v : V) :
    Equiv.Perm (G.neighborSet v) :=
  rotationOfAngles (fun a ↦ rayAngle ((E.rays v).chart.homeo (E.point v)) ((E.rays v).tip a))
    (E.rays v).distinct

/-- The rotation on an induced piece is the first-return restriction of the
original embedding's rotation. -/
theorem rotation_induce [∀ v, Fintype (G.neighborSet v)] (U : Set V)
    [∀ v, Fintype ((G.induce U).neighborSet v)] :
    RotationRestrictsTo E.rotation (E.induce U).rotation :=
  rotationOfNeighborAngles_restrict (U := U)
    (fun v a ↦ rayAngle ((E.rays v).chart.homeo (E.point v)) ((E.rays v).tip a))
    (fun v ↦ (E.rays v).distinct) (fun _ _ ↦ Complex.arg_mem_Ioc _)

end ChartedCurveEmbedding

/-- The bounded and unbounded open regions complementary to a triangle
trace. Existence of these data is a separate topological theorem. -/
structure OpenTriangleSides (trace : Set (ℝ × ℝ)) where
  inner : Set (ℝ × ℝ)
  outer : Set (ℝ × ℝ)
  innerOpen : IsOpen inner
  outerOpen : IsOpen outer
  innerConnected : IsConnected inner
  outerConnected : IsConnected outer
  innerBounded : Bornology.IsBounded inner
  outerUnbounded : ¬ Bornology.IsBounded outer
  disjoint : Disjoint inner outer
  complement : inner ∪ outer = traceᶜ

namespace CurveEmbedding

variable {x p q : V} (E : CurveEmbedding G) (xp : G.Adj x p) (xq : G.Adj x q)
  (pq : G.Adj p q)

/-- Vertex set on the closed inner side. -/
def innerVertices (S : OpenTriangleSides (E.triangleTrace xp xq pq)) : Set V :=
  {w | w = x ∨ w = p ∨ w = q} ∪ E.point ⁻¹' S.inner

/-- Vertex set on the closed outer side. -/
def outerVertices (S : OpenTriangleSides (E.triangleTrace xp xq pq)) : Set V :=
  {w | w = x ∨ w = p ∨ w = q} ∪ E.point ⁻¹' S.outer

variable (S : OpenTriangleSides (E.triangleTrace xp xq pq))

theorem split_boundary (w : V) :
    w ∈ E.outerVertices xp xq pq S ∧ w ∈ E.innerVertices xp xq pq S ↔
      w = x ∨ w = p ∨ w = q := by
  simp only [outerVertices, innerVertices, mem_union, mem_setOf_eq, mem_preimage]
  exact ⟨fun h ↦ h.1.elim id (fun ho ↦ h.2.elim id
    (fun hi ↦ (Set.disjoint_left.mp S.disjoint hi ho).elim)),
    fun h ↦ ⟨Or.inl h, Or.inl h⟩⟩

theorem split_cover (w : V) : w ∈ E.outerVertices xp xq pq S ∨ w ∈ E.innerVertices xp xq pq S := by
  by_cases h : w = x ∨ w = p ∨ w = q
  · exact Or.inl (Or.inl h)
  · have side : E.point w ∈ S.inner ∪ S.outer := by
      rw [S.complement, mem_compl_iff, E.point_mem_triangleTrace xp xq pq]
      exact h
    exact side.elim (fun hi ↦ Or.inr (Or.inr hi)) (fun ho ↦ Or.inl (Or.inr ho))

/-- An edge other than the three boundary edges runs on just one open side;
each endpoint is either on that side or a corner of the triangle. -/
theorem split_edge_interior {u v : V} (e : G.Adj u v)
    (d₁ : DistinctEdges u v x p) (d₂ : DistinctEdges u v x q) (d₃ : DistinctEdges u v p q) :
    (E.arc e '' Ioo 0 1 ⊆ S.outer ∧
      u ∈ E.outerVertices xp xq pq S ∧ v ∈ E.outerVertices xp xq pq S) ∨
    (E.arc e '' Ioo 0 1 ⊆ S.inner ∧
      u ∈ E.innerVertices xp xq pq S ∧ v ∈ E.innerVertices xp xq pq S) := by
  have domain : E.arc e '' Ioo 0 1 ⊆ S.inner ∪ S.outer := by
    rw [S.complement]
    intro b hb ht
    rcases ht with h | h | h
    · exact Set.disjoint_left.mp (E.interior_disjoint_closedArc e xp d₁) hb h
    · exact Set.disjoint_left.mp (E.interior_disjoint_closedArc e xq d₂) hb h
    · exact Set.disjoint_left.mp (E.interior_disjoint_closedArc e pq d₃) hb h
  have closed (U : Set (ℝ × ℝ)) (h : E.arc e '' Ioo 0 1 ⊆ U) :
      E.point u ∈ closure U ∧ E.point v ∈ closure U := by
    have sub := (E.closedArc_subset_closure_interior e).trans (closure_mono h)
    exact ⟨sub ((E.mem_closedArc e).mpr (Or.inl rfl)),
      sub ((E.mem_closedArc e).mpr (Or.inr (Or.inl rfl)))⟩
  have outside {w : V} (h : E.point w ∈ closure S.outer) :
      w ∈ E.outerVertices xp xq pq S := by
    rcases E.split_cover xp xq pq S w with ho | hi
    · exact ho
    rcases hi with ht | hi
    · exact Or.inl ht
    · exact (Set.disjoint_left.mp (S.disjoint.closure_right S.innerOpen) hi h).elim
  have inside {w : V} (h : E.point w ∈ closure S.inner) :
      w ∈ E.innerVertices xp xq pq S := by
    rcases E.split_cover xp xq pq S w with ho | hi
    · rcases ho with ht | ho
      · exact Or.inl ht
      · exact (Set.disjoint_left.mp (S.disjoint.closure_left S.outerOpen) h ho).elim
    · exact hi
  rcases (E.interior_preconnected e).subset_or_subset S.innerOpen S.outerOpen S.disjoint domain
    with hi | ho
  · exact Or.inr ⟨hi, inside (closed _ hi).1, inside (closed _ hi).2⟩
  · exact Or.inl ⟨ho, outside (closed _ ho).1, outside (closed _ ho).2⟩

/-- The two incident boundary arcs are the entire triangle trace near a corner,
in the coordinates of its local chart. -/
theorem triangleTrace_chart_near_corner (R : LocalCurveRays E x) :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ R.chart.homeo (E.point x) ∈ U ∧
      U ∩ (R.chart.homeo '' E.triangleTrace xp xq pq) =
        U ∩ (linePoint (R.chart.homeo (E.point x)) (R.tip ⟨p, xp⟩) '' Icc 0 1 ∪
          linePoint (R.chart.homeo (E.point x)) (R.tip ⟨q, xq⟩) '' Icc 0 1) := by
  let f := R.chart.homeo
  obtain ⟨s, hs, hp⟩ := R.initial ⟨p, xp⟩
  obtain ⟨t, ht, hq⟩ := R.initial ⟨q, xq⟩
  let tails := E.arc xp '' Icc s 1 ∪ (E.arc xq '' Icc t 1 ∪ E.arc pq '' Icc 0 1)
  have compact : IsCompact tails :=
    (isCompact_Icc.image_of_continuousOn ((E.continuousOn xp).mono
      (Icc_subset_Icc_left hs.1.le))).union
      ((isCompact_Icc.image_of_continuousOn ((E.continuousOn xq).mono
        (Icc_subset_Icc_left ht.1.le))).union
        (isCompact_Icc.image_of_continuousOn (E.continuousOn pq)))
  have avoidsTail {v : V} (e : G.Adj x v) {r : ℝ} (hr : 0 < r) :
      E.point x ∉ E.arc e '' Icc r 1 := by
    rintro ⟨u, hu, he⟩
    have eq := E.injOn e ⟨hr.le.trans hu.1, hu.2⟩
      (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩) (he.trans (E.start e).symm)
    exact (hr.trans_le hu.1).ne' eq
  have avoidsOpposite : E.point x ∉ E.arc pq '' Icc 0 1 := by
    rw [E.mem_closedArc pq]
    exact not_or_intro (fun h ↦ xp.ne (E.injective h))
      (not_or_intro (fun h ↦ xq.ne (E.injective h)) (E.avoidsVertex pq x))
  have avoids : E.point x ∉ tails :=
    not_or_intro (avoidsTail xp hs.1) (not_or_intro (avoidsTail xq ht.1) avoidsOpposite)
  refine ⟨(f '' tails)ᶜ, (compact.image f.continuous).isClosed.isOpen_compl, ?_, ?_⟩
  · rintro ⟨a, ha, eq⟩
    exact avoids (f.injective eq ▸ ha)
  have split {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
      Icc (0 : ℝ) 1 = Icc 0 r ∪ Icc r 1 := by
    ext a
    exact ⟨fun ha ↦ (le_total a r).elim (fun h ↦ Or.inl ⟨ha.1, h⟩)
      (fun h ↦ Or.inr ⟨h, ha.2⟩),
      fun ha ↦ ha.elim (fun h ↦ ⟨h.1, h.2.trans hr.2⟩)
        (fun h ↦ ⟨hr.1.le.trans h.1, h.2⟩)⟩
  have trace : E.triangleTrace xp xq pq =
      (E.arc xp '' Icc 0 s ∪ E.arc xq '' Icc 0 t) ∪ tails := by
    have splitArc {v : V} (e : G.Adj x v) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
        E.arc e '' Icc 0 1 = E.arc e '' Icc 0 r ∪ E.arc e '' Icc r 1 := by
      calc
        _ = E.arc e '' (Icc 0 r ∪ Icc r 1) := congrArg (fun A ↦ E.arc e '' A) (split hr)
        _ = _ := image_union _ _ _
    unfold triangleTrace tails
    rw [splitArc xp hs, splitArc xq ht]
    ext a
    simp only [mem_union]
    tauto
  have imageTrace : f '' E.triangleTrace xp xq pq =
      (f '' (E.arc xp '' Icc 0 s) ∪ f '' (E.arc xq '' Icc 0 t)) ∪ f '' tails := by
    rw [trace, image_union, image_union]
  change (f '' tails)ᶜ ∩ (f '' E.triangleTrace xp xq pq) = _
  rw [imageTrace]
  change _ ∩ ((R.chart.homeo '' (E.arc xp '' Icc 0 s) ∪
    R.chart.homeo '' (E.arc xq '' Icc 0 t)) ∪ f '' tails) = _
  rw [hp, hq]
  ext a
  simp only [mem_inter_iff, mem_compl_iff, mem_union]
  tauto

/-- Every non-base point on an initial segment to a non-boundary neighbor
belongs to the chart image of the same open side as that neighbor. -/
theorem initialSegment_subset_side (R : LocalCurveRays E x) {w : V}
    (e : G.Adj x w) (off : OffTriangle x p q w) :
    (E.point w ∈ S.outer ∧
      linePoint (R.chart.homeo (E.point x)) (R.tip ⟨w, e⟩) '' Ioc 0 1 ⊆
        R.chart.homeo '' S.outer) ∨
    (E.point w ∈ S.inner ∧
      linePoint (R.chart.homeo (E.point x)) (R.tip ⟨w, e⟩) '' Ioc 0 1 ⊆
        R.chart.homeo '' S.inner) := by
  obtain ⟨s, hs, initial⟩ := R.initial ⟨w, e⟩
  have segment {A : Set (ℝ × ℝ)} (sub : E.arc e '' Ioo 0 1 ⊆ A) (endMem : E.point w ∈ A) :
      linePoint (R.chart.homeo (E.point x)) (R.tip ⟨w, e⟩) '' Ioc 0 1 ⊆
        R.chart.homeo '' A := by
    rintro z ⟨r, hr, rfl⟩
    have mem : linePoint (R.chart.homeo (E.point x)) (R.tip ⟨w, e⟩) r ∈
        R.chart.homeo '' (E.arc e '' Icc 0 s) := by
      rw [initial]
      exact ⟨r, ⟨hr.1.le, hr.2⟩, rfl⟩
    obtain ⟨_, ⟨t, ht, rfl⟩, he⟩ := mem
    have ht₀ : 0 < t := by
      apply lt_of_le_of_ne ht.1
      intro eq
      rw [← eq, E.start] at he
      have coord (a b : ℝ) (h : a = (1 - r) * a + r * b) : b = a := by
        have zero : r * (b - a) = 0 := by linarith only [h]
        exact sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left hr.1.ne')
      apply R.away ⟨w, e⟩
      exact Prod.ext (coord _ _ (congrArg Prod.fst he)) (coord _ _ (congrArg Prod.snd he))
    refine ⟨E.arc e t, ?_, he⟩
    rcases lt_or_eq_of_le (ht.2.trans hs.2) with ht₁ | rfl
    · exact sub ⟨t, ⟨ht₀, ht₁⟩, rfl⟩
    · rwa [E.finish]
  have d₁ : DistinctEdges x w x p := ⟨fun h ↦ off.2.1 h.2, fun h ↦ off.1 h.2⟩
  have d₂ : DistinctEdges x w x q := ⟨fun h ↦ off.2.2 h.2, fun h ↦ off.1 h.2⟩
  have d₃ : DistinctEdges x w p q := ⟨fun h ↦ off.2.2 h.2, fun h ↦ off.2.1 h.2⟩
  rcases E.split_edge_interior xp xq pq S e d₁ d₂ d₃ with ⟨h, _, hw⟩ | ⟨h, _, hw⟩
  · have hm := hw.resolve_left (by simpa [OffTriangle] using off)
    exact Or.inl ⟨hm, segment h hm⟩
  · have hm := hw.resolve_left (by simpa [OffTriangle] using off)
    exact Or.inr ⟨hm, segment h hm⟩

/-- An angular sector whose intermediate initial rays would meet a side
containing no vertices gives an immediate turn in the chart rotation. -/
theorem rotation_eq_of_empty_sector [∀ v, Fintype (G.neighborSet v)]
    (D : ChartedCurveEmbedding G) {x p q : V}
    (xp : G.Adj x p) (xq : G.Adj x q) (pq : G.Adj p q)
    (S : OpenTriangleSides (D.toCurveEmbedding.triangleTrace xp xq pq))
    (A : Set (ℝ × ℝ)) (side : A = S.inner ∨ A = S.outer)
    (emptySide : ∀ w, D.point w ∉ A) :
    let R := D.rays x
    let o := R.chart.homeo (D.point x)
    let key := fun c : G.neighborSet x ↦ rayAngle o (R.tip c)
    let a : G.neighborSet x := ⟨p, xp⟩
    let b : G.neighborSet x := ⟨q, xq⟩
    (∀ c, 0 < ccwDistance (key a) (key c) →
      ccwDistance (key a) (key c) < ccwDistance (key a) (key b) →
      (linePoint o (R.tip c) '' Ioc 0 1 ∩ (R.chart.homeo '' A)).Nonempty) →
    D.rotation x a = b := by
  intro R o key a b sector
  by_contra notNext
  let c := D.rotation x a
  have ab : a ≠ b := fun h ↦ pq.ne (congrArg Subtype.val h)
  obtain ⟨pos, lt⟩ := rotationOfAngles_next (D.rays x).distinct
    (fun _ ↦ Complex.arg_mem_Ioc _) ab notNext
  have ca : c ≠ a := by
    intro h
    change 0 < ccwDistance (key a) (key c) at pos
    simp [h, ccwDistance] at pos
  have off : OffTriangle x p q c.val :=
    ⟨c.property.ne.symm, fun h ↦ ca (Subtype.ext h), fun h ↦ notNext (Subtype.ext h)⟩
  obtain ⟨z, hz, hA⟩ := sector c pos lt
  have different {B C : Set (ℝ × ℝ)} (disj : Disjoint B C)
      (hB : z ∈ R.chart.homeo '' B) (hC : z ∈ R.chart.homeo '' C) : False := by
    obtain ⟨u, hu, eq⟩ := hB
    obtain ⟨v, hv, eq'⟩ := hC
    have uv := R.chart.homeo.injective (eq.trans eq'.symm)
    exact Set.disjoint_left.mp disj hu (uv.symm ▸ hv)
  rcases D.toCurveEmbedding.initialSegment_subset_side xp xq pq S (D.rays x) c.property off
    with ⟨hv, hout⟩ | ⟨hv, hin⟩
  · rcases side with h | h
    · exact different S.disjoint (h ▸ hA) (hout hz)
    · exact emptySide c (h.symm ▸ hv)
  · rcases side with h | h
    · exact emptySide c (h.symm ▸ hv)
    · exact different S.disjoint (hin hz) (h ▸ hA)

/-- The two induced pieces contain all edges of the curve embedding. -/
theorem split_edges {u v : V} (e : G.Adj u v) :
    (u ∈ E.outerVertices xp xq pq S ∧ v ∈ E.outerVertices xp xq pq S) ∨
    (u ∈ E.innerVertices xp xq pq S ∧ v ∈ E.innerVertices xp xq pq S) := by
  have onBoundary {a b : V} (ha : a = x ∨ a = p ∨ a = q) (hb : b = x ∨ b = p ∨ b = q)
      (different : ¬ DistinctEdges u v a b) :
      u ∈ E.outerVertices xp xq pq S ∧ v ∈ E.outerVertices xp xq pq S := by
    have eq : (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
      unfold DistinctEdges at different
      tauto
    rcases eq with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact ⟨Or.inl (hu.symm ▸ ha), Or.inl (hv.symm ▸ hb)⟩
    · exact ⟨Or.inl (hu.symm ▸ hb), Or.inl (hv.symm ▸ ha)⟩
  by_cases d₁ : DistinctEdges u v x p
  swap
  · exact Or.inl (onBoundary (Or.inl rfl) (Or.inr (Or.inl rfl)) d₁)
  by_cases d₂ : DistinctEdges u v x q
  swap
  · exact Or.inl (onBoundary (Or.inl rfl) (Or.inr (Or.inr rfl)) d₂)
  by_cases d₃ : DistinctEdges u v p q
  swap
  · exact Or.inl (onBoundary (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) d₃)
  exact (E.split_edge_interior xp xq pq S e d₁ d₂ d₃).imp (·.2) (·.2)

/-- A retained nonboundary edge lies in the region of the induced piece that
retains it. In particular the outer piece has no arc in the open inner region. -/
theorem split_retained_arc {u v : V} (e : G.Adj u v)
    (d₁ : DistinctEdges u v x p) (d₂ : DistinctEdges u v x q) (d₃ : DistinctEdges u v p q) :
    ((u ∈ E.outerVertices xp xq pq S ∧ v ∈ E.outerVertices xp xq pq S) →
      E.arc e '' Ioo 0 1 ⊆ S.outer) ∧
    ((u ∈ E.innerVertices xp xq pq S ∧ v ∈ E.innerVertices xp xq pq S) →
      E.arc e '' Ioo 0 1 ⊆ S.inner) := by
  have notBoth (hu : u = x ∨ u = p ∨ u = q) (hv : v = x ∨ v = p ∨ v = q) : False := by
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact e.ne rfl
    · exact d₁.1 ⟨rfl, rfl⟩
    · exact d₂.1 ⟨rfl, rfl⟩
    · exact d₁.2 ⟨rfl, rfl⟩
    · exact e.ne rfl
    · exact d₃.1 ⟨rfl, rfl⟩
    · exact d₂.2 ⟨rfl, rfl⟩
    · exact d₃.2 ⟨rfl, rfl⟩
    · exact e.ne rfl
  have mismatch
      (ho : u ∈ E.outerVertices xp xq pq S ∧ v ∈ E.outerVertices xp xq pq S)
      (hi : u ∈ E.innerVertices xp xq pq S ∧ v ∈ E.innerVertices xp xq pq S) : False :=
    notBoth ((E.split_boundary xp xq pq S u).mp ⟨ho.1, hi.1⟩)
      ((E.split_boundary xp xq pq S v).mp ⟨ho.2, hi.2⟩)
  rcases E.split_edge_interior xp xq pq S e d₁ d₂ d₃ with ⟨ho, ends⟩ | ⟨hi, ends⟩
  · exact ⟨fun _ ↦ ho, fun h ↦ (mismatch ends h).elim⟩
  · exact ⟨fun h ↦ (mismatch h ends).elim, fun _ ↦ hi⟩

end CurveEmbedding

namespace ChartedCurveEmbedding

/-- Given straight realizations of the rotations of the two curve pieces,
with their common triangle in the required position, apply the checked
straight-line gluing theorem. The conclusion recovers both piece rotations. -/
theorem glue_triangle_straightenings [∀ v, Fintype (G.neighborSet v)]
    (E : ChartedCurveEmbedding G) {x p q : V}
    (xp : G.Adj x p) (xq : G.Adj x q) (pq : G.Adj p q)
    (S : OpenTriangleSides (E.toCurveEmbedding.triangleTrace xp xq pq)) :
    let C := E.toCurveEmbedding
    let O := C.outerVertices xp xq pq S
    let I := C.innerVertices xp xq pq S
    letI : ∀ v : O, Fintype ((G.induce O).neighborSet v) :=
      fun v ↦ Fintype.ofInjective _ (inducedNeighbor v).injective
    letI : ∀ v : I, Fintype ((G.induce I).neighborSet v) :=
      fun v ↦ Fintype.ofInjective _ (inducedNeighbor v).injective
    ∀ (outer : StraightLineRotation (G.induce O) (E.induce O).rotation)
      (inner : StraightLineRotation (G.induce I) (E.induce I).rotation),
    let ox : O := ⟨x, ((C.split_boundary xp xq pq S x).mpr (Or.inl rfl)).1⟩
    let op : O := ⟨p, ((C.split_boundary xp xq pq S p).mpr (Or.inr (Or.inl rfl))).1⟩
    let oq : O := ⟨q, ((C.split_boundary xp xq pq S q).mpr (Or.inr (Or.inr rfl))).1⟩
    let ix : I := ⟨x, ((C.split_boundary xp xq pq S x).mpr (Or.inl rfl)).2⟩
    let ip : I := ⟨p, ((C.split_boundary xp xq pq S p).mpr (Or.inr (Or.inl rfl))).2⟩
    let iq : I := ⟨q, ((C.split_boundary xp xq pq S q).mpr (Or.inr (Or.inr rfl))).2⟩
    0 < turn (outer.point ox) (outer.point op) (outer.point oq) →
    0 < turn (inner.point ix) (inner.point ip) (inner.point iq) →
    (∀ w : I, OffTriangle x p q w.val →
      Inside (inner.point ix) (inner.point ip) (inner.point iq) (inner.point w)) →
    (∀ w : O, ¬ Inside (outer.point ox) (outer.point op) (outer.point oq) (outer.point w)) →
    (∀ ⦃u v : O⦄, (G.induce O).Adj u v → ∀ t ∈ Icc (0 : ℝ) 1,
      ¬ Inside (outer.point ox) (outer.point op) (outer.point oq)
        (linePoint (outer.point u) (outer.point v) t)) →
    ∃ (rot : ∀ v, Equiv.Perm (G.neighborSet v)) (D : StraightLineRotation G rot),
      (∀ w : O, D.point w.val = outer.point w) ∧
      RotationRestrictsTo rot (E.induce O).rotation ∧
      RotationRestrictsTo rot (E.induce I).rotation := by
  dsimp only
  intro outer inner opos ipos inside outside edges
  let C := E.toCurveEmbedding
  obtain ⟨_, rot, D, agreement, _, _, _, outerOrder, innerOrder⟩ :=
    exists_glued_triangle_rotation outer inner xp xq pq
      (C.split_boundary xp xq pq S) (C.split_cover xp xq pq S)
      (fun {_ _} adj ↦ C.split_edges xp xq pq S adj)
      opos ipos inside outside @edges
  exact ⟨rot, D, agreement, outerOrder, innerOrder⟩

end ChartedCurveEmbedding

end Erdos64.PlanarSixHub
