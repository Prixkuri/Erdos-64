import Erdos64.ThetaSplitAssembly

namespace Erdos64
open SimpleGraph
universe u v
variable {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}

namespace Theta

private theorem pair_length (T : Theta H) (i j : Fin 3) (ne : i ≠ j) :
    (T.route i).length + (T.route j).length ≤ T.size := by
  simp only [size,Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp_all <;> omega

/-- Any two vertices of a theta can be joined using at most its total number
of edges. The carriers of different routes may meet at either pole. -/
theorem short_connections (T : Theta H) (x : W) (hx : x ∈ T.vertices)
    (y : W) (hy : y ∈ T.vertices) : ∃ p : H.Walk x y, p.IsPath ∧ p.length ≤ T.size := by
  classical
  obtain ⟨i,hi⟩ := hx
  obtain ⟨j,hj⟩ := hy
  have on_loop {v} (C : H.Walk v v) (h₁ : x ∈ C.support) (h₂ : y ∈ C.support)
      (bound : C.length ≤ T.size) : ∃ p : H.Walk x y, p.IsPath ∧ p.length ≤ T.size := by
    let R := C.rotate h₁
    have mem : y ∈ R.support := by
      rw [← Walk.mem_verts_toSubgraph, Walk.toSubgraph_rotate, Walk.mem_verts_toSubgraph]
      exact h₂
    let w := R.takeUntil y mem
    have len : R.length = C.length := by
      simpa only [Walk.length_edges] using (C.rotate_edges h₁).perm.length_eq
    exact ⟨w.bypass,w.bypass_isPath,w.length_bypass_le.trans
      ((R.length_takeUntil_le mem).trans (len ▸ bound))⟩
  have pair (a b : Fin 3) (ne : a ≠ b) (hxa : x ∈ (T.route a).support)
      (hyab : y ∈ (T.route a).support ∨ y ∈ (T.route b).support) := by
    apply on_loop ((T.route a).append (T.route b).reverse)
    · exact (Walk.mem_support_append_iff ..).mpr (Or.inl hxa)
    · rw [Walk.mem_support_append_iff,Walk.support_reverse,List.mem_reverse]
      exact hyab
    · simpa using T.pair_length a b ne
  by_cases eq : i = j
  · subst j
    by_cases h : i = 0
    · exact pair i 1 (by omega) hi (Or.inl hj)
    · exact pair i 0 h hi (Or.inl hj)
  · exact pair i j eq hi (Or.inr hj)

/-- Injection on the vertices of the theta suffices to transport its three
routes. Vertices elsewhere may be identified by the homomorphism. -/
def mapOn (T : Theta H) (f : H →g G) (inj : Set.InjOn f T.vertices) : Theta G where
  left := f T.left
  right := f T.right
  distinct := fun h => T.distinct (inj ⟨0,(T.route 0).start_mem_support⟩ ⟨0,(T.route 0).end_mem_support⟩ h)
  route i := (T.route i).map f
  simple i := by
    rw [Walk.isPath_def,Walk.support_map]
    exact (T.simple i).support_nodup.map_on (fun _ ha _ hb eq => inj ⟨i,ha⟩ ⟨i,hb⟩ eq)
  edges i j ne := by
    rw [Walk.edges_map,Walk.edges_map,List.disjoint_left]
    intro e h₁ h₂
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h₁
    obtain ⟨b,hb,eq⟩ := List.mem_map.mp h₂
    apply List.disjoint_left.mp (T.edges i j ne) ha
    suffices b = a by exact this ▸ hb
    induction a using Sym2.inductionOn with
    | _ u v =>
      induction b using Sym2.inductionOn with
      | _ w z =>
        have hu : u ∈ T.vertices := ⟨i,(T.route i).fst_mem_support_of_mem_edges ha⟩
        have hv : v ∈ T.vertices := ⟨i,(T.route i).snd_mem_support_of_mem_edges ha⟩
        have hw : w ∈ T.vertices := ⟨j,(T.route j).fst_mem_support_of_mem_edges hb⟩
        have hz : z ∈ T.vertices := ⟨j,(T.route j).snd_mem_support_of_mem_edges hb⟩
        change s(f w,f z) = s(f u,f v) at eq
        simp only [Sym2.mk_eq_mk_iff,Prod.swap_prod_mk,Prod.mk.injEq] at eq ⊢
        exact eq.imp (fun h => ⟨inj hw hu h.1,inj hz hv h.2⟩) (fun h => ⟨inj hw hv h.1,inj hz hu h.2⟩)
  meet i j ne v h₁ h₂ := by
    rw [Walk.support_map] at h₁ h₂
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h₁
    obtain ⟨b,hb,eq⟩ := List.mem_map.mp h₂
    exact (T.meet i j ne a ha ((inj ⟨j,hb⟩ ⟨i,ha⟩ eq) ▸ hb)).imp (congrArg f) (congrArg f)

@[simp] theorem size_mapOn (T : Theta H) (f : H →g G) (inj : Set.InjOn f T.vertices) :
    (T.mapOn f inj).size = T.size := by simp [size,mapOn]

end Theta

theorem PortGrouping.projects_theta [Fintype V] [DecidableRel G.Adj]
    {L : ℕ} (A : ∀ v, PortGrouping G v L)
    (T : Theta (portSplit (PortGrouping.assignment A))) (small : T.size ≤ L) :
    ∃ S : Theta G, S.size = T.size := by
  let f := portProjection (PortGrouping.assignment A)
  have inj : Set.InjOn f T.vertices := by
    apply injOn_of_short_connections f L (portProjection_local _) (portProjection_closes _ _
      (fun {v} => (A v).same_owner_on_cycle))
    intro a ha b hb
    obtain ⟨p,hp,hl⟩ := T.short_connections a ha b hb
    exact ⟨p,hp,hl.trans small⟩
  exact ⟨T.mapOn f inj,T.size_mapOn f inj⟩

open scoped Classical in
/-- The marked vertices are pulled back through singleton fibers. -/
noncomputable def PortGrouping.markedEquiv [Fintype V] [DecidableRel G.Adj]
    {L : ℕ} (A : ∀ v, PortGrouping G v L) (marks : Set V)
    (low : ∀ v ∈ marks, G.degree v ≤ 2) :
    {a : Σ v, ↥(A v).parts // a.1 ∈ marks} ≃ ↥marks where
  toFun a := ⟨a.val.1,a.property⟩
  invFun v := ⟨⟨v.val,⟨G.neighborFinset v.val,by rw [(A v.val).low (low _ v.property)]; simp⟩⟩,v.property⟩
  left_inv := by
    rintro ⟨⟨v,i⟩,hv⟩
    apply Subtype.ext
    apply congrArg (Sigma.mk v)
    exact Fintype.card_le_one_iff.mp (PortGrouping.low_copies A (low v hv)).le _ _
  right_inv _ := rfl

open scoped Classical in
/-- Split a finite graph into degree-at-most-six copies at a prescribed scale.
The marked degree-two vertices keep their degree, their number, and all
forbidden positive path lengths through that scale. -/
theorem exists_bounded_theta_split [Fintype V] [DecidableRel G.Adj] (L : ℕ)
    (free : ∀ T : Theta G, 2*L-1 < T.size) (marks : Set V)
    (markedDegree : ∀ v ∈ marks, G.degree v = 2) (forbidden : Set ℕ)
    (avoid : ∀ {a b}, a ∈ marks → b ∈ marks → a ≠ b → ∀ p : G.Walk a b,
      p.IsPath → p.length ≤ L → p.length ∉ forbidden) :
    ∃ (W : Type u) (_ : Fintype W) (H : SimpleGraph W) (_ : DecidableRel H.Adj) (M : Set W),
      (∀ w, H.degree w ≤ 6) ∧ (∀ w ∈ M, H.degree w = 2) ∧ Nat.card M = Nat.card marks ∧
      Nat.card {w // H.degree w ≤ 2 ∧ w ∉ M} = Nat.card {v // G.degree v ≤ 2 ∧ v ∉ marks} ∧
      H.edgeFinset.card = G.edgeFinset.card ∧ Fintype.card V ≤ Fintype.card W ∧
      3 * Fintype.card W ≤ 3 * Fintype.card V + 2 * G.edgeFinset.card ∧
      (∀ T : Theta H, L < T.size) ∧
      ∀ {a b}, a ∈ M → b ∈ M → a ≠ b → ∀ p : H.Walk a b,
        p.IsPath → p.length ≤ L → p.length ∉ forbidden := by
  classical
  let A := shortCycleGroups G L free
  let W := Σ v, ↥(A v).parts
  let H := portSplit (PortGrouping.assignment A)
  let M : Set W := fun w => w.1 ∈ marks
  have low (v) (hv : v ∈ marks) := (markedDegree v hv).le
  have ord := PortGrouping.order_bounds A
  refine ⟨W,inferInstance,H,inferInstance,M,PortGrouping.bounded_degree A,?_,
    Nat.card_congr (PortGrouping.markedEquiv A marks low),?_,card_edges_portSplit _,ord.1,ord.2,?_,?_⟩
  · rintro ⟨v,i⟩ hv
    exact (PortGrouping.low_degree_eq A (low v hv) i).trans (markedDegree v hv)
  · let bad : Set V := {v | G.degree v ≤ 2 ∧ v ∉ marks}
    have iffBad (w : W) : (H.degree w ≤ 2 ∧ w ∉ M) ↔ w.1 ∈ bad := by
      obtain ⟨v,i⟩ := w
      by_cases h : G.degree v ≤ 2
      · change ((portSplit (PortGrouping.assignment A)).degree ⟨v,i⟩ ≤ 2 ∧ v ∉ marks) ↔ G.degree v ≤ 2 ∧ v ∉ marks
        rw [PortGrouping.low_degree_eq A h]
      · have big := (PortGrouping.high_copy_degrees A (v := v) (by omega) i).1
        change ((portSplit (PortGrouping.assignment A)).degree ⟨v,i⟩ ≤ 2 ∧ v ∉ marks) ↔ G.degree v ≤ 2 ∧ v ∉ marks
        omega
    exact Nat.card_congr ((Equiv.subtypeEquivRight iffBad).trans
      (PortGrouping.markedEquiv A bad (fun _ h => h.1)))
  · intro T
    by_contra! small
    obtain ⟨S,hS⟩ := PortGrouping.projects_theta A T small
    have h := free S
    omega
  · intro a b ha hb ne p hp hl
    obtain ⟨ab,path,len⟩ := PortGrouping.marked_path_projects A marks low ha ne p hp hl
    rw [← len]
    exact avoid ha hb ab _ path (len.trans_le hl)

end Erdos64
