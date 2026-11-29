import Erdos64.ShortTheta

namespace Erdos64
open SimpleGraph HighEvenGirth
variable {V : Type*} {G : SimpleGraph V}

/-- The two arcs of a simple cycle have no common edges or common interior vertex. -/
private theorem cycle_separation {a b : V} {p : G.Walk a b} {q : G.Walk b a}
    (hc : (p.append q).IsCycle) :
    p.edges.Disjoint q.edges ∧ ∀ v ∈ p.support, v ∈ q.support → v = a ∨ v = b := by
  have ed := hc.isTrail.edges_nodup
  rw [Walk.edges_append] at ed
  have tails := hc.support_nodup
  rw [Walk.tail_support_append] at tails
  refine ⟨List.disjoint_of_nodup_append ed, ?_⟩
  intro v hp hq
  rw [p.mem_support_iff] at hp
  rw [q.mem_support_iff] at hq
  exact hp.elim Or.inl fun h₁ => hq.elim Or.inr fun h₂ =>
    False.elim (List.disjoint_left.mp (List.disjoint_of_nodup_append tails) h₁ h₂)

private theorem theta_of_exit {u a b : V} (C : G.Walk u u) (hc : C.IsCycle)
    (p : G.Walk a b) (hp : p.IsPath) (ha : a ∈ C.support) (hb : b ∈ C.support)
    (out : ¬ p.edges ⊆ C.edges) : ∃ T : Theta G, T.size ≤ C.length + p.length := by
  classical
  obtain ⟨x,v,y,e,q,hx,hy,ne,he,simple,off,meet,len⟩ := path_exiting_cycle C p hp ha hb out
  let K := C.rotate hx
  have same (z : V) : z ∈ K.support ↔ z ∈ C.support := by
    rw [← Walk.mem_verts_toSubgraph, Walk.toSubgraph_rotate, Walk.mem_verts_toSubgraph]
  have hK : K.IsCycle := hc.rotate hx
  have memY := (same y).mpr hy
  let A := K.takeUntil y memY
  let B := K.dropUntil y memY
  let E := Walk.cons e q
  have split : A.append B = K := K.take_spec memY
  have ab : (A.append B).IsCycle := split ▸ hK
  have ap : A.IsPath := hK.isPath_takeUntil memY
  have bp : B.IsPath := ab.isPath_of_append_right (Walk.not_nil_of_ne ne)
  have ep : E.IsPath := (Walk.cons_isPath_iff ..).mpr ⟨simple,off⟩
  have route (r : G.Walk y x) (hr : r.IsPath) (hs : r.support ⊆ C.support)
      (hes : r.edges ⊆ C.edges) : (E.append r).IsCycle := by
    change (Walk.cons e (q.append r)).IsCycle
    apply (Walk.cons_isCycle_iff ..).mpr
    refine ⟨append_paths q r simple hr (fun z h h' => meet z h (hs h')), ?_⟩
    rw [Walk.edges_append,List.mem_append]
    exact fun h => h.elim (fun hq => off (q.fst_mem_support_of_mem_edges hq)) (fun h' => he (hes h'))
  have sk : K.support ⊆ C.support := fun z hz => (same z).mp hz
  have ek : K.edges ⊆ C.edges := fun _ hz => (C.rotate_edges hx).perm.mem_iff.mp hz
  have ea := cycle_separation (route A.reverse ap.reverse
    (by simpa [A,Walk.support_reverse] using (K.support_takeUntil_subset memY).trans sk)
    (by simpa [A,Walk.edges_reverse] using (K.edges_takeUntil_subset memY).trans ek))
  have eb := cycle_separation (route B bp ((K.support_dropUntil_subset memY).trans sk)
    ((K.edges_dropUntil_subset memY).trans ek))
  have pair := cycle_separation ab
  let paths : Fin 3 → G.Walk x y := ![E,A,B.reverse]
  have sep (i j : Fin 3) (lt : i < j) :
      (paths i).edges.Disjoint (paths j).edges ∧
      ∀ z ∈ (paths i).support, z ∈ (paths j).support → z = x ∨ z = y := by
    fin_cases i <;> fin_cases j <;> try (exfalso; exact (by decide : ¬ _) lt)
    · simpa [paths, Walk.support_reverse, Walk.edges_reverse] using ea
    · simpa [paths, Walk.support_reverse, Walk.edges_reverse] using eb
    · simpa [paths, Walk.support_reverse, Walk.edges_reverse] using pair
  let T : Theta G := {
    left := x, right := y, distinct := ne, route := paths
    simple := by intro i; fin_cases i <;> first | exact ep | exact ap | exact bp.reverse
    edges := fun i j h => (lt_or_gt_of_ne h).elim (fun l => (sep i j l).1) (fun l => (sep j i l).1.symm)
    meet := fun i j h z hi hj => (lt_or_gt_of_ne h).elim (fun l => (sep i j l).2 z hi hj)
      (fun l => (sep j i l).2 z hj hi) }
  have lK : K.length = C.length := by
    simpa only [Walk.length_edges] using (C.rotate_edges hx).perm.length_eq
  have lAB := congrArg Walk.length split
  rw [Walk.length_append,lK] at lAB
  refine ⟨T,?_⟩
  change (∑ i, (paths i).length) ≤ _
  simp [Fin.sum_univ_three,paths,E]
  omega

private theorem theta_of_shared_edge [DecidableEq V] {x y : V}
    (C : G.Walk x x) (D : G.Walk y y) (hc : C.IsCycle) (hd : D.IsCycle)
    (hne : C.edges.toFinset ≠ D.edges.toFinset) {e : Sym2 V}
    (heC : e ∈ C.edges) (heD : e ∈ D.edges) :
    ∃ T : Theta G, T.size < C.length + D.length := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    have directed {u v : V} (A : G.Walk u u) (B : G.Walk v v)
        (hA : A.IsCycle) (hB : B.IsCycle) (ha : s(a,b) ∈ A.edges)
        (hb : s(a,b) ∈ B.edges) (out : ¬ B.edges ⊆ A.edges) :
        ∃ T : Theta G, T.size < A.length + B.length := by
      obtain ⟨q,hq,len,cover⟩ := cut_edge_of_cycle B hB hb
      have miss : ¬ q.edges ⊆ A.edges := fun inc => out fun f hf =>
        (cover f hf).elim (fun eq => eq ▸ ha) (fun h => inc h)
      obtain ⟨T,small⟩ := theta_of_exit A hA q hq (A.snd_mem_support_of_mem_edges ha)
        (A.fst_mem_support_of_mem_edges ha) miss
      exact ⟨T,by omega⟩
    by_cases sub : D.edges ⊆ C.edges
    · have miss : ¬ C.edges ⊆ D.edges := by
        intro inc
        apply hne
        ext f
        simpa using Iff.intro (fun h => inc (a := f) h) (fun h => sub (a := f) h)
      simpa only [Nat.add_comm D.length C.length] using directed D C hd hc heD heC miss
    · exact directed C D hc hd heC heD sub

/-- Distinct cycles sharing an edge contain a theta on edges of their union.
The common edge is counted only once in the size bound. -/
theorem theta_in_cycle_union [DecidableEq V] {x y : V}
    (C : G.Walk x x) (D : G.Walk y y) (hc : C.IsCycle) (hd : D.IsCycle)
    (hne : C.edges.toFinset ≠ D.edges.toFinset) {e : Sym2 V}
    (heC : e ∈ C.edges) (heD : e ∈ D.edges) :
    ∃ T : Theta G, T.size < C.length + D.length ∧
      ∀ i f, f ∈ (T.route i).edges → f ∈ C.edges ∨ f ∈ D.edges := by
  let S : Set (Sym2 V) := {f | f ∈ C.edges ∨ f ∈ D.edges}
  let H : SimpleGraph V := fromEdgeSet S
  have sub : H ≤ G := by
    intro a b h
    obtain h | h := ((fromEdgeSet_adj S).mp h).1
    · exact C.edges_subset_edgeSet h
    · exact D.edges_subset_edgeSet h
  have lift {v : V} (p : G.Walk v v) (inside : ∀ f ∈ p.edges, f ∈ S) :
      ∀ f ∈ p.edges, f ∈ H.edgeSet := by
    intro f hf
    rw [show H.edgeSet = S \ {f | f.IsDiag} from edgeSet_fromEdgeSet S]
    exact ⟨inside f hf, not_isDiag_of_mem_edgeSet G (p.edges_subset_edgeSet hf)⟩
  let c := lift C (fun _ h => Or.inl h)
  let d := lift D (fun _ h => Or.inr h)
  obtain ⟨T,small⟩ := theta_of_shared_edge (C.transfer H c) (D.transfer H d) (hc.transfer c)
    (hd.transfer d) (by simpa using hne) (e := e) (by simpa using heC) (by simpa using heD)
  let j := Hom.ofLE sub
  refine ⟨T.map j (fun _ _ h => h),by simpa [j] using small,?_⟩
  intro i f hf
  have mem : f ∈ (T.route i).edges := by simpa [Theta.map,j,Walk.edges_map] using hf
  have h := (T.route i).edges_subset_edgeSet mem
  change f ∈ (fromEdgeSet S).edgeSet at h
  rw [edgeSet_fromEdgeSet] at h
  exact h.1

/-- When short thetas are excluded, distinct cycles of length at most L have
disjoint edge sets. -/
theorem disjoint_short_cycles_of_no_small_theta [DecidableEq V] {L : ℕ}
    (free : ∀ T : Theta G, 2*L-1 < T.size) {a b : V} (C : G.Walk a a) (D : G.Walk b b)
    (hc : C.IsCycle) (hd : D.IsCycle) (cs : C.length ≤ L) (ds : D.length ≤ L)
    (different : C.edges.toFinset ≠ D.edges.toFinset) : C.edges.Disjoint D.edges := by
  rw [List.disjoint_left]
  intro e h e'
  obtain ⟨T,small,_⟩ := theta_in_cycle_union C D hc hd different h e'
  have := free T
  omega

/-- At a vertex shared by two distinct short cycles the two pairs of incident
neighbors are disjoint. This is the local constraint used when splitting vertices. -/
theorem short_cycle_port_pairs [DecidableEq V] {L : ℕ}
    (free : ∀ T : Theta G, 2*L-1 < T.size) {a b v : V} (C : G.Walk a a) (D : G.Walk b b)
    (hc : C.IsCycle) (hd : D.IsCycle) (cs : C.length ≤ L) (ds : D.length ≤ L)
    (different : C.edges.toFinset ≠ D.edges.toFinset) (cv : v ∈ C.support) (dv : v ∈ D.support) :
    (C.toSubgraph.neighborSet v).ncard = 2 ∧ (D.toSubgraph.neighborSet v).ncard = 2 ∧
      Disjoint (C.toSubgraph.neighborSet v) (D.toSubgraph.neighborSet v) := by
  refine ⟨hc.ncard_neighborSet_toSubgraph_eq_two cv, hd.ncard_neighborSet_toSubgraph_eq_two dv, ?_⟩
  apply Set.disjoint_left.mpr
  intro w hwC hwD
  have edge {u : V} (p : G.Walk u u) (hw : w ∈ p.toSubgraph.neighborSet v) :
      s(v,w) ∈ p.edges := by
    have h : s(v,w) ∈ p.toSubgraph.edgeSet := hw
    rwa [p.edgeSet_toSubgraph] at h
  exact List.disjoint_left.mp (disjoint_short_cycles_of_no_small_theta free C D hc hd cs ds different)
    (edge C hwC) (edge D hwD)

end Erdos64
