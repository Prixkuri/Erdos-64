import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Data.Set.Card
import Mathlib.Data.Fin.Embedding
import Erdos64.MatchingAugmentation

namespace Erdos64.ShortCycleReductions
open SimpleGraph
open scoped Classical

variable {V : Type*}

/-- A port consists of a vertex and one of its neighbors. -/
abbrev FactorPort (G : SimpleGraph V) := Σ v, G.neighborSet v

/-- The ports are supplemented by `d(v) - 2` vertices at each original vertex. -/
abbrev FactorMatchingVertex (G : SimpleGraph V) :=
  FactorPort G ⊕ (Σ v, Fin ((G.neighborSet v).ncard - 2))

private def reversePort {G : SimpleGraph V} (p : FactorPort G) : FactorPort G :=
  ⟨p.2.val,⟨p.1,p.2.property.symm⟩⟩

@[simp] private theorem reversePort_reversePort {G : SimpleGraph V} (p : FactorPort G) :
    reversePort (reversePort p) = p := by cases p; rfl

/-- Opposite ports of an original edge are adjacent. Each filler is
adjacent to every port at its own vertex. There are no other edges. -/
def factorMatchingGraph (G : SimpleGraph V) : SimpleGraph (FactorMatchingVertex G) where
  Adj
    | .inl p, .inl q => reversePort p = q
    | .inl p, .inr t | .inr t, .inl p => p.1 = t.1
    | .inr _, .inr _ => False
  symm := by
    rintro (p|t) (q|s) h
    · change reversePort p = q at h
      subst q
      exact reversePort_reversePort p
    · exact h
    · exact h
    · exact h
  loopless := by
    rintro (p|t) h
    · exact (show G.Adj p.1 p.2.val from p.2.property).ne (congrArg Sigma.fst h).symm
    · exact h

/-- The original vertices all have degree two in the chosen spanning subgraph. -/
def HasSpanningTwoFactor (G : SimpleGraph V) : Prop :=
  ∃ J : SimpleGraph V, J ≤ G ∧ ∀ v, (J.neighborSet v).ncard = 2

/-- A matching projects to the original edges whose opposite ports it pairs. -/
def factorMatchingProjection {G : SimpleGraph V} (M : (factorMatchingGraph G).Subgraph) :
    SimpleGraph V where
  Adj u v := ∃ h : G.Adj u v, M.Adj (.inl ⟨u,⟨v,h⟩⟩) (.inl ⟨v,⟨u,h.symm⟩⟩)
  symm := by
    rintro u v ⟨h,e⟩
    exact ⟨h.symm, M.symm e⟩
  loopless := fun _ ⟨h,_⟩ => G.loopless _ h

theorem factorMatchingProjection_le {G : SimpleGraph V} (M : (factorMatchingGraph G).Subgraph) :
    factorMatchingProjection M ≤ G := fun _ _ ⟨h,_⟩ => h

/-- The ports at an original vertex that do not belong to the matching. -/
abbrev FactorUnmatchedPort {G : SimpleGraph V} (M : (factorMatchingGraph G).Subgraph) (v : V) :=
  {p : G.neighborSet v // Sum.inl (⟨v,p⟩ : FactorPort G) ∉ M.verts}

private abbrev unused {G J : SimpleGraph V} (v : V) :=
  {p : G.neighborSet v // ¬ J.Adj v p.val}

private theorem unused_card {G J : SimpleGraph V} [Fintype V] (le : J ≤ G) (v : V) :
    Nat.card (unused (G := G) (J := J) v) =
      (G.neighborSet v).ncard - (J.neighborSet v).ncard := by
  classical
  let e : {p : G.neighborSet v // J.Adj v p.val} ≃ J.neighborSet v :=
    { toFun := fun p => ⟨p.val.val,p.property⟩
      invFun := fun p => ⟨⟨p.val,le p.property⟩,p.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have split := Fintype.card_subtype_compl (fun p : G.neighborSet v => J.Adj v p.val)
  have same := Fintype.card_congr e
  simp only [← Nat.card_eq_fintype_card] at split same
  change Nat.card {p : G.neighborSet v // ¬ J.Adj v p.val} =
    Nat.card (G.neighborSet v) - Nat.card (J.neighborSet v)
  rw [split,same]

theorem factorMatchingProjection_degree_deficit {G : SimpleGraph V} [Fintype V]
    (min : ∀ v, 2 ≤ (G.neighborSet v).ncard)
    (M : (factorMatchingGraph G).Subgraph) (matching : M.IsMatching)
    (filled : ∀ v (i : Fin ((G.neighborSet v).ncard - 2)), Sum.inr ⟨v,i⟩ ∈ M.verts) (v : V) :
    ((factorMatchingProjection M).neighborSet v).ncard + Nat.card (FactorUnmatchedPort M v) = 2 := by
  classical
  let J := factorMatchingProjection M
  have le : J ≤ G := factorMatchingProjection_le M
  let d := (G.neighborSet v).ncard - 2
  have fill (i : Fin d) : ∃ p : G.neighborSet v, M.Adj (.inr ⟨v,i⟩) (.inl ⟨v,p⟩) := by
    obtain ⟨z,h,_⟩ := matching (filled v i)
    cases z with
    | inr t => exact (M.adj_sub h : False).elim
    | inl p =>
      obtain ⟨u,p⟩ := p
      have eq : u = v := M.adj_sub h
      subst u
      exact ⟨p,h⟩
  choose port mate using fill
  let U := unused (G := G) (J := J) v
  let hit (p : U) : Prop := Sum.inl (⟨v,p.val⟩ : FactorPort G) ∈ M.verts
  let φ (i : Fin d) : {p : U // hit p} :=
    ⟨⟨port i, fun ⟨_,h⟩ => Sum.noConfusion (matching.eq_of_adj_left (M.symm (mate i)) h)⟩,
      M.edge_vert (M.symm (mate i))⟩
  have bij : Function.Bijective φ := by
    constructor
    · intro i j eq
      have pp : port i = port j := congrArg (fun p : {p : U // hit p} => p.val.val) eq
      have hj : M.Adj (.inl ⟨v,port i⟩) (.inr ⟨v,j⟩) := by rw [pp]; exact M.symm (mate j)
      have h := matching.eq_of_adj_left (M.symm (mate i)) hj
      exact eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2
    · rintro ⟨⟨p,notUsed⟩,mem⟩
      obtain ⟨z,h,_⟩ := matching (show Sum.inl (⟨v,p⟩ : FactorPort G) ∈ M.verts from mem)
      cases z with
      | inl q =>
        have eq : reversePort ⟨v,p⟩ = q := M.adj_sub h
        subst q
        exact (notUsed ⟨p.property,h⟩).elim
      | inr t =>
        obtain ⟨u,i⟩ := t
        have eq : v = u := M.adj_sub h
        subst u
        refine ⟨i,Subtype.ext (Subtype.ext ?_)⟩
        have pp := matching.eq_of_adj_left (mate i) (M.symm h)
        exact eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inl.inj pp)).2
  let e : {p : U // ¬ hit p} ≃ FactorUnmatchedPort M v :=
    { toFun := fun p => ⟨p.val.val,p.property⟩
      invFun := fun p => ⟨⟨p.val,fun ⟨_,h⟩ => p.property (M.edge_vert h)⟩,p.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have count : Nat.card {p : U // hit p} = d := by
    rw [← Nat.card_congr (Equiv.ofBijective φ bij), Nat.card_fin]
  have split := Nat.card_congr (Equiv.sumCompl hit)
  rw [Nat.card_sum,count,Nat.card_congr e] at split
  change d + Nat.card (FactorUnmatchedPort M v) =
    Nat.card (unused (G := G) (J := J) v) at split
  rw [unused_card le] at split
  have cap : (J.neighborSet v).ncard ≤ (G.neighborSet v).ncard :=
    Set.ncard_le_ncard fun _ h => le h
  have low := min v
  change (J.neighborSet v).ncard + Nat.card (FactorUnmatchedPort M v) = 2
  dsimp [d] at split
  omega

theorem exists_factorMatching_of_spanning_degree_le_two {G J : SimpleGraph V} [Fintype V]
    (le : J ≤ G) (two : ∀ v, (J.neighborSet v).ncard ≤ 2) :
    ∃ M : (factorMatchingGraph G).Subgraph, M.IsMatching ∧
      (∀ v (i : Fin ((G.neighborSet v).ncard - 2)), Sum.inr ⟨v,i⟩ ∈ M.verts) ∧
      factorMatchingProjection M = J := by
  classical
  have enough (v : V) : (G.neighborSet v).ncard - 2 ≤
      Fintype.card (unused (G := G) (J := J) v) := by
    rw [← Nat.card_eq_fintype_card,unused_card le]
    exact Nat.sub_le_sub_left (two v) _
  let E (v : V) : Fin ((G.neighborSet v).ncard - 2) ↪ unused (G := G) (J := J) v :=
    (Fin.castLEEmb (enough v)).trans (Fintype.equivFin _).symm.toEmbedding
  let port (t : Σ v, Fin ((G.neighborSet v).ncard - 2)) : FactorPort G :=
    ⟨t.1,(E t.1 t.2).val⟩
  have portInj : Function.Injective port := by
    rintro ⟨v,i⟩ ⟨u,j⟩ eq
    have same : v = u := congrArg Sigma.fst eq
    subst u
    have s : (E v i).val = (E v j).val :=
      eq_of_heq (Sigma.mk.inj_iff.mp eq).2
    exact congrArg (Sigma.mk v) ((E v).injective (Subtype.ext s))
  have off (t) : ¬ J.Adj (port t).1 (port t).2.val := (E t.1 t.2).property
  let R : FactorMatchingVertex G → FactorMatchingVertex G → Prop
    | .inl p, .inl q => reversePort p = q ∧ J.Adj p.1 p.2.val
    | .inl p, .inr t | .inr t, .inl p => p = port t
    | .inr _, .inr _ => False
  have symm : Symmetric R := by
    rintro (p|t) (q|s) h
    · change reversePort p = q ∧ J.Adj p.1 p.2.val at h
      obtain ⟨rfl,h⟩ := h
      exact ⟨reversePort_reversePort p,h.symm⟩
    · exact h
    · exact h
    · exact h
  have sub : ∀ ⦃z w⦄, R z w → (factorMatchingGraph G).Adj z w := by
    rintro (p|t) (q|s) h
    · exact h.1
    · exact congrArg Sigma.fst h
    · exact congrArg Sigma.fst h
    · exact h
  let M : (factorMatchingGraph G).Subgraph :=
    { verts := {z | ∃ w, R z w}
      Adj := R
      adj_sub := fun h => sub h
      edge_vert := fun h => ⟨_,h⟩
      symm := fun _ _ h => symm h }
  have unique : ∀ ⦃z x y⦄, R z x → R z y → x = y := by
    rintro (p|t) (x|s) (y|u) hx hy
    · exact congrArg Sum.inl (hx.1.symm.trans hy.1)
    · change p = port u at hy
      exact (off u (hy ▸ hx.2)).elim
    · change p = port s at hx
      exact (off s (hx ▸ hy.2)).elim
    · exact congrArg Sum.inr (portInj (hx.symm.trans hy))
    · exact congrArg Sum.inl (hx.trans hy.symm)
    · exact hy.elim
    · exact hx.elim
    · exact hx.elim
  refine ⟨M,?_,?_,?_⟩
  · intro z hz
    obtain ⟨w,hw⟩ := hz
    exact ⟨w,hw,fun _ h => unique h hw⟩
  · intro v i
    exact ⟨Sum.inl (port ⟨v,i⟩),rfl⟩
  · ext u v
    constructor
    · rintro ⟨e,h⟩
      exact h.2
    · intro h
      exact ⟨le h,rfl,h⟩

/-- The number of unmatched ports is the total degree deficit relative to two. -/
theorem factorMatchingProjection_total_deficit {G : SimpleGraph V} [Fintype V]
    (min : ∀ v, 2 ≤ (G.neighborSet v).ncard)
    (M : (factorMatchingGraph G).Subgraph) (matching : M.IsMatching)
    (filled : ∀ v (i : Fin ((G.neighborSet v).ncard - 2)), Sum.inr ⟨v,i⟩ ∈ M.verts) :
    Nat.card {p : FactorPort G // Sum.inl p ∉ M.verts} =
      ∑ v, (2 - ((factorMatchingProjection M).neighborSet v).ncard) := by
  classical
  let e : {p : FactorPort G // Sum.inl p ∉ M.verts} ≃ (Σ v, FactorUnmatchedPort M v) :=
    { toFun := fun p => ⟨p.val.1,⟨p.val.2,p.property⟩⟩
      invFun := fun p => ⟨⟨p.1,p.2.val⟩,p.2.property⟩
      left_inv := fun ⟨⟨_,_⟩,_⟩ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e,Nat.card_sigma]
  exact Finset.sum_congr rfl fun v _ => by
    have h := factorMatchingProjection_degree_deficit min M matching filled v
    omega

/-- With all fillers covered, the unmatched vertices of the auxiliary graph
are precisely the unmatched ports counted by the original degree deficits. -/
theorem factorMatching_unmatched_vertices_eq_total_deficit {G : SimpleGraph V} [Fintype V]
    (min : ∀ v, 2 ≤ (G.neighborSet v).ncard)
    (M : (factorMatchingGraph G).Subgraph) (matching : M.IsMatching)
    (filled : ∀ v (i : Fin ((G.neighborSet v).ncard - 2)), Sum.inr ⟨v,i⟩ ∈ M.verts) :
    Nat.card {z : FactorMatchingVertex G // z ∉ M.verts} =
      ∑ v, (2 - ((factorMatchingProjection M).neighborSet v).ncard) := by
  let e : {z : FactorMatchingVertex G // z ∉ M.verts} ≃
      {p : FactorPort G // Sum.inl p ∉ M.verts} :=
    { toFun := fun ⟨z,h⟩ =>
        match z with
        | .inl p => ⟨p,h⟩
        | .inr ⟨v,i⟩ => (h (filled v i)).elim
      invFun := fun p => ⟨.inl p.val,p.property⟩
      left_inv := by
        rintro ⟨p | ⟨v,i⟩, h⟩
        · rfl
        · exact (h (filled v i)).elim
      right_inv := fun _ => rfl }
  exact (Nat.card_congr e).trans (factorMatchingProjection_total_deficit min M matching filled)

/-- Starting with any spanning subgraph of degree at most two, a maximum matching
can be chosen whose projection has at least the starting degree at every vertex.
Its unmatched vertex count is the least total degree deficit. -/
theorem exists_maximum_factorMatching_minimizing_total_deficit
    {G J : SimpleGraph V} [Fintype V]
    (min : ∀ v, 2 ≤ (G.neighborSet v).ncard) (le : J ≤ G)
    (two : ∀ v, (J.neighborSet v).ncard ≤ 2) :
    ∃ P : (factorMatchingGraph G).Subgraph, P.IsMatching ∧
      (∀ v (i : Fin ((G.neighborSet v).ncard - 2)), Sum.inr ⟨v,i⟩ ∈ P.verts) ∧
      (∀ v, (J.neighborSet v).ncard ≤ ((factorMatchingProjection P).neighborSet v).ncard) ∧
      (∀ N : (factorMatchingGraph G).Subgraph, N.IsMatching →
        Nat.card N.coe.edgeSet ≤ Nat.card P.coe.edgeSet) ∧
      IsLeast {d : ℕ | ∃ H : SimpleGraph V, H ≤ G ∧
        (∀ v, (H.neighborSet v).ncard ≤ 2) ∧ d = ∑ v, (2 - (H.neighborSet v).ncard)}
        (Nat.card {z : FactorMatchingVertex G // z ∉ P.verts}) := by
  obtain ⟨M, hm, filledM, projM⟩ := exists_factorMatching_of_spanning_degree_le_two le two
  letI : Fintype (FactorMatchingVertex G) := Fintype.ofFinite _
  obtain ⟨P, hp, covers, maximum⟩ := exists_maximum_matching_cover M hm
  have filledP v i := covers (filledM v i)
  have degree_mono (v : V) :
      (J.neighborSet v).ncard ≤ ((factorMatchingProjection P).neighborSet v).ncard := by
    let e : FactorUnmatchedPort P v ↪ FactorUnmatchedPort M v :=
      ⟨fun p ↦ ⟨p.val, fun h ↦ p.property (covers h)⟩, fun _ _ h ↦
        Subtype.ext (congrArg (fun q : FactorUnmatchedPort M v ↦ q.val) h)⟩
    have fewer := Nat.card_le_card_of_injective e e.injective
    have old := factorMatchingProjection_degree_deficit min M hm filledM v
    have new := factorMatchingProjection_degree_deficit min P hp filledP v
    rw [projM] at old
    omega
  refine ⟨P, hp, filledP, degree_mono, ?_, ?_, ?_⟩
  · intro N hn
    have bound := maximum N hn
    rw [matching_ncard_verts_eq_twice_card_edges N hn,
      matching_ncard_verts_eq_twice_card_edges P hp] at bound
    omega
  · exact ⟨factorMatchingProjection P, factorMatchingProjection_le P,
      fun v ↦ by have h := factorMatchingProjection_degree_deficit min P hp filledP v; omega,
      factorMatching_unmatched_vertices_eq_total_deficit min P hp filledP⟩
  · rintro d ⟨H, leH, twoH, rfl⟩
    obtain ⟨N, hn, filledN, projN⟩ := exists_factorMatching_of_spanning_degree_le_two leH twoH
    have deficitN := factorMatching_unmatched_vertices_eq_total_deficit min N hn filledN
    rw [projN] at deficitN
    rw [← deficitN]
    have cardP := Set.ncard_add_ncard_compl P.verts
    have cardN := Set.ncard_add_ncard_compl N.verts
    change P.verts.ncard + Nat.card {z : FactorMatchingVertex G // z ∉ P.verts} =
      Nat.card (FactorMatchingVertex G) at cardP
    change N.verts.ncard + Nat.card {z : FactorMatchingVertex G // z ∉ N.verts} =
      Nat.card (FactorMatchingVertex G) at cardN
    have bound := maximum N hn
    change Nat.card {z : FactorMatchingVertex G // z ∉ P.verts} ≤
      Nat.card {z : FactorMatchingVertex G // z ∉ N.verts}
    omega

/-- The deficit of any maximum matching equals the minimum total degree deficit
over the spanning subgraphs of degree at most two. -/
theorem factorMatching_maximum_unmatched_eq_min_total_deficit {G : SimpleGraph V} [Fintype V]
    (min : ∀ v, 2 ≤ (G.neighborSet v).ncard)
    (M : (factorMatchingGraph G).Subgraph) (hm : M.IsMatching)
    (maximum : ∀ N : (factorMatchingGraph G).Subgraph, N.IsMatching →
      Nat.card N.coe.edgeSet ≤ Nat.card M.coe.edgeSet) :
    IsLeast {d : ℕ | ∃ H : SimpleGraph V, H ≤ G ∧
      (∀ v, (H.neighborSet v).ncard ≤ 2) ∧ d = ∑ v, (2 - (H.neighborSet v).ncard)}
      (Nat.card {z : FactorMatchingVertex G // z ∉ M.verts}) := by
  have bot_degree (v : V) : ((⊥ : SimpleGraph V).neighborSet v).ncard ≤ 2 := by
    change (∅ : Set V).ncard ≤ 2
    simp
  obtain ⟨P, hp, _, _, maxP, least⟩ :=
    exists_maximum_factorMatching_minimizing_total_deficit min bot_le bot_degree
  letI : Fintype (FactorMatchingVertex G) := Fintype.ofFinite _
  have edges := (maximum P hp).antisymm (maxP M hm)
  have verts : P.verts.ncard = M.verts.ncard := by
    rw [matching_ncard_verts_eq_twice_card_edges P hp,
      matching_ncard_verts_eq_twice_card_edges M hm, edges]
  have countP := Set.ncard_add_ncard_compl P.verts
  have countM := Set.ncard_add_ncard_compl M.verts
  rw [verts] at countP
  have same : P.vertsᶜ.ncard = M.vertsᶜ.ncard :=
    Nat.add_left_cancel (countP.trans countM.symm)
  change Nat.card {z : FactorMatchingVertex G // z ∉ P.verts} =
    Nat.card {z : FactorMatchingVertex G // z ∉ M.verts} at same
  rwa [← same]

/-- The port–filler graph has a perfect matching exactly when the original
graph has a spanning two-factor. -/
theorem factorMatchingGraph_perfectMatching_iff [Fintype V] (G : SimpleGraph V)
    (min : ∀ v, 2 ≤ (G.neighborSet v).ncard) :
    (∃ M : (factorMatchingGraph G).Subgraph, M.IsPerfectMatching) ↔ HasSpanningTwoFactor G := by
  constructor
  · rintro ⟨M,h⟩
    refine ⟨factorMatchingProjection M,factorMatchingProjection_le M,fun v => ?_⟩
    have count := factorMatchingProjection_degree_deficit min M h.1 (fun _ _ => h.2 _) v
    haveI : IsEmpty (FactorUnmatchedPort M v) := ⟨fun p => p.property (h.2 _)⟩
    simpa using count
  · rintro ⟨J,le,two⟩
    obtain ⟨M,matching,filled,projection⟩ := exists_factorMatching_of_spanning_degree_le_two
      le (fun v => (two v).le)
    refine ⟨M,matching,?_⟩
    rintro (⟨v,p⟩|⟨v,i⟩)
    · by_contra missing
      have count := factorMatchingProjection_degree_deficit min M matching filled v
      rw [projection,two] at count
      haveI : Nonempty (FactorUnmatchedPort M v) := ⟨⟨p,missing⟩⟩
      have pos : 0 < Nat.card (FactorUnmatchedPort M v) := Nat.card_pos
      omega
    · exact filled v i

end Erdos64.ShortCycleReductions
