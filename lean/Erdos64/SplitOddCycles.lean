import Erdos64.BipartiteProjection
import Erdos64.EdgeCutParity
import Erdos64.VertexDeletion

namespace Erdos64.ShortCycleReductions

open SimpleGraph

variable {U V : Type*} {J : SimpleGraph U} {G : SimpleGraph V}

private theorem walk_odd_of_opposite_colors (color : U → Bool)
    (hcolor : ∀ ⦃v w⦄, J.Adj v w → color v ≠ color w)
    {u v : U} (p : J.Walk u v) (h : color u ≠ color v) : Odd p.length := by
  have allEdges {s t : U} (q : J.Walk s t) :
      ∀ d ∈ q.edges, Erdos64.crossesCut color d = true := by
    induction q with
    | nil => simp
    | @cons u w v e p ih =>
      simp only [Walk.edges_cons, List.mem_cons]
      rintro d (rfl | hd)
      · simpa using hcolor e
      · exact ih d hd
  have hfilter : p.edges.filter (Erdos64.crossesCut color) = p.edges :=
    List.filter_eq_self.mpr (allEdges p)
  have hp := Erdos64.walk_cut_parity color p
  rw [hfilter, Walk.length_edges, if_neg h] at hp
  exact Nat.odd_iff.mpr hp

/-- Identifying exactly two opposite-color vertices sends every simple
dyadic cycle either to a dyadic cycle or to a pair of odd cycle lengths
with the same total. This is the lifting step of §6.9. -/
theorem odd_cycle_lengths_of_split_power_cycle
    (f : J →g G) {a b : U} (hab : a ≠ b) (hf : f a = f b)
    (hfib : ∀ ⦃u v⦄, f u = f v → u = v ∨ (u = a ∧ v = b) ∨ (u = b ∧ v = a))
    (color : U → Bool) (hcolor : ∀ ⦃u v⦄, J.Adj u v → color u ≠ color v)
    (hopp : color a ≠ color b) (hG : ¬ HasPowerCycle G) (hJ : HasPowerCycle J) :
    ∃ (k : ℕ) (p q : G.Walk (f a) (f a)),
      2 ≤ k ∧ p.IsCycle ∧ q.IsCycle ∧ Odd p.length ∧ Odd q.length ∧
      p.length + q.length = 2 ^ k ∧
      ∀ z ∈ p.support, z ∈ q.support → z = f a := by
  classical
  obtain ⟨k, hk, v, c, hc, hl⟩ := hJ
  have hmap {xs : List U} (hn : xs.Nodup) (havoid : a ∉ xs ∨ b ∉ xs) :
      (xs.map f).Nodup := by
    refine hn.map_on ?_
    intro u hu w hw he
    rcases hfib he with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h
    · exact (havoid.elim (fun hn => hn hu) (fun hn => hn hw)).elim
    · exact (havoid.elim (fun hn => hn hw) (fun hn => hn hu)).elim
  have htail (xs : List U) : (xs.map f).tail = xs.tail.map f := by cases xs <;> rfl
  have hboth : a ∈ c.support ∧ b ∈ c.support := by
    by_contra hn
    have ha : a ∉ c.support.tail ∨ b ∉ c.support.tail := by
      by_contra! h
      exact hn ⟨List.mem_of_mem_tail h.1, List.mem_of_mem_tail h.2⟩
    have hlen : (c.map f).length = 2 ^ k := by simpa using hl
    have hn' : (c.map f).support.tail.Nodup := by
      simpa only [Walk.support_map, htail] using hmap hc.support_nodup ha
    have hlong : 3 ≤ (c.map f).length := by simpa using hc.three_le_length
    exact hG ⟨k, hk, hlen ▸ cycleLength_of_nodup_tail (c.map f) hn' hlong⟩
  let d := c.rotate hboth.1
  have hd : d.IsCycle := hc.rotate hboth.1
  have hdl : d.length = 2 ^ k := by
    change (c.rotate hboth.1).length = _
    rw [Walk.rotate, Walk.length_append, Nat.add_comm, ← Walk.length_append, Walk.take_spec, hl]
  have hb : b ∈ d.support := by
    have hbt : b ∈ c.support.tail := by
      rcases ((c.mem_support_iff).mp hboth.2) with h | h
      · cases h
        exact c.end_mem_tail_support hc.isCircuit.not_nil
      · exact h
    have hrot := (c.support_rotate hboth.1).perm
    exact List.mem_of_mem_tail (hrot.mem_iff.mpr hbt)
  let p := d.takeUntil b hb
  let q := d.dropUntil b hb
  have hpq : p.append q = d := d.take_spec hb
  have hp : p.IsPath := hd.isPath_takeUntil hb
  have hq : q.IsPath := (hpq.symm ▸ hd).isPath_of_append_right (Walk.not_nil_of_ne hab)
  have hpa : a ∉ p.support.tail := by
    have hn := hp.support_nodup
    rw [p.support_eq_cons, List.nodup_cons] at hn
    exact hn.1
  have hqb : b ∉ q.support.tail := by
    have hn := hq.support_nodup
    rw [q.support_eq_cons, List.nodup_cons] at hn
    exact hn.1
  have hpo := walk_odd_of_opposite_colors color hcolor p hopp
  have hqo := walk_odd_of_opposite_colors color hcolor q hopp.symm
  have hp3 : 3 ≤ p.length := by
    have hn : p.length ≠ 1 := fun he => (f.map_rel (Walk.adj_of_length_eq_one he)).ne hf
    obtain ⟨m, hm⟩ := hpo
    omega
  have hq3 : 3 ≤ q.length := by
    have hn : q.length ≠ 1 := fun he => (f.map_rel (Walk.adj_of_length_eq_one he)).ne hf.symm
    obtain ⟨m, hm⟩ := hqo
    omega
  let r : G.Walk (f a) (f a) := (p.map f).copy rfl hf.symm
  let s : G.Walk (f a) (f a) := (q.map f).copy hf.symm rfl
  have hr : r.IsCycle := isCycle_of_nodup_tail r
    (by simpa only [r, Walk.support_copy, Walk.support_map, htail] using
      hmap hp.support_nodup.tail (Or.inl hpa)) (by simpa [r] using hp3)
  have hs : s.IsCycle := isCycle_of_nodup_tail s
    (by simpa only [s, Walk.support_copy, Walk.support_map, htail] using
      hmap hq.support_nodup.tail (Or.inr hqb)) (by simpa [s] using hq3)
  have hdj : p.support.tail.Disjoint q.support.tail := by
    have hn := hd.support_nodup
    rw [← hpq, Walk.tail_support_append, List.nodup_append'] at hn
    exact hn.2.2
  refine ⟨k, r, s, hk, hr, hs, by simpa [r] using hpo, by simpa [s] using hqo, ?_, ?_⟩
  · simp only [r, s, Walk.length_copy, Walk.length_map]
    rw [← Walk.length_append, hpq, hdl]
  · intro z hz hz'
    by_contra hne
    have hz₁ := (r.mem_support_iff.mp hz).resolve_left hne
    have hz₂ := (s.mem_support_iff.mp hz').resolve_left hne
    simp only [r, Walk.support_copy, Walk.support_map, htail, List.mem_map] at hz₁
    simp only [s, Walk.support_copy, Walk.support_map, htail, List.mem_map] at hz₂
    obtain ⟨v, hv, rfl⟩ := hz₁
    obtain ⟨w, hw, he⟩ := hz₂
    rcases hfib he with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hdj hv (h ▸ hw)
    · exact hne hf.symm
    · exact hne rfl

universe u

private def splitValue {V : Type u} {S : Set V} (x : V) : Option S → V :=
  fun o => o.elim x Subtype.val

private theorem splitValue_injective {V : Type u} {S : Set V} {x : V} (hx : x ∉ S) :
    Function.Injective (splitValue (S := S) x) := by
  rintro (_ | v) (_ | w) h
  · rfl
  · exact (hx ((show x = w.val from h).symm ▸ w.property)).elim
  · exact (hx ((show v.val = x from h) ▸ v.property)).elim
  · exact congrArg some (Subtype.ext h)

private def splitGraph {V : Type u} (G : SimpleGraph V) (x : V) (S T : Set V) :
    SimpleGraph (Option S ⊕ Option T) where
  Adj a b :=
    match a, b with
    | .inl v, .inr w => G.Adj (splitValue x v) (splitValue x w)
    | .inr w, .inl v => G.Adj (splitValue x w) (splitValue x v)
    | _, _ => False
  symm := by rintro (a | b) (c | d) h <;> first | exact h | exact h.symm
  loopless := by rintro (a | b) h <;> exact h

/-- Splitting a vertex across the two color classes in §6.9 supplies two
odd cycle lengths in the original graph whose sum is a power of two. -/
theorem odd_cycle_lengths_of_bipartite_vertex_deletion {V : Type u} [Fintype V]
    {G : SimpleGraph V} (hG : IsOrderMinimalCounterexample G) (x : V)
    {S T : Set V} (hS : G.IsIndepSet S) (hT : G.IsIndepSet T)
    (hdisj : Disjoint S T) (hcover : S ∪ T = ({x} : Set V)ᶜ) :
    ∃ (k : ℕ) (p q : G.Walk x x),
      2 ≤ k ∧ p.IsCycle ∧ q.IsCycle ∧ Odd p.length ∧ Odd q.length ∧
      p.length + q.length = 2 ^ k ∧ ∀ z ∈ p.support, z ∈ q.support → z = x := by
  classical
  have hxS : x ∉ S := by
    intro hx
    have h : x ∈ S ∪ T := Or.inl hx
    simp [hcover] at h
  have hxT : x ∉ T := by
    intro hx
    have h : x ∈ S ∪ T := Or.inr hx
    simp [hcover] at h
  let A := Option S
  let B := Option T
  let J : SimpleGraph (A ⊕ B) := splitGraph G x S T
  letI : DecidableRel J.Adj := Classical.decRel _
  letI : Fintype S := Fintype.ofFinite _
  letI : Fintype T := Fintype.ofFinite _
  let f : J →g G :=
    { toFun := Sum.elim (splitValue x) (splitValue x)
      map_rel' := by rintro (a | b) (c | d) h <;> first | exact h | exact h.elim }
  have hcross (a : A) (b : B) (h : splitValue x a = splitValue x b) :
      a = none ∧ b = none := by
    rcases a with _ | a <;> rcases b with _ | b
    · exact ⟨rfl, rfl⟩
    · exact (hxT ((show x = b.val from h).symm ▸ b.property)).elim
    · exact (hxS ((show a.val = x from h) ▸ a.property)).elim
    · exact (Set.disjoint_left.mp hdisj a.property
        ((show a.val = b.val from h).symm ▸ b.property)).elim
  have hfib {a b : A ⊕ B} (h : f a = f b) :
      a = b ∨ (a = .inl none ∧ b = .inr none) ∨ (a = .inr none ∧ b = .inl none) := by
    rcases a with a | a <;> rcases b with b | b
    · exact Or.inl (congrArg Sum.inl (splitValue_injective hxS h))
    · obtain ⟨rfl, rfl⟩ := hcross a b h
      exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · obtain ⟨rfl, rfl⟩ := hcross b a h.symm
      exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inl (congrArg Sum.inr (splitValue_injective hxT h))
  obtain ⟨hN₁, hN₂⟩ := four_cubic_neighbors_of_vertex_deletion G hG x hS hT hdisj hcover
  have hS4 : 4 ≤ S.ncard := hN₁.trans (Set.ncard_le_ncard (fun _ h => h.1.2))
  have hT4 : 4 ≤ T.ncard := hN₂.trans (Set.ncard_le_ncard (fun _ h => h.1.2))
  have hnS := Set.nonempty_of_ncard_ne_zero (show S.ncard ≠ 0 by omega)
  have hnT := Set.nonempty_of_ncard_ne_zero (show T.ncard ≠ 0 by omega)
  have he := (equal_shores_of_vertex_deletion G hG hS hT hnS hnT hdisj hcover).1
  have hcard : Nat.card S + Nat.card T + 1 = Nat.card V := by
    have h := Nat.card_congr (Equiv.Set.sumCompl ({x} : Set V))
    rw [Nat.card_sum] at h
    have hs : Nat.card ({x} : Set V) = 1 := Set.ncard_singleton x
    rw [← hcover, Nat.card_congr (Equiv.Set.union hdisj), Nat.card_sum, hs] at h
    omega
  have hmin (b : B) : 3 ≤ J.degree (.inr b) := by
    rw [← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
    rcases b with _ | w
    · let D := {v ∈ G.neighborSet x ∩ S | Nat.card (G.neighborSet v) = 3}
      let g (v : D) : J.neighborSet (.inr none) :=
        ⟨.inl (some ⟨v.val, v.property.1.2⟩), v.property.1.1⟩
      have hg : Function.Injective g := by
        intro v w he
        have h := congrArg (fun p : J.neighborSet (.inr none) => f p.val) he
        exact Subtype.ext h
      exact (show 3 ≤ Nat.card D by exact (by decide : 3 ≤ 4).trans hN₁).trans
        (Nat.card_le_card_of_injective g hg)
    · have hin (v : G.neighborSet w.val) : v.val = x ∨ v.val ∈ S := by
        by_cases hv : v.val = x
        · exact Or.inl hv
        · have h : v.val ∈ S ∪ T := hcover.symm ▸ hv
          exact Or.inr (h.resolve_right (fun ht => hT w.property ht v.property.ne v.property))
      let g (v : G.neighborSet w.val) : J.neighborSet (.inr (some w)) :=
        if hv : v.val = x then ⟨.inl none, by
          change G.Adj w.val x
          exact hv ▸ v.property⟩
        else ⟨.inl (some ⟨v.val, (hin v).resolve_left hv⟩), v.property⟩
      have hgval (v : G.neighborSet w.val) : f (g v).val = v.val := by
        by_cases hv : v.val = x <;> simp [g, hv, f, splitValue]
      have hg : Function.Injective g := by
        intro v v' he
        exact Subtype.ext ((hgval v).symm.trans ((congrArg (fun p => f p.val) he).trans (hgval v')))
      exact (hG.2.2.1 w.val).trans (Nat.card_le_card_of_injective g hg)
  have hp : HasPowerCycle J := by
    by_contra hJ
    have hdef : (Finset.univ.filter (fun w : B => J.degree (.inr w) = 2)).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr (fun w _ hw => by have := hmin w; omega))
    have hcb : Nat.card B = Nat.card T + 1 := by simp [B, Nat.card_eq_fintype_card]
    have hca : Nat.card A = Nat.card S + 1 := by simp [A, Nat.card_eq_fintype_card]
    have hbal : Fintype.card A = Fintype.card B := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hca, hcb]
      exact congrArg (· + 1) he
    have hpos : 0 < Fintype.card A := Fintype.card_pos_iff.mpr ⟨none⟩
    obtain ⟨W, inst, K, hW, hK, hm, _, hbound⟩ :=
      bounded_graph_of_bipartite_min_degree_two J (none : A) (fun _ _ h => h)
        (fun w => (by decide : 2 ≤ 3).trans (hmin w))
        (by
          change 2 * (Fintype.card A - 1) +
            (Finset.univ.filter (fun w : B => J.degree (.inr w) = 2)).card < 2 * Fintype.card B
          rw [hdef, ← hbal]
          omega) hJ
    letI := inst
    change Nat.card S = Nat.card T at he
    change 4 ≤ Nat.card T at hT4
    change 3 * Nat.card W ≤ 4 * Nat.card B + 1 at hbound
    have hless : Nat.card W < Nat.card V := by omega
    exact hK (hG.2.2.2 W K hW hm hless)
  let color : A ⊕ B → Bool := Sum.elim (fun _ => false) (fun _ => true)
  exact odd_cycle_lengths_of_split_power_cycle f (a := .inl none) (b := .inr none)
    Sum.inl_ne_inr rfl (fun {_ _} h => hfib h) color
    (by rintro (a | b) (c | d) h <;> first | exact h.elim | simp [color])
    (by simp [color]) hG.2.1 hp

end Erdos64.ShortCycleReductions
