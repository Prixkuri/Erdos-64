import Erdos64.NearDyadicPaths

namespace Erdos64.ShortCycleReductions

open SimpleGraph

private theorem exists_walkOn {V : Type*} {G : SimpleGraph V} (S : Set V)
    {u v : V} (p : G.Walk u v) (h : ∀ w ∈ p.support, w ∈ S) :
    ∃ q : (G.induce S).Walk ⟨u, h u p.start_mem_support⟩ ⟨v, h v p.end_mem_support⟩,
      q.map (SimpleGraph.Embedding.induce S).toHom = p := by
  induction p with
  | nil => exact ⟨.nil, rfl⟩
  | cons e q ih =>
    obtain ⟨p, hp⟩ := ih (fun w hw => h w (by simp [hw]))
    exact ⟨.cons (by exact e) p, by rw [Walk.map_cons, hp]⟩

/-- Going around a simple cycle through a degree-two vertex leaves a path
between its two neighbors when the vertex and its two incident edges are removed. -/
theorem path_after_cutting_degree_two_vertex {V : Type*} {G : SimpleGraph V}
    {z a b x : V}
    (hn : ∀ w, G.Adj z w → w = a ∨ w = b)
    (c : G.Walk x x) (hc : c.IsCycle) (hz : z ∈ c.support) :
    ∃ p : G.Walk a b, p.IsPath ∧ z ∉ p.support ∧ p.length + 2 = c.length := by
  classical
  have hr := hc.rotate hz
  have hl : (c.rotate hz).length = c.length := by
    rw [Walk.rotate, Walk.length_append, Nat.add_comm, ← Walk.length_append, Walk.take_spec]
  generalize c.rotate hz = d at hr hl
  cases d with
  | nil => simp at hr
  | cons h tail =>
    induction tail using Walk.concatRec with
    | Hnil => exact (h.ne rfl).elim
    | @Hconcat u v _ p e _ =>
      have ht := (Walk.cons_isCycle_iff _ _).mp hr
      have hpath := (Walk.concat_isPath_iff e).mp ht.1
      have huv : u ≠ v := by
        intro h'
        subst v
        apply ht.2
        simp [Walk.edges_concat, Sym2.eq_swap]
      have hlen : p.length + 2 = c.length := by
        simpa [Walk.length_concat, Nat.add_assoc] using hl
      rcases hn _ h with rfl | rfl <;> rcases hn _ e.symm with rfl | rfl
      · exact (huv rfl).elim
      · exact ⟨p, hpath.1, hpath.2, hlen⟩
      · exact ⟨p.reverse, hpath.1.reverse, by simpa using hpath.2, by simpa using hlen⟩
      · exact (huv rfl).elim

universe u

variable {A B V : Type u}

def twoStep (H : SimpleGraph (A ⊕ B)) (a b : A) :
    SimpleGraph (A ⊕ Option B) where
  Adj x y :=
    match x, y with
    | .inr none, .inl v | .inl v, .inr none => v = a ∨ v = b
    | .inl x, .inl y => H.Adj (.inl x) (.inl y)
    | .inl x, .inr (some y) => H.Adj (.inl x) (.inr y)
    | .inr (some x), .inl y => H.Adj (.inr x) (.inl y)
    | .inr (some x), .inr (some y) => H.Adj (.inr x) (.inr y)
    | _, _ => False
  symm := by
    rintro (x | (_ | x)) (y | (_ | y)) h <;> first | exact h | exact h.symm
  loopless := by rintro (x | (_ | x)) h <;> first | exact h | exact h.ne rfl

private def oldPart (B : Type u) (A : Type u) : Set (A ⊕ Option B) :=
  {v | v ≠ Sum.inr none}

private def recover : oldPart B A ≃ A ⊕ B where
  toFun
    | ⟨.inl v, _⟩ => .inl v
    | ⟨.inr (some w), _⟩ => .inr w
    | ⟨.inr none, h⟩ => (h rfl).elim
  invFun
    | .inl v => ⟨.inl v, Sum.inl_ne_inr⟩
    | .inr w => ⟨.inr (some w), by intro he; cases he⟩
  left_inv := by rintro ⟨v | (_ | w), h⟩ <;> first | rfl | exact (h rfl).elim
  right_inv := by rintro (v | w) <;> rfl

private def recoverHom (H : SimpleGraph (A ⊕ B)) (a b : A) :
    (twoStep H a b).induce (oldPart B A) →g H where
  toFun := recover
  map_rel' := by
    rintro ⟨v | (_ | w), hv⟩ ⟨v' | (_ | w'), hv'⟩ h <;>
      first | exact (hv rfl).elim | exact (hv' rfl).elim | exact h

/-- A power cycle in the graph with the extra two-step connection gives the
near-dyadic path of §6.10 if the original graph has no power cycle. -/
theorem nearDyadic_path_of_twoStep_cycle (H : SimpleGraph (A ⊕ B)) (a b : A)
    (hH : ¬ HasPowerCycle H) (hJ : HasPowerCycle (twoStep H a b)) :
    ∃ (k : ℕ) (p : H.Walk (.inl a) (.inl b)), 2 ≤ k ∧ p.IsPath ∧
      p.length + 2 = 2 ^ k := by
  obtain ⟨k, hk, x, c, hc, hl⟩ := hJ
  let J := twoStep H a b
  let f := recoverHom H a b
  have hf : Function.Injective f := recover.injective
  have hz : Sum.inr none ∈ c.support := by
    by_contra ha
    have hinside : ∀ w ∈ c.support, w ∈ oldPart B A := by
      intro w hw e
      exact ha (e ▸ hw)
    obtain ⟨d, hd⟩ := exists_walkOn (oldPart B A) c hinside
    have hdc : d.IsCycle := (Walk.map_isCycle_iff_of_injective
      (SimpleGraph.Embedding.induce (G := J) (oldPart B A)).injective).mp (by rwa [hd])
    have hdl : d.length = 2 ^ k := by simpa using (congrArg Walk.length hd).trans hl
    exact hH ⟨k, hk, f _, d.map f, hdc.map hf, by simpa using hdl⟩
  have hn (w : A ⊕ Option B) (h : J.Adj (.inr none) w) :
      w = Sum.inl a ∨ w = Sum.inl b := by
    rcases w with v | (_ | v)
    · rcases h with h | h
      · exact Or.inl (congrArg Sum.inl h)
      · exact Or.inr (congrArg Sum.inl h)
    · exact h.elim
    · exact h.elim
  obtain ⟨p, hp, havoid, hlen⟩ := path_after_cutting_degree_two_vertex hn c hc hz
  have hinside : ∀ w ∈ p.support, w ∈ oldPart B A := by
    intro w hw e
    exact havoid (e ▸ hw)
  obtain ⟨q, hq⟩ := exists_walkOn (oldPart B A) p hinside
  have hqp : q.IsPath := Walk.IsPath.of_map (by rwa [hq])
  have hql : q.length + 2 = 2 ^ k := by
    have h := congrArg Walk.length hq
    rw [Walk.length_map] at h
    exact (congrArg (· + 2) h).trans (hlen.trans hl)
  exact ⟨k, q.map f, hk, Walk.map_isPath_of_injective hf hqp, by simpa using hql⟩

private theorem old_midpoint_degree [Fintype A] [Fintype B]
    (H : SimpleGraph (A ⊕ B)) (a b : A) (w : B) :
    letI : DecidableRel H.Adj := Classical.decRel _
    letI : DecidableRel (twoStep H a b).Adj := Classical.decRel _
    (twoStep H a b).degree (.inr (some w)) = H.degree (.inr w) := by
  classical
  let f : H.neighborSet (.inr w) ≃ (twoStep H a b).neighborSet (.inr (some w)) :=
    { toFun := fun ⟨v, h⟩ => ⟨recover.symm v, by rcases v with v | v <;> exact h⟩
      invFun := fun ⟨v, h⟩ => by
        rcases v with v | (_ | v)
        · exact ⟨.inl v, h⟩
        · exact h.elim
        · exact ⟨.inr v, h⟩
      left_inv := by rintro ⟨v | v, h⟩ <;> rfl
      right_inv := by rintro ⟨v | (_ | v), h⟩ <;> first | rfl | exact h.elim }
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  exact Fintype.card_congr f.symm

private theorem new_midpoint_degree [Fintype A] [Fintype B]
    (H : SimpleGraph (A ⊕ B)) {a b : A} (hab : a ≠ b) :
    letI : DecidableRel (twoStep H a b).Adj := Classical.decRel _
    (twoStep H a b).degree (.inr none) = 2 := by
  classical
  let N := (twoStep H a b).neighborSet (.inr none)
  let f : Bool → N := fun t => if t then
    ⟨.inl a, Or.inl rfl⟩ else ⟨.inl b, Or.inr rfl⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      cases x <;> cases y <;> simp_all [f, eq_comm]
    · rintro ⟨v | (_ | v), h⟩
      · rcases (show v = a ∨ v = b from h) with rfl | rfl
        · exact ⟨true, rfl⟩
        · exact ⟨false, rfl⟩
      · exact h.elim
      · exact h.elim
  rw [← card_neighborSet_eq_degree]
  simpa using (Fintype.card_congr (Equiv.ofBijective f hf)).symm

theorem nearDyadic_path_in_tight_bipartite_graph [Fintype A] [Fintype B]
    {G : SimpleGraph V} (hG : IsOrderMinimalCounterexample G)
    (H : SimpleGraph (A ⊕ B)) (a b : A) (hab : a ≠ b)
    (hH : ¬ HasPowerCycle H)
    (hright : ∀ w z : B, ¬ H.Adj (.inr w) (.inr z))
    (hdegree : ∀ w : B, 3 ≤ Nat.card (H.neighborSet (.inr w)))
    (hcard : Nat.card A = Nat.card B + 1)
    (hsmall : Nat.card A + Nat.card B ≤ Nat.card V) (hB : 2 ≤ Nat.card B) :
    ∃ (k : ℕ) (p : H.Walk (.inl a) (.inl b)), 2 ≤ k ∧ p.IsPath ∧
      p.length + 2 = 2 ^ k := by
  classical
  apply nearDyadic_path_of_twoStep_cycle H a b hH
  let J := twoStep H a b
  letI : DecidableRel J.Adj := Classical.decRel _
  by_contra hJ
  have hn : J.degree (.inr none) = 2 := new_midpoint_degree H hab
  have ho (w : B) : 3 ≤ J.degree (.inr (some w)) := by
    rw [old_midpoint_degree H a b]
    simpa only [Nat.card_eq_fintype_card, card_neighborSet_eq_degree] using hdegree w
  have hmin (w : Option B) : 2 ≤ J.degree (.inr w) := by cases w <;> first | omega | exact (ho _).trans' (by decide)
  have hdef : (Finset.univ.filter (fun w : Option B => J.degree (.inr w) = 2)).card = 1 := by
    have he : Finset.univ.filter (fun w : Option B => J.degree (.inr w) = 2) = {none} := by
      ext w
      cases w with
      | none => simp [hn]
      | some w => simpa using ne_of_gt (ho w)
    simp [he]
  have hcard' : Fintype.card A = Fintype.card (Option B) := by
    simpa [Nat.card_eq_fintype_card] using hcard
  have hpos : 0 < Fintype.card A := Fintype.card_pos_iff.mpr ⟨a⟩
  obtain ⟨W, inst, K, hW, hK, hm, _, hbound⟩ :=
    bounded_graph_of_bipartite_min_degree_two J a
      (by rintro (_ | w) (_ | z) h <;> first | exact h | exact hright w z h)
      hmin (by rw [hdef, ← hcard']; omega) hJ
  letI := inst
  have hcardOption : Nat.card (Option B) = Nat.card B + 1 := by simp [Nat.card_eq_fintype_card]
  have hbound' : 3 * Nat.card W ≤ 4 * (Nat.card B + 1) + 1 := by simpa only [hcardOption] using hbound
  have hless : Nat.card W < Nat.card V := by omega
  exact hK (hG.2.2.2 W K hW hm hless)

/-- An injective incidence graph embedding cannot have an external
vertex adjacent to two distinct vertices on the tight carrier side. -/
theorem no_external_common_neighbor_of_tight_bipartite_graph
    [Fintype A] [Fintype B] [Finite V] {G : SimpleGraph V} (hG : IsOrderMinimalCounterexample G)
    (H : SimpleGraph (A ⊕ B)) (f : H →g G) (hf : Function.Injective f)
    (a b : A) (hab : a ≠ b) (w : V) (hout : ∀ z, f z ≠ w)
    (ha : G.Adj w (f (.inl a))) (hb : G.Adj w (f (.inl b)))
    (hright : ∀ r s : B, ¬ H.Adj (.inr r) (.inr s))
    (hdegree : ∀ r : B, 3 ≤ Nat.card (H.neighborSet (.inr r)))
    (hcard : Nat.card A = Nat.card B + 1) (hB : 2 ≤ Nat.card B) :
    False := by
  have hH : ¬ HasPowerCycle H := by
    rintro ⟨k, hk, z, p, hp, hl⟩
    exact hG.2.1 ⟨k, hk, f z, p.map f, hp.map hf, by simpa using hl⟩
  have hsmall : Nat.card A + Nat.card B ≤ Nat.card V := by
    rw [← Nat.card_sum]
    exact Nat.card_le_card_of_injective f hf
  obtain ⟨k, p, hk, hp, hl⟩ :=
    nearDyadic_path_in_tight_bipartite_graph hG H a b hab hH hright hdegree hcard hsmall hB
  let q := p.map f
  have hq : q.IsPath := Walk.map_isPath_of_injective hf hp
  have hn : w ∉ q.support := by
    rw [Walk.support_map, List.mem_map]
    rintro ⟨z, _, hz⟩
    exact hout z hz
  have hc : (Walk.cons ha (q.concat hb.symm)).IsCycle := by
    apply (Walk.cons_isCycle_iff _ _).mpr
    refine ⟨hq.concat hn hb.symm, ?_⟩
    rw [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton]
    rintro (h | h)
    · exact hn (q.fst_mem_support_of_mem_edges h)
    · rw [Sym2.eq_iff] at h
      rcases h with ⟨hx, _⟩ | ⟨_, hx⟩
      · exact hout _ hx.symm
      · exact hab (Sum.inl.inj (hf hx))
  have hcl : (Walk.cons ha (q.concat hb.symm)).length = 2 ^ k := by
    simpa [q, Walk.length_concat, Nat.add_assoc] using hl
  exact hG.2.1 ⟨k, hk, w, _, hc, hcl⟩

def independentIncidence (G : SimpleGraph V) (I R : Set V) : SimpleGraph (R ⊕ I) where
  Adj x y :=
    match x, y with
    | .inl a, .inr b => G.Adj a.val b.val
    | .inr b, .inl a => G.Adj b.val a.val
    | _, _ => False
  symm := by rintro (a | b) (c | d) h <;> first | exact h | exact h.symm
  loopless := by rintro (a | b) h <;> exact h

/-- The incidence graph maps to the original graph by forgetting which side a vertex belongs to. -/
def independentIncidenceHom (G : SimpleGraph V) (I R : Set V) :
    independentIncidence G I R →g G where
  toFun := Sum.elim Subtype.val Subtype.val
  map_rel' := by rintro (r | i) (s | j) h <;> first | exact h | exact h.elim

theorem independentIncidenceHom_injective {G : SimpleGraph V} {I : Set V}
    (hI : G.IsIndepSet I) :
    Function.Injective (independentIncidenceHom G I (⋃ v ∈ I, G.neighborSet v)) := by
  let R : Set V := ⋃ v ∈ I, G.neighborSet v
  have hdisj (v : V) (hv : v ∈ R) : v ∉ I := by
    intro hi
    obtain ⟨w, hw, hadj⟩ : ∃ w ∈ I, G.Adj w v := by
      simpa only [R, Set.mem_iUnion, mem_neighborSet, exists_prop] using hv
    exact hI hw hi hadj.ne hadj
  rintro (r | i) (s | j) h
  · exact congrArg Sum.inl (Subtype.ext h)
  · change r.val = j.val at h
    exact (hdisj r.val r.property (h.symm ▸ j.property)).elim
  · change i.val = s.val at h
    exact (hdisj s.val s.property (h ▸ i.property)).elim
  · exact congrArg Sum.inr (Subtype.ext h)

/-- The candidate budget for disjoint carrier and midpoint sets in an
order-minimal counterexample. A midpoint contributes one unit at cross
degree two and two units at cross degree at least three. -/
theorem crossing_degree_budget [Fintype V] {G : SimpleGraph V}
    (m : IsOrderMinimalCounterexample G) (A B : Set V) (sep : Disjoint A B)
    (inh : A.Nonempty) (hmin : ∀ b : B, 2 ≤ (G.neighborSet b.val ∩ A).ncard) :
    2 * B.ncard ≤ 2 * (A.ncard - 1) +
      {b ∈ B | (G.neighborSet b ∩ A).ncard = 2}.ncard := by
  classical
  let H := independentIncidence G B A
  let f := independentIncidenceHom G B A
  have inj : Function.Injective f := Sum.elim_injective.mpr
    ⟨Subtype.val_injective,Subtype.val_injective,
      fun a b eq => Set.disjoint_left.mp sep a.property (eq ▸ b.property)⟩
  have no : ¬ HasPowerCycle H := by
    rintro ⟨k,hk,x,p,hp,len⟩
    exact m.2.1 ⟨k,hk,f x,p.map f,hp.map inj,by simpa using len⟩
  have right (b c : B) : ¬ H.Adj (.inr b) (.inr c) := id
  have deg (b : B) : H.degree (.inr b) = (G.neighborSet b.val ∩ A).ncard := by
    let e : (G.neighborSet b.val ∩ A : Set V) ≃ H.neighborSet (.inr b) :=
      { toFun := fun a => ⟨.inl ⟨a.val,a.property.2⟩,a.property.1⟩
        invFun := fun ⟨v,h⟩ =>
          match v with
          | .inl a => ⟨a.val,h,a.property⟩
          | .inr _ => h.elim
        left_inv := fun _ => rfl
        right_inv := by rintro ⟨(a|b),h⟩; exact rfl; exact h.elim }
    rw [← H.card_neighborSet_eq_degree, ← Fintype.card_congr e, ← Nat.card_eq_fintype_card]
    rfl
  have count :
      (Finset.univ.filter (fun b : B => H.degree (.inr b) = 2)).card =
        {b ∈ B | (G.neighborSet b ∩ A).ncard = 2}.ncard := by
    let e : {b : B // H.degree (.inr b) = 2} ≃
        {b : V // b ∈ B ∧ (G.neighborSet b ∩ A).ncard = 2} :=
      { toFun := fun b => ⟨b.val.val,b.val.property,(deg b.val).symm.trans b.property⟩
        invFun := fun b => ⟨⟨b.val,b.property.1⟩,(deg ⟨b.val,b.property.1⟩).trans b.property.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Fintype.card_subtype,← Nat.card_eq_fintype_card]
    exact Nat.card_congr e
  by_contra! violation
  have strict : 2 * (Fintype.card A - 1) +
      (Finset.univ.filter (fun b : B => H.degree (.inr b) = 2)).card < 2 * Fintype.card B := by
    rw [count,← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card]
    exact violation
  obtain ⟨a,ha⟩ := inh
  obtain ⟨X,inst,J,hX,noJ,minJ,small,_⟩ :=
    bounded_graph_of_bipartite_min_degree_two H ⟨a,ha⟩ right
      (fun b => (deg b).symm ▸ hmin b) strict no
  letI := inst
  have card := Nat.card_le_card_of_injective f inj
  rw [Nat.card_sum] at card
  change A.ncard + B.ncard ≤ Nat.card V at card
  change Nat.card X ≤ 2 * A.ncard - 1 at small
  have enough : A.ncard ≤ B.ncard := by
    have pos : 0 < A.ncard := (Set.ncard_pos (s := A)).mpr ⟨a,ha⟩
    omega
  exact noJ (m.2.2.2 X J hX minJ (by omega))

/-- The sum of the two neighbor-count indicators in §6.10, written as
the sum of their support sizes. -/
theorem crossing_neighbor_budget [Fintype V] {G : SimpleGraph V}
    (m : IsOrderMinimalCounterexample G) (A : Set V) (nonempty : A.Nonempty) :
    {w ∈ Aᶜ | 2 ≤ (G.neighborSet w ∩ A).ncard}.ncard +
      {w ∈ Aᶜ | 3 ≤ (G.neighborSet w ∩ A).ncard}.ncard ≤ 2 * A.ncard - 2 := by
  let B := {w ∈ Aᶜ | 2 ≤ (G.neighborSet w ∩ A).ncard}
  let C := {w ∈ Aᶜ | 3 ≤ (G.neighborSet w ∩ A).ncard}
  let D := {w ∈ B | (G.neighborSet w ∩ A).ncard = 2}
  have sep : Disjoint A B := Set.disjoint_left.mpr fun _ ha hb => hb.1 ha
  have bound := crossing_degree_budget m A B sep nonempty (fun b => b.property.2)
  change 2 * B.ncard ≤ 2 * (A.ncard - 1) + D.ncard at bound
  have parts : D ∪ C = B := by
    ext v
    constructor
    · rintro (h|h)
      · exact h.1
      · exact ⟨h.1, (by decide : 2 ≤ 3).trans h.2⟩
    · intro h
      by_cases eq : (G.neighborSet v ∩ A).ncard = 2
      · exact Or.inl ⟨h,eq⟩
      · have atLeast := h.2
        exact Or.inr ⟨h.1,by omega⟩
  have disjoint : Disjoint D C := Set.disjoint_left.mpr fun v hd hc => by
    have two := hd.2
    have three := hc.2
    omega
  have count := Set.ncard_union_eq disjoint
  rw [parts] at count
  change B.ncard + C.ncard ≤ 2 * A.ncard - 2
  omega

theorem tight_independent_incidence_data [Fintype V] {G : SimpleGraph V}
    (hG : IsOrderMinimalCounterexample G) {I : Set V} (hI : G.IsIndepSet I)
    (hcard : (⋃ v ∈ I, G.neighborSet v).ncard = I.ncard + 1)
    (a b : (⋃ v ∈ I, G.neighborSet v : Set V)) (hab : a ≠ b) :
    let R : Set V := ⋃ v ∈ I, G.neighborSet v
    let H := independentIncidence G I R
    ¬ HasPowerCycle H ∧ (∀ w : I, 3 ≤ Nat.card (H.neighborSet (.inr w))) ∧
      Nat.card R = Nat.card I + 1 ∧ 2 ≤ Nat.card I ∧
      Nat.card R + Nat.card I ≤ Nat.card V := by
  classical
  let R : Set V := ⋃ v ∈ I, G.neighborSet v
  let H := independentIncidence G I R
  letI : Fintype R := Fintype.ofFinite _
  letI : Fintype I := Fintype.ofFinite _
  let f : H →g G := independentIncidenceHom G I R
  have hf : Function.Injective f := independentIncidenceHom_injective hI
  have hH : ¬ HasPowerCycle H := by
    rintro ⟨k, hk, x, p, hp, hl⟩
    exact hG.2.1 ⟨k, hk, f x, p.map f, hp.map hf, by simpa using hl⟩
  have hdegree (w : I) : 3 ≤ Nat.card (H.neighborSet (.inr w)) := by
    let g (v : G.neighborSet w.val) : H.neighborSet (.inr w) :=
      ⟨.inl ⟨v.val, by
        simpa only [R, Set.mem_iUnion, mem_neighborSet, exists_prop] using
          (show ∃ x ∈ I, G.Adj x v.val from ⟨w.val, w.property, v.property⟩)⟩, v.property⟩
    have hg : Function.Injective g := by
      intro v v' he
      have he' := congrArg Subtype.val he
      change Sum.inl (⟨v.val, _⟩ : R) = Sum.inl (⟨v'.val, _⟩ : R) at he'
      have heR : (⟨v.val, _⟩ : R) = ⟨v'.val, _⟩ := Sum.inl.inj he'
      exact Subtype.ext (congrArg (fun r : R => r.val) heR)
    exact (hG.2.2.1 w.val).trans (Nat.card_le_card_of_injective g hg)
  have hc : Nat.card R = Nat.card I + 1 := hcard
  have hi : 2 ≤ Nat.card I := by
    have hR : 0 < Nat.card R := Nat.card_pos_iff.mpr ⟨⟨a⟩, inferInstance⟩
    have hab' : 2 ≤ Nat.card R := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.one_lt_card_iff.mpr ⟨a, b, hab⟩
    have hi : 0 < Nat.card I := by omega
    letI : Nonempty I := (Nat.card_pos_iff.mp hi).1
    let w : I := Classical.choice inferInstance
    have hle : Nat.card (H.neighborSet (.inr w)) ≤ Nat.card R := by
      let e : H.neighborSet (.inr w) → R := fun ⟨v, hv⟩ =>
        match v with
        | .inl r => r
        | .inr _ => hv.elim
      apply Nat.card_le_card_of_injective e
      rintro ⟨r | i, h₁⟩ ⟨s | j, h₂⟩ he <;>
        first | exact h₁.elim | exact h₂.elim | exact Subtype.ext (congrArg Sum.inl he)
    have := hdegree w
    omega
  have hsize := Nat.card_le_card_of_injective f hf
  rw [Nat.card_sum] at hsize
  exact ⟨hH, hdegree, hc, hi, hsize⟩

/-- The two-step extension half of §6.10 for an actual independent set
whose neighborhood has exactly one more element. -/
theorem nearDyadic_path_in_tight_independent_incidence [Fintype V]
    {G : SimpleGraph V} (hG : IsOrderMinimalCounterexample G)
    {I : Set V} (hI : G.IsIndepSet I)
    (hcard : (⋃ v ∈ I, G.neighborSet v).ncard = I.ncard + 1)
    (a b : (⋃ v ∈ I, G.neighborSet v : Set V)) (hab : a ≠ b) :
    ∃ (k : ℕ) (p : (independentIncidence G I (⋃ v ∈ I, G.neighborSet v)).Walk
        (.inl a) (.inl b)), 2 ≤ k ∧ p.IsPath ∧ p.length + 2 = 2 ^ k := by
  classical
  let R : Set V := ⋃ v ∈ I, G.neighborSet v
  letI : Fintype R := Fintype.ofFinite _
  letI : Fintype I := Fintype.ofFinite _
  obtain ⟨hH, hdegree, hcard', hi, hsize⟩ := tight_independent_incidence_data hG hI hcard a b hab
  exact nearDyadic_path_in_tight_bipartite_graph hG (independentIncidence G I R) a b hab hH
    (fun _ _ hv => hv) hdegree hcard' hsize hi

end Erdos64.ShortCycleReductions
