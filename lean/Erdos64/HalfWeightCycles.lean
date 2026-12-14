import Erdos64.EvenCyclePartition

namespace Erdos64.ShortCycleReductions
open SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

private noncomputable def adjustment {a b : V} : G.Walk a b → Sym2 V → ℚ
  | .nil, _ => 0
  | @Walk.cons _ _ a b _ _ p, e => (if e = s(a,b) then 1/2 else 0) - adjustment p e

omit [Fintype V] in
private theorem adjustment_values {a b : V} (p : G.Walk a b) (trail : p.IsTrail) (e : Sym2 V) :
    (e ∉ p.edges → adjustment p e = 0) ∧
      (e ∈ p.edges → adjustment p e = 1/2 ∨ adjustment p e = -(1/2)) := by
  classical
  induction p with
  | nil => simp [adjustment]
  | @cons a b c ab p ih =>
    have hn := trail.edges_nodup
    rw [Walk.edges_cons, List.nodup_cons] at hn
    have tail : p.IsTrail := by rw [Walk.isTrail_def]; exact hn.2
    obtain ⟨outside,inside⟩ := ih tail
    by_cases eq : e = s(a,b)
    · subst e
      simp [adjustment, outside hn.1]
    · simp only [Walk.edges_cons, List.mem_cons, eq, false_or, adjustment, if_false, zero_sub]
      exact ⟨fun h => by rw [outside h,neg_zero], fun h => by
        rcases inside h with h|h <;> rw [h] <;> norm_num⟩

private theorem sum_edge_indicator (a b v : V) (ab : a ≠ b) :
    (∑ u : V, if s(v,u) = s(a,b) then (1/2 : ℚ) else 0) =
      (if v = a then 1/2 else 0) + (if v = b then 1/2 else 0) := by
  classical
  by_cases va : v = a
  · subst v
    simp [ab]
  · by_cases vb : v = b
    · subst v
      simp [va]
    · simp [va,vb]

private theorem adjustment_sum {a b : V} (p : G.Walk a b) (v : V) :
    (∑ u, adjustment p s(v,u)) =
      (if v = a then 1/2 else 0) +
        (if Even p.length then -1 else 1) * (if v = b then 1/2 else 0) := by
  classical
  induction p with
  | nil =>
    simp only [adjustment, Finset.sum_const_zero, Walk.length_nil,
      show Even (0 : ℕ) by decide, if_true]
    ring
  | @cons a b c ab p ih =>
    simp only [adjustment, Walk.length_cons, Finset.sum_sub_distrib]
    rw [sum_edge_indicator a b v ab.ne,ih]
    by_cases h : Even p.length
    · have hn : ¬ Even (p.length+1) := by simp [Nat.even_add_one,h]
      simp only [h,hn,if_true,if_false]
      ring
    · have hn : Even (p.length+1) := by simp [Nat.even_add_one,h]
      simp only [h,hn,if_true,if_false]
      ring

private def IsHalfFactor (G : SimpleGraph V) (f : V → ℕ) (w : V → V → ℚ) : Prop :=
  (∀ u v, w u v = w v u) ∧ (∀ u v, ¬ G.Adj u v → w u v = 0) ∧
    (∀ u v, w u v = 0 ∨ w u v = 1/2 ∨ w u v = 1) ∧
    (∀ v, ∑ u, w v u = f v)

private def halfGraph (w : V → V → ℚ) (symm : ∀ u v, w u v = w v u)
    (off : ∀ u v, ¬ G.Adj u v → w u v = 0) : SimpleGraph V where
  Adj u v := w u v = 1/2
  symm u v h := (symm v u).trans h
  loopless u h := by
    change w u u = 1/2 at h
    rw [off u u (G.loopless u)] at h
    norm_num at h

private abbrev halfOf {f : V → ℕ} {w : V → V → ℚ} (h : IsHalfFactor G f w) :=
  halfGraph w h.1 h.2.1

private theorem half_le {f : V → ℕ} {w : V → V → ℚ} (h : IsHalfFactor G f w) : halfOf h ≤ G := by
  intro a b hab
  by_contra no
  change w a b = 1/2 at hab
  rw [h.2.1 a b no] at hab
  norm_num at hab

private theorem half_even {f : V → ℕ} {w : V → V → ℚ} (h : IsHalfFactor G f w) (v : V) :
    Even (Nat.card ((halfOf h).neighborSet v)) := by
  classical
  let F := Finset.univ.filter fun u => w v u = 1/2
  let I := Finset.univ.filter fun u => w v u = 1
  have point (u : V) : w v u =
      (if w v u = 1/2 then (1/2 : ℚ) else 0) + (if w v u = 1 then 1 else 0) := by
    rcases h.2.2.1 v u with z|z|z <;> rw [z] <;> norm_num
  have sum : (f v : ℚ) = F.card * (1/2 : ℚ) + I.card := by
    rw [← h.2.2.2 v]
    calc
      _ = ∑ u, ((if w v u = 1/2 then (1/2 : ℚ) else 0) + (if w v u = 1 then 1 else 0)) :=
        Finset.sum_congr rfl (fun u _ => point u)
      _ = _ := by
        rw [Finset.sum_add_distrib,← Finset.sum_filter,← Finset.sum_filter]
        simp [F,I,nsmul_eq_mul]
  have eq : F.card + 2 * I.card = 2 * f v := by
    exact_mod_cast (show (F.card : ℚ) + 2 * I.card = 2 * f v by linarith)
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  have same : (Finset.univ.filter fun u => u ∈ (halfOf h).neighborSet v) = F := by
    ext u
    simp only [F,Finset.mem_filter,Finset.mem_univ,true_and]
    rfl
  rw [same]
  exact Nat.even_iff.mpr (by omega)

private theorem no_even_trail_of_minimal {f : V → ℕ} {w : V → V → ℚ}
    (h : IsHalfFactor G f w)
    (min : ∀ w' (h' : IsHalfFactor G f w'), (halfOf h).edgeFinset.card ≤ (halfOf h').edgeFinset.card)
    {v : V} (p : (halfOf h).Walk v v) (trail : p.IsTrail) (even : Even p.length) (nonempty : ¬ p.Nil) :
    False := by
  classical
  let w' (a b : V) := w a b + adjustment p s(a,b)
  have on (a b : V) (hit : s(a,b) ∈ p.edges) : w a b = 1/2 := p.adj_of_mem_edges hit
  have hw' : IsHalfFactor G f w' := by
    refine ⟨?_,?_,?_,?_⟩
    · intro a b
      change w a b + adjustment p s(a,b) = w b a + adjustment p s(b,a)
      rw [h.1 a b,show s(a,b) = s(b,a) from Sym2.eq_swap]
    · intro a b no
      have miss : s(a,b) ∉ p.edges := fun hit => no (half_le h (on a b hit))
      simp only [w',h.2.1 a b no,(adjustment_values p trail _).1 miss,add_zero]
    · intro a b
      by_cases hit : s(a,b) ∈ p.edges
      · rcases (adjustment_values p trail _).2 hit with plus|minus
        · simp [w',on a b hit,plus]; norm_num
        · simp [w',on a b hit,minus]
      · simpa only [w',(adjustment_values p trail _).1 hit,add_zero] using h.2.2.1 a b
    · intro a
      change (∑ b, (w a b + adjustment p s(a,b))) = (f a : ℚ)
      rw [Finset.sum_add_distrib,h.2.2.2,adjustment_sum]
      simp only [even, if_true]
      split_ifs <;> norm_num
  have subset : (halfOf hw').edgeFinset ⊆ (halfOf h).edgeFinset := by
    intro e he
    induction e using Sym2.ind with
    | h a b =>
      rw [mem_edgeFinset] at he ⊢
      change w' a b = 1/2 at he
      change w a b = 1/2
      by_cases hit : s(a,b) ∈ p.edges
      · exact on a b hit
      · simpa only [w',(adjustment_values p trail _).1 hit,add_zero] using he
  have strict : (halfOf hw').edgeFinset ⊂ (halfOf h).edgeFinset := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨subset,fun eq => ?_⟩
    obtain ⟨e,he⟩ : ∃ e, e ∈ p.edges := by
      cases p with
      | nil => exact (nonempty Walk.Nil.nil).elim
      | @cons _ z _ h q => exact ⟨s(v,z), by simp⟩
    induction e using Sym2.ind with
    | h a b =>
      have hmem : s(a,b) ∈ (halfOf h).edgeFinset := mem_edgeFinset.mpr (on a b he)
      have bad := mem_edgeFinset.mp (eq ▸ hmem : s(a,b) ∈ (halfOf hw').edgeFinset)
      change w' a b = 1/2 at bad
      rcases (adjustment_values p trail _).2 he with plus|minus
      · norm_num [w',on a b he,plus] at bad
      · norm_num [w',on a b he,minus] at bad
  exact (not_lt_of_ge (min w' hw')) (Finset.card_lt_card strict)

private theorem flip_odd_arc_at_chord {f : V → ℕ} {w : V → V → ℚ}
    (h : IsHalfFactor G f w) {a b : V} (edge : G.Adj a b) (integral : w a b ≠ 1/2)
    (p : G.Walk a b) (trail : p.IsTrail) (odd : Odd p.length)
    (onHalf : ∀ u v, s(u, v) ∈ p.edges → w u v = 1/2) :
    ∃ w' : V → V → ℚ, IsHalfFactor G f w' ∧
      ∀ u v, w' u v = 1/2 ↔ s(u, v) = s(a, b) ∨
        (w u v = 1/2 ∧ s(u, v) ∉ p.edges) := by
  classical
  let d : ℚ := if w a b = 0 then -1 else 1
  have sign : d = -1 ∨ d = 1 := by by_cases z : w a b = 0 <;> simp [d, z]
  let bump (e : Sym2 V) : ℚ := d * (adjustment p e - (if e = s(a, b) then 1/2 else 0))
  let w' (u v : V) := w u v + bump s(u, v)
  have connector (u v : V) (eq : s(u, v) = s(a, b)) : w u v = w a b := by
    rcases Sym2.eq_iff.mp eq with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · rw [hu, hv]
    · exact (congrArg₂ w hu hv).trans (h.1 b a)
  have onChord (u v : V) (eq : s(u, v) = s(a, b)) : w' u v = 1/2 := by
    have miss : s(u, v) ∉ p.edges := fun hp ↦
      integral ((connector u v eq).symm.trans (onHalf u v hp))
    simp only [w', bump, connector u v eq, (adjustment_values p trail _).1 miss, if_pos eq]
    rcases h.2.2.1 a b with z | z | z
    · norm_num [d, z]
    · exact (integral z).elim
    · norm_num [d, z]
  have onArc (u v : V) (hp : s(u, v) ∈ p.edges) : w' u v = 0 ∨ w' u v = 1 := by
    have old := onHalf u v hp
    have ne : s(u, v) ≠ s(a, b) := fun eq ↦ integral ((connector u v eq).symm.trans old)
    simp only [w', bump, if_neg ne, sub_zero, old]
    rcases sign with ds | ds <;> rcases (adjustment_values p trail _).2 hp with hs | hs <;>
      norm_num [ds, hs]
  have outside (u v : V) (ne : s(u, v) ≠ s(a, b)) (hp : s(u, v) ∉ p.edges) :
      w' u v = w u v := by
    simp only [w', bump, if_neg ne, (adjustment_values p trail _).1 hp, sub_zero, mul_zero, add_zero]
  refine ⟨w', ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro u v
    change w u v + bump s(u, v) = w v u + bump s(v, u)
    rw [h.1 u v, Sym2.eq_swap]
  · intro u v no
    have ne : s(u, v) ≠ s(a, b) := fun eq ↦
      no (show s(u, v) ∈ G.edgeSet from eq.symm ▸ (show s(a, b) ∈ G.edgeSet from edge))
    exact (outside u v ne (fun hp ↦ no (p.adj_of_mem_edges hp))).trans (h.2.1 u v no)
  · intro u v
    by_cases eq : s(u, v) = s(a, b)
    · exact Or.inr (Or.inl (onChord u v eq))
    by_cases hp : s(u, v) ∈ p.edges
    · exact (onArc u v hp).imp_right Or.inr
    rw [outside u v eq hp]
    exact h.2.2.1 u v
  · intro v
    change (∑ u, (w v u + bump s(v, u))) = (f v : ℚ)
    rw [Finset.sum_add_distrib, h.2.2.2]
    simp only [bump, ← Finset.mul_sum, Finset.sum_sub_distrib]
    rw [adjustment_sum, sum_edge_indicator a b v edge.ne]
    simp [Nat.not_even_iff_odd.mpr odd]
  · intro u v
    by_cases eq : s(u, v) = s(a, b)
    · simp [eq, onChord u v eq]
    by_cases hp : s(u, v) ∈ p.edges
    · rcases onArc u v hp with z | z <;> norm_num [eq, hp, z]
    simp [eq, hp, outside u v eq hp]

/-- An integral chord of a half-weight odd cycle can replace its odd arc.
The resulting half-weight cycle is shorter, and all half-weight edges
outside the original cycle are retained. -/
theorem shorten_half_weight_cycle_at_chord {f : V → ℕ} {w : V → V → ℚ}
    (symm : ∀ u v, w u v = w v u) (off : ∀ u v, ¬ G.Adj u v → w u v = 0)
    (values : ∀ u v, w u v = 0 ∨ w u v = 1/2 ∨ w u v = 1)
    (rows : ∀ v, ∑ u, w v u = f v)
    {base : V} (C : G.Walk base base) (cycle : C.IsCycle) (odd : Odd C.length)
    (half : ∀ u v, s(u, v) ∈ C.edges → w u v = 1/2)
    {x y : V} (hx : x ∈ C.support) (hy : y ∈ C.support)
    (edge : G.Adj x y) (chord : s(x, y) ∉ C.edges) (integral : w x y ≠ 1/2) :
    ∃ (w' : V → V → ℚ) (root : V) (D : G.Walk root root),
      (∀ u v, w' u v = w' v u) ∧ (∀ u v, ¬ G.Adj u v → w' u v = 0) ∧
      (∀ u v, w' u v = 0 ∨ w' u v = 1/2 ∨ w' u v = 1) ∧ (∀ v, ∑ u, w' v u = f v) ∧
      D.IsCycle ∧ Odd D.length ∧ D.length < C.length ∧ D.support ⊆ C.support ∧
      ∀ u v, w' u v = 1/2 ↔ s(u, v) ∈ D.edges ∨
        (w u v = 1/2 ∧ s(u, v) ∉ C.edges) := by
  classical
  let R := C.rotate hx
  have memR (z : V) : z ∈ R.support ↔ z ∈ C.support := by
    change z ∈ ((C.dropUntil x hx).append (C.takeUntil x hx)).support ↔ _
    rw [Walk.mem_support_append_iff, or_comm, ← Walk.mem_support_append_iff, C.take_spec hx]
  have hyR := (memR y).mpr hy
  let P := R.takeUntil y hyR
  let Q := R.dropUntil y hyR
  have perm : R.edges.Perm C.edges := (C.rotate_edges hx).perm
  have split : P.append Q = R := R.take_spec hyR
  have rc : R.IsCycle := cycle.rotate hx
  have pathP : P.IsPath := rc.isPath_takeUntil hyR
  have pathQ : Q.IsPath := (split.symm ▸ rc : (P.append Q).IsCycle).isPath_of_append_right
    (Walk.not_nil_of_ne edge.ne)
  have union (e : Sym2 V) : e ∈ C.edges ↔ e ∈ P.edges ∨ e ∈ Q.edges := by
    rw [← perm.mem_iff, ← split, Walk.edges_append, List.mem_append]
  have total : P.length + Q.length = C.length := by
    rw [← Walk.length_append, split]
    simpa only [Walk.length_edges] using perm.length_eq
  have disjoint : P.edges.Disjoint Q.edges := by
    have nodup := rc.isTrail.edges_nodup
    rw [← split, Walk.edges_append, List.nodup_append] at nodup
    exact List.disjoint_iff_ne.mpr nodup.2.2
  have supportP : P.support ⊆ C.support :=
    fun _ h ↦ (memR _).mp (R.support_takeUntil_subset hyR h)
  have supportQ : Q.support ⊆ C.support :=
    fun _ h ↦ (memR _).mp (R.support_dropUntil_subset hyR h)
  have longer {a b : V} (e : G.Adj a b) (A : G.Walk a b)
      (missing : s(a, b) ∉ A.edges) : 1 < A.length := by
    have pos := Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne (p := A) e.ne)
    have notOne : A.length ≠ 1 := by
      intro len
      apply missing
      cases A with
      | nil => simp at len
      | cons e tail =>
        cases tail with
        | nil => simp
        | cons e' rest => simp at len
    omega
  -- Orient the two arcs so the rounded arc is traversed first.
  let result := fun (w' : V → V → ℚ) (r : V) (D : G.Walk r r) ↦
    IsHalfFactor G f w' ∧ D.IsCycle ∧ Odd D.length ∧ D.length < C.length ∧
    D.support ⊆ C.support ∧ ∀ u v, w' u v = 1/2 ↔ s(u, v) ∈ D.edges ∨
      (w u v = 1/2 ∧ s(u, v) ∉ C.edges)
  have splice {a b : V} (e : G.Adj a b) (A : G.Walk a b) (B : G.Walk b a)
      (oddA : Odd A.length) (pathA : A.IsPath) (pathB : B.IsPath)
      (edges : ∀ z, z ∈ C.edges ↔ z ∈ A.edges ∨ z ∈ B.edges)
      (apart : A.edges.Disjoint B.edges) (len : A.length + B.length = C.length)
      (subB : B.support ⊆ C.support) (noChord : s(a, b) ∉ C.edges)
      (int : w a b ≠ 1/2) : ∃ w' r D, result w' r D := by
    obtain ⟨w', good, changed⟩ :=
      flip_odd_arc_at_chord ⟨symm, off, values, rows⟩ e int A pathA.isTrail oddA
        (fun u v h ↦ half u v ((edges _).mpr (Or.inl h)))
    let D := B.cons e
    have cycleD : D.IsCycle :=
      (Walk.cons_isCycle_iff B e).mpr ⟨pathB, fun h ↦ noChord ((edges _).mpr (Or.inr h))⟩
    have oddD : Odd D.length := by
      change Odd (B.length + 1)
      simp only [Nat.odd_iff] at oddA odd ⊢
      omega
    have shorter : D.length < C.length := by
      have h := longer e A (fun h ↦ noChord ((edges _).mpr (Or.inl h)))
      change B.length + 1 < C.length
      omega
    refine ⟨w', a, D, good, cycleD, oddD, shorter, ?_, ?_⟩
    · intro z hz
      rcases List.mem_cons.mp (show z ∈ a :: B.support from hz) with rfl | hz
      · exact subB B.end_mem_support
      · exact subB hz
    · intro u v
      rw [changed, edges]
      simp only [D, Walk.edges_cons, List.mem_cons]
      have preserve (hb : s(u, v) ∈ B.edges) : w u v = 1/2 ∧ s(u, v) ∉ A.edges :=
        ⟨half u v ((edges _).mpr (Or.inr hb)), List.disjoint_left.mp apart.symm hb⟩
      tauto
  obtain ⟨w', r, D, good, simple, oddD, len, sub, remaining⟩ :
      ∃ w' r D, result w' r D := by
    by_cases hp : Odd P.length
    · exact splice edge P Q hp pathP pathQ union disjoint total supportQ chord integral
    · have hq : Odd Q.length := by
        simp only [Nat.odd_iff] at odd hp ⊢
        omega
      exact splice edge.symm Q P hq pathQ pathP (fun e ↦ (union e).trans or_comm)
        disjoint.symm ((Nat.add_comm _ _).trans total) supportP
        (fun h ↦ chord (Sym2.eq_swap ▸ h)) (fun h ↦ integral ((symm x y).trans h))
  exact ⟨w', r, D, good.1, good.2.1, good.2.2.1, good.2.2.2, simple, oddD, len, sub, remaining⟩

private theorem flip_joined_odd_cycles {f : V → ℕ} {w : V → V → ℚ}
    (h : IsHalfFactor G f w) {a b : V} (edge : G.Adj a b) (integral : w a b ≠ 1/2)
    (p : (halfOf h).Walk a a) (q : (halfOf h).Walk b b)
    (pt : p.IsTrail) (qt : q.IsTrail) (po : Odd p.length) (qo : Odd q.length)
    (apart : p.edges.Disjoint q.edges) :
    ∃ (w' : V → V → ℚ) (_ : IsHalfFactor G f w'), w' a b = 1 - w a b ∧
      ∀ u v, w' u v = 1/2 ↔
        w u v = 1/2 ∧ s(u,v) ∉ p.edges ∧ s(u,v) ∉ q.edges := by
  classical
  let d : ℚ := if w a b = 0 then -1 else 1
  have sign : d = -1 ∨ d = 1 := by
    by_cases z : w a b = 0 <;> simp [d,z]
  have flip : w a b - d = 1 - w a b := by
    rcases h.2.2.1 a b with z|z|z
    · norm_num [d,z]
    · exact (integral z).elim
    · norm_num [d,z]
  let bump (e : Sym2 V) : ℚ :=
    d * (adjustment p e + adjustment q e - 2 * (if e = s(a,b) then 1/2 else 0))
  let w' (u v : V) := w u v + bump s(u,v)
  have connector (u v : V) (eq : s(u,v) = s(a,b)) : w u v = w a b := by
    rcases Sym2.eq_iff.mp eq with ⟨hu,hv⟩|⟨hu,hv⟩
    · rw [hu,hv]
    · exact (congrArg₂ w hu hv).trans (h.1 b a)
  have onP (u v : V) (hit : s(u,v) ∈ p.edges) : w u v = 1/2 := p.adj_of_mem_edges hit
  have onQ (u v : V) (hit : s(u,v) ∈ q.edges) : w u v = 1/2 := q.adj_of_mem_edges hit
  have outside (u v : V) (hp : s(u,v) ∉ p.edges) (hq : s(u,v) ∉ q.edges)
      (ne : s(u,v) ≠ s(a,b)) : w' u v = w u v := by
    simp only [w',bump,(adjustment_values p pt _).1 hp,(adjustment_values q qt _).1 hq,
      if_neg ne, mul_zero, add_zero, sub_zero]
  have onEdge (u v : V) (eq : s(u,v) = s(a,b)) : w' u v = 1 - w a b := by
    have hp : s(u,v) ∉ p.edges := fun hit => integral ((connector u v eq).symm.trans (onP u v hit))
    have hq : s(u,v) ∉ q.edges := fun hit => integral ((connector u v eq).symm.trans (onQ u v hit))
    rw [show w' u v = w u v + bump s(u,v) from rfl, connector u v eq]
    simp only [bump,(adjustment_values p pt _).1 hp,(adjustment_values q qt _).1 hq,if_pos eq]
    linarith
  have onCycles (u v : V) (hit : s(u,v) ∈ p.edges ∨ s(u,v) ∈ q.edges) :
      w' u v = 0 ∨ w' u v = 1 := by
    have old : w u v = 1/2 := hit.elim (onP u v) (onQ u v)
    have ne : s(u,v) ≠ s(a,b) := fun eq => integral ((connector u v eq).symm.trans old)
    have adj : adjustment p s(u,v) + adjustment q s(u,v) = 1/2 ∨
        adjustment p s(u,v) + adjustment q s(u,v) = -(1/2) := by
      rcases hit with hp|hq
      · have hq := List.disjoint_left.mp apart hp
        rw [(adjustment_values q qt _).1 hq,add_zero]
        exact (adjustment_values p pt _).2 hp
      · have hp := List.disjoint_left.mp apart.symm hq
        rw [(adjustment_values p pt _).1 hp,zero_add]
        exact (adjustment_values q qt _).2 hq
    rcases sign with ds|ds <;> rcases adj with hs|hs <;>
      norm_num only [w',bump,old,ds,hs,if_neg ne,mul_zero,sub_zero,neg_mul,one_mul] <;>
      norm_num
  have edgeValues (u v : V) (eq : s(u,v) = s(a,b)) : w' u v = 0 ∨ w' u v = 1 := by
    rw [onEdge u v eq]
    rcases h.2.2.1 a b with z|z|z
    · norm_num [z]
    · exact (integral z).elim
    · norm_num [z]
  have hw' : IsHalfFactor G f w' := by
    refine ⟨?_,?_,?_,?_⟩
    · intro u v
      change w u v + bump s(u,v) = w v u + bump s(v,u)
      rw [h.1 u v,show s(u,v) = s(v,u) from Sym2.eq_swap]
    · intro u v no
      have ne : s(u,v) ≠ s(a,b) := fun eq => by
        have member : s(a,b) ∈ G.edgeSet := edge
        exact no (show s(u,v) ∈ G.edgeSet from eq.symm ▸ member)
      have hp : s(u,v) ∉ p.edges := fun hit => no (half_le h (onP u v hit))
      have hq : s(u,v) ∉ q.edges := fun hit => no (half_le h (onQ u v hit))
      exact (outside u v hp hq ne).trans (h.2.1 u v no)
    · intro u v
      by_cases eq : s(u,v) = s(a,b)
      · exact (edgeValues u v eq).imp_right Or.inr
      by_cases hp : s(u,v) ∈ p.edges
      · exact (onCycles u v (Or.inl hp)).imp_right Or.inr
      by_cases hq : s(u,v) ∈ q.edges
      · exact (onCycles u v (Or.inr hq)).imp_right Or.inr
      rw [outside u v hp hq eq]
      exact h.2.2.1 u v
    · intro v
      change (∑ u, (w v u + bump s(v,u))) = (f v : ℚ)
      rw [Finset.sum_add_distrib,h.2.2.2]
      simp only [bump, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [adjustment_sum,adjustment_sum,sum_edge_indicator a b v edge.ne]
      simp only [Nat.not_even_iff_odd.mpr po,Nat.not_even_iff_odd.mpr qo,if_false]
      ring
  refine ⟨w',hw',onEdge a b rfl,?_⟩
  intro u v
  have exclude (both : w' u v = 0 ∨ w' u v = 1) : w' u v ≠ 1/2 := by
    rcases both with z|z <;> rw [z] <;> norm_num
  by_cases eq : s(u,v) = s(a,b)
  · simp only [exclude (edgeValues u v eq),connector u v eq,integral,false_and]
  by_cases hp : s(u,v) ∈ p.edges
  · simp only [hp,not_true_eq_false,exclude (onCycles u v (Or.inl hp)),false_and,and_false]
  by_cases hq : s(u,v) ∈ q.edges
  · simp only [hq,not_true_eq_false,exclude (onCycles u v (Or.inr hq)),and_false]
  simp [hp,hq,outside u v hp hq eq]

/-- Flipping a connector between two distinct half-weight odd cycles
preserves the weighted degrees and removes exactly those two cycles. -/
theorem flip_half_weight_odd_cycles_at_connector {f : V → ℕ} {w : V → V → ℚ}
    (symm : ∀ u v, w u v = w v u) (off : ∀ u v, ¬ G.Adj u v → w u v = 0)
    (values : ∀ u v, w u v = 0 ∨ w u v = 1/2 ∨ w u v = 1)
    (rows : ∀ v, ∑ u, w v u = f v)
    {n : ℕ} {base : Fin n → V} (C : ∀ i, G.Walk (base i) (base i))
    (odd : ∀ i, (C i).IsCycle ∧ Odd (C i).length)
    (apart : ∀ i j, i ≠ j → (C i).support.Disjoint (C j).support)
    (half : ∀ u v, w u v = 1/2 ↔ ∃ i, s(u, v) ∈ (C i).edges)
    {i j : Fin n} (ne : i ≠ j) {a b : V}
    (ha : a ∈ (C i).support) (hb : b ∈ (C j).support) (edge : G.Adj a b) :
    ∃ w' : V → V → ℚ, (∀ u v, w' u v = w' v u) ∧
      (∀ u v, ¬ G.Adj u v → w' u v = 0) ∧
      (∀ u v, w' u v = 0 ∨ w' u v = 1/2 ∨ w' u v = 1) ∧
      (∀ v, ∑ u, w' v u = f v) ∧
      w' a b = 1 - w a b ∧
      ∀ u v, w' u v = 1/2 ↔ ∃ k, k ≠ i ∧ k ≠ j ∧ s(u, v) ∈ (C k).edges := by
  classical
  let h : IsHalfFactor G f w := ⟨symm, off, values, rows⟩
  have unique {k l : Fin n} {x : V} (hk : x ∈ (C k).support) (hl : x ∈ (C l).support) :
      k = l := by
    by_contra ne
    exact List.disjoint_left.mp (apart k l ne) hk hl
  have integral : w a b ≠ 1/2 := by
    intro hab
    obtain ⟨k, hk⟩ := (half a b).mp hab
    exact ne ((unique ha ((C k).fst_mem_support_of_mem_edges hk)).trans
      (unique ((C k).snd_mem_support_of_mem_edges hk) hb))
  have inside (k : Fin n) : ∀ e ∈ (C k).edges, e ∈ (halfOf h).edgeSet := by
    intro e
    induction e using Sym2.ind with
    | h u v => exact fun he ↦ (half u v).mpr ⟨k, he⟩
  let D (k : Fin n) := (C k).transfer (halfOf h) (inside k)
  have edges (k : Fin n) : (D k).edges = (C k).edges := (C k).edges_transfer _
  have support (k : Fin n) : (D k).support = (C k).support := (C k).support_transfer _
  have da : a ∈ (D i).support := (support i).symm ▸ ha
  have db : b ∈ (D j).support := (support j).symm ▸ hb
  let p := (D i).rotate da
  let q := (D j).rotate db
  have pe : p.edges.Perm (C i).edges := edges i ▸ ((D i).rotate_edges da).perm
  have qe : q.edges.Perm (C j).edges := edges j ▸ ((D j).rotate_edges db).perm
  have trail (k : Fin n) : (D k).IsTrail := ((odd k).1.transfer (inside k)).isTrail
  have edgeApart : (C i).edges.Disjoint (C j).edges := by
    apply List.disjoint_left.mpr
    intro e hi hj
    induction e using Sym2.ind with
    | h u v =>
      exact ne (unique ((C i).fst_mem_support_of_mem_edges hi)
        ((C j).fst_mem_support_of_mem_edges hj))
  have plen : p.length = (C i).length := by simpa only [Walk.length_edges] using pe.length_eq
  have qlen : q.length = (C j).length := by simpa only [Walk.length_edges] using qe.length_eq
  obtain ⟨w', good, flipped, remaining⟩ := flip_joined_odd_cycles h edge integral p q
    ((trail i).rotate da) ((trail j).rotate db) (plen ▸ (odd i).2) (qlen ▸ (odd j).2)
    (pe.disjoint_left.mpr (qe.disjoint_right.mpr edgeApart))
  refine ⟨w', good.1, good.2.1, good.2.2.1, good.2.2.2, flipped, ?_⟩
  intro u v
  rw [remaining, pe.mem_iff, qe.mem_iff, half]
  constructor
  · rintro ⟨⟨k, hk⟩, ni, nj⟩
    exact ⟨k, fun eq ↦ ni (eq ▸ hk), fun eq ↦ nj (eq ▸ hk), hk⟩
  · rintro ⟨k, ki, kj, hk⟩
    have same {l : Fin n} (hl : s(u, v) ∈ (C l).edges) : k = l :=
      unique ((C k).fst_mem_support_of_mem_edges hk) ((C l).fst_mem_support_of_mem_edges hl)
    exact ⟨⟨k, hk⟩, fun hi ↦ ki (same hi), fun hj ↦ kj (same hj)⟩

/-- The half-weight edges can be chosen to be exactly a family of disjoint
odd cycles, with no original edge between two different cycles. -/
theorem half_integral_factor_separated_odd_cycles (G : SimpleGraph V) (f : V → ℕ)
    (feasible : ∃ w : V → V → ℚ, (∀ u v, w u v = w v u) ∧
      (∀ u v, ¬ G.Adj u v → w u v = 0) ∧
      (∀ u v, w u v = 0 ∨ w u v = 1/2 ∨ w u v = 1) ∧
      (∀ v, ∑ u, w v u = f v)) :
    ∃ w : V → V → ℚ, (∀ u v, w u v = w v u) ∧
      (∀ u v, ¬ G.Adj u v → w u v = 0) ∧
      (∀ u v, w u v = 0 ∨ w u v = 1/2 ∨ w u v = 1) ∧
      (∀ v, ∑ u, w v u = f v) ∧
      ∃ (n : ℕ) (base : Fin n → V) (C : (i : Fin n) → G.Walk (base i) (base i)),
        (∀ i, (C i).IsCycle ∧ Odd (C i).length) ∧
        (∀ i j, i ≠ j → (C i).support.Disjoint (C j).support) ∧
        (∀ u v, w u v = 1/2 ↔ ∃ i, s(u,v) ∈ (C i).edges) ∧
        (∀ i j, i ≠ j → ∀ u ∈ (C i).support, ∀ v ∈ (C j).support, ¬ G.Adj u v) := by
  classical
  let P (n : ℕ) := ∃ (w : V → V → ℚ) (h : IsHalfFactor G f w), (halfOf h).edgeFinset.card = n
  have hn : ∃ n, P n := by
    obtain ⟨w,h⟩ := feasible
    exact ⟨_,w,h,rfl⟩
  obtain ⟨w,h,card⟩ := Nat.find_spec hn
  have min (w') (h' : IsHalfFactor G f w') :
      (halfOf h).edgeFinset.card ≤ (halfOf h').edgeFinset.card := by
    rw [card]
    exact Nat.find_min' hn ⟨w',h',rfl⟩
  obtain ⟨F,cycles,disjoint,cover⟩ := exists_cycle_partition_of_even (halfOf h) (half_even h)
  let index : Fin F.card ≃ ↥F := (Fintype.equivFinOfCardEq (Fintype.card_coe F)).symm
  choose base C simple edges using fun i : Fin F.card =>
    cycles (index i).val (index i).property
  have edgeApart (i j) (ne : i ≠ j) : (C i).edges.Disjoint (C j).edges := by
    apply List.disjoint_left.mpr
    intro e hi hj
    have di := disjoint (index i).property (index j).property
      (fun eq => ne (index.injective (Subtype.ext eq)))
    have ei : e ∈ (index i).val := by rw [edges i,List.mem_toFinset]; exact hi
    have ej : e ∈ (index j).val := by rw [edges j,List.mem_toFinset]; exact hj
    exact Finset.disjoint_left.mp di ei ej
  have odd (i) : Odd (C i).length := by
    apply Nat.not_even_iff_odd.mp
    intro even
    exact no_even_trail_of_minimal h min (C i) (simple i).isTrail even (simple i).not_nil
  have apart (i j) (ne : i ≠ j) : (C i).support.Disjoint (C j).support := by
    apply List.disjoint_left.mpr
    intro x xi xj
    let p := (C i).rotate xi
    let q := (C j).rotate xj
    have hp := (simple i).rotate xi
    have hq := (simple j).rotate xj
    have pe : p.edges.Perm (C i).edges := ((C i).rotate_edges xi).perm
    have qe : q.edges.Perm (C j).edges := ((C j).rotate_edges xj).perm
    have ed : p.edges.Disjoint q.edges := pe.disjoint_left.mpr
      (qe.disjoint_right.mpr (edgeApart i j ne))
    have simpleTrail : (p.append q).IsTrail := by
      rw [Walk.isTrail_def,Walk.edges_append,List.nodup_append]
      exact ⟨hp.isTrail.edges_nodup,hq.isTrail.edges_nodup,List.disjoint_iff_ne.mp ed⟩
    have plen : p.length = (C i).length := by simpa only [Walk.length_edges] using pe.length_eq
    have qlen : q.length = (C j).length := by simpa only [Walk.length_edges] using qe.length_eq
    have even : Even (p.append q).length := by
      rw [Walk.length_append,plen,qlen]
      exact (odd i).add_odd (odd j)
    have used : ¬ (p.append q).Nil := by
      apply Walk.not_nil_iff_lt_length.mpr
      rw [Walk.length_append]
      have : 3 ≤ p.length := hp.three_le_length
      omega
    exact no_even_trail_of_minimal h min _ simpleTrail even used
  have halfEdges (u v : V) : w u v = 1/2 ↔ ∃ i, s(u,v) ∈ (C i).edges := by
    change (halfOf h).Adj u v ↔ _
    rw [← mem_edgeSet, ← mem_edgeFinset, ← cover]
    constructor
    · intro he
      obtain ⟨E,hE,eh⟩ := Finset.mem_biUnion.mp he
      obtain ⟨i,hi⟩ := index.surjective ⟨E,hE⟩
      refine ⟨i,?_⟩
      have mem : s(u,v) ∈ (index i).val := by rw [hi]; exact eh
      rw [edges i,List.mem_toFinset] at mem
      exact mem
    · rintro ⟨i,hi⟩
      apply Finset.mem_biUnion.mpr
      refine ⟨(index i).val,(index i).property,?_⟩
      rw [id_eq,edges i,List.mem_toFinset]
      exact hi
  have separated (i j) (ne : i ≠ j) (u) (hu : u ∈ (C i).support)
      (v) (hv : v ∈ (C j).support) : ¬ G.Adj u v := by
    intro edge
    have integral : w u v ≠ 1/2 := by
      intro half
      obtain ⟨l,hl⟩ := (halfEdges u v).mp half
      have ul : u ∈ (C l).support := (C l).fst_mem_support_of_mem_edges hl
      have vl : v ∈ (C l).support := (C l).snd_mem_support_of_mem_edges hl
      have il : i = l := by
        by_contra diff
        exact List.disjoint_left.mp (apart i l diff) hu ul
      subst l
      exact List.disjoint_left.mp (apart i j ne) vl hv
    let p := (C i).rotate hu
    let q := (C j).rotate hv
    have pe : p.edges.Perm (C i).edges := ((C i).rotate_edges hu).perm
    have qe : q.edges.Perm (C j).edges := ((C j).rotate_edges hv).perm
    have ed : p.edges.Disjoint q.edges := pe.disjoint_left.mpr
      (qe.disjoint_right.mpr (edgeApart i j ne))
    have plen : p.length = (C i).length := by simpa only [Walk.length_edges] using pe.length_eq
    have qlen : q.length = (C j).length := by simpa only [Walk.length_edges] using qe.length_eq
    obtain ⟨w',hw',_,half⟩ := flip_joined_odd_cycles h edge integral p q
      ((simple i).isTrail.rotate hu) ((simple j).isTrail.rotate hv)
      (plen ▸ odd i) (qlen ▸ odd j) ed
    have strict : (halfOf hw').edgeFinset ⊂ (halfOf h).edgeFinset := by
      apply Finset.ssubset_iff_subset_ne.mpr
      constructor
      · intro e he
        induction e using Sym2.ind with
        | h a b =>
          exact mem_edgeFinset.mpr ((half a b).mp (mem_edgeFinset.mp he)).1
      · intro eq
        obtain ⟨e,he⟩ : ∃ e, e ∈ p.edges := by
          have pos : 3 ≤ p.length := ((simple i).rotate hu).three_le_length
          generalize p = t at pos ⊢
          cases t with
          | nil => simp at pos
          | @cons _ z _ h q => exact ⟨s(u,z), by simp⟩
        induction e using Sym2.ind with
        | h a b =>
          have old : s(a,b) ∈ (halfOf h).edgeFinset :=
            mem_edgeFinset.mpr (p.adj_of_mem_edges he)
          have new : s(a,b) ∈ (halfOf hw').edgeFinset := eq ▸ old
          exact ((half a b).mp (mem_edgeFinset.mp new)).2.1 he
    exact (not_lt_of_ge (min w' hw')) (Finset.card_lt_card strict)
  refine ⟨w,h.1,h.2.1,h.2.2.1,h.2.2.2,F.card,base,fun i => (C i).mapLe (half_le h),
    ?_,?_,?_,?_⟩
  · intro i
    exact ⟨(simple i).mapLe _, by simpa using odd i⟩
  · intro i j ne
    simpa using apart i j ne
  · intro u v
    simpa using halfEdges u v
  · intro i j ne u hu v hv
    exact separated i j ne u (by simpa using hu) v (by simpa using hv)

/-- An existing half-integral factor can be chosen so its half-weight edges
are exactly the edges of a vertex-disjoint family of simple odd cycles. -/
theorem half_integral_factor_odd_cycle_normal_form (G : SimpleGraph V) (f : V → ℕ)
    (feasible : ∃ w : V → V → ℚ, (∀ u v, w u v = w v u) ∧
      (∀ u v, ¬ G.Adj u v → w u v = 0) ∧
      (∀ u v, w u v = 0 ∨ w u v = 1/2 ∨ w u v = 1) ∧
      (∀ v, ∑ u, w v u = f v)) :
    ∃ w : V → V → ℚ, (∀ u v, w u v = w v u) ∧
      (∀ u v, ¬ G.Adj u v → w u v = 0) ∧
      (∀ u v, w u v = 0 ∨ w u v = 1/2 ∨ w u v = 1) ∧
      (∀ v, ∑ u, w v u = f v) ∧
      ∃ (n : ℕ) (base : Fin n → V) (C : (i : Fin n) → G.Walk (base i) (base i)),
        (∀ i, (C i).IsCycle ∧ Odd (C i).length) ∧
        (∀ i j, i ≠ j → (C i).support.Disjoint (C j).support) ∧
        (∀ u v, w u v = 1/2 ↔ ∃ i, s(u,v) ∈ (C i).edges) := by
  obtain ⟨w,sym,off,values,degree,n,base,C,odd,disjoint,cover,_⟩ :=
    half_integral_factor_separated_odd_cycles G f feasible
  exact ⟨w,sym,off,values,degree,n,base,C,odd,disjoint,cover⟩

end Erdos64.ShortCycleReductions
