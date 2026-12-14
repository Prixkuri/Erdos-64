import Erdos64.TwoStepExtension
import Erdos64.HalfIntegralFactors
import Erdos64.HalfWeightCycles

namespace Erdos64.ShortCycleReductions
open SimpleGraph
open scoped Classical

/-- The deletion inequality of §6.17. The two sets count the isolated
vertices and the degree-one vertices of `G - S`. -/
theorem low_degrees_after_deletion [Fintype V] {G : SimpleGraph V}
    (m : IsOrderMinimalCounterexample G) (S : Set V) (nonempty : S.Nonempty) :
    2 * {v ∈ Sᶜ | (G.neighborSet v ∩ Sᶜ).ncard = 0}.ncard +
      {v ∈ Sᶜ | (G.neighborSet v ∩ Sᶜ).ncard = 1}.ncard ≤ 2 * S.ncard - 2 := by
  classical
  let I := {v ∈ Sᶜ | (G.neighborSet v ∩ Sᶜ).ncard = 0}
  let L := {v ∈ Sᶜ | (G.neighborSet v ∩ Sᶜ).ncard = 1}
  let B := I ∪ L
  let D := {b ∈ B | (G.neighborSet b ∩ S).ncard = 2}
  have outside : B ⊆ Sᶜ := fun _ h => h.elim And.left And.left
  have splitDegree (v : V) :
      3 ≤ (G.neighborSet v ∩ S).ncard + (G.neighborSet v ∩ Sᶜ).ncard := by
    rw [← Set.diff_eq]
    rw [Set.ncard_inter_add_ncard_diff_eq_ncard]
    exact m.2.2.1 v
  have hmin (b : B) : 2 ≤ (G.neighborSet b.val ∩ S).ncard := by
    have split := splitDegree b.val
    rcases b.property with hi|hl
    · have zero := hi.2
      omega
    · have one := hl.2
      omega
  have sep : Disjoint S B :=
    Set.disjoint_left.mpr fun _ hs hb => outside hb hs
  have budget := crossing_degree_budget m S B sep nonempty hmin
  change 2 * B.ncard ≤ 2 * (S.ncard - 1) + D.ncard at budget
  have onlyLeaves : D ⊆ L := by
    intro v hv
    rcases hv.1 with hi|hl
    · have split := splitDegree v
      have zero := hi.2
      have two := hv.2
      omega
    · exact hl
  have iso_leaf : Disjoint I L := by
    refine Set.disjoint_left.mpr fun v hi hl => ?_
    have zero := hi.2
    have one := hl.2
    omega
  have total : B.ncard = I.ncard + L.ncard := Set.ncard_union_eq iso_leaf
  have leaves := Set.ncard_le_ncard onlyLeaves
  change 2 * I.ncard + L.ncard ≤ 2 * S.ncard - 2
  omega

/-- The degree-two fractional-factor inequalities have two units of slack
when the deleted set is nonempty. -/
theorem fractional_two_factor_slack [Fintype V] {G : SimpleGraph V}
    (m : IsOrderMinimalCounterexample G) (S T : Finset V)
    (nonempty : S.Nonempty) (dis : Disjoint S T) :
    2 ≤ (2 : ℤ) * S.card +
      ∑ v ∈ T, ((G.neighborSet v ∩ (↑S : Set V)ᶜ).ncard : ℤ) - 2 * T.card := by
  classical
  let A : Set V := S
  let d (v : V) := (G.neighborSet v ∩ Aᶜ).ncard
  let I := {v ∈ Aᶜ | d v = 0}
  let L := {v ∈ Aᶜ | d v = 1}
  obtain ⟨s,hs⟩ := nonempty
  have del := low_degrees_after_deletion m A ⟨s,hs⟩
  change 2 * I.ncard + L.ncard ≤ 2 * A.ncard - 2 at del
  have size : A.ncard = S.card := Set.ncard_coe_finset S
  rw [size] at del
  have pos : 0 < S.card := Finset.card_pos.mpr ⟨s,hs⟩
  have slack : (2 : ℤ) * I.ncard + L.ncard + 2 ≤ 2 * S.card := by omega
  have outside (v : V) (hv : v ∈ T) : v ∈ Aᶜ :=
    fun hs => Finset.disjoint_left.mp dis hs hv
  have perVertex (v : V) (hv : v ∈ T) :
      (2 : ℤ) ≤ d v + ((if v ∈ I then 2 else 0) + (if v ∈ L then 1 else 0) : ℤ) := by
    by_cases zero : d v = 0
    · have hi : v ∈ I := ⟨outside v hv,zero⟩
      simp only [if_pos hi]
      split_ifs <;> omega
    · by_cases one : d v = 1
      · have hl : v ∈ L := ⟨outside v hv,one⟩
        simp only [if_pos hl]
        split_ifs <;> omega
      · have two : 2 ≤ d v := by omega
        split_ifs <;> omega
  have sumI : (∑ v ∈ T, if v ∈ I then (2 : ℤ) else 0) ≤ 2 * (I.ncard : ℤ) := by
    have sub : T.filter (fun v => v ∈ I) ⊆ I.toFinset :=
      fun v hv => Set.mem_toFinset.mpr (Finset.mem_filter.mp hv).2
    have cap := Finset.card_le_card sub
    rw [← Set.ncard_eq_toFinset_card'] at cap
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul]
    omega
  have sumL : (∑ v ∈ T, if v ∈ L then (1 : ℤ) else 0) ≤ (L.ncard : ℤ) := by
    have sub : T.filter (fun v => v ∈ L) ⊆ L.toFinset :=
      fun v hv => Set.mem_toFinset.mpr (Finset.mem_filter.mp hv).2
    have cap := Finset.card_le_card sub
    rw [← Set.ncard_eq_toFinset_card'] at cap
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast cap
  have sum := Finset.sum_le_sum perVertex
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at sum
  change 2 ≤ (2 : ℤ) * S.card + (∑ v ∈ T, (d v : ℤ)) - 2 * T.card
  omega

/-- The fractional-factor inequalities persist under a total change of
at most two in the degree targets. -/
theorem fractional_factor_inequality_of_small_perturbation [Fintype V]
    {G : SimpleGraph V} (m : IsOrderMinimalCounterexample G) (f : V → ℤ)
    (cap : ∀ v, f v ≤ (G.neighborSet v).ncard)
    (changeBound : (∑ v, |f v - 2|) ≤ 2) (S T : Finset V) (dis : Disjoint S T) :
    0 ≤ (∑ v ∈ S, f v) +
      (∑ v ∈ T, (((G.neighborSet v ∩ (↑S : Set V)ᶜ).ncard : ℤ) - f v)) := by
  classical
  by_cases empty : S = ∅
  · subst S
    simp only [Finset.sum_empty, zero_add, Finset.coe_empty, Set.compl_empty, Set.inter_univ]
    exact Finset.sum_nonneg fun v _ => sub_nonneg.mpr (cap v)
  have base := fractional_two_factor_slack m S T (Finset.nonempty_iff_ne_empty.mpr empty) dis
  have left : (∑ v ∈ S, (2 - f v)) ≤ ∑ v ∈ S, |f v - 2| :=
    Finset.sum_le_sum fun v _ => by
      calc
        2 - f v = -(f v - 2) := by ring
        _ ≤ |f v - 2| := neg_le_abs _
  have right : (∑ v ∈ T, (f v - 2)) ≤ ∑ v ∈ T, |f v - 2| :=
    Finset.sum_le_sum fun v _ => le_abs_self _
  have union : (∑ v ∈ S ∪ T, |f v - 2|) ≤ ∑ v, |f v - 2| :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun v _ _ => abs_nonneg _)
  rw [Finset.sum_union dis] at union
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at left right ⊢
  omega

/-- Section 6.17: changing the degree targets by a total of at most two
preserves the existence of a half-integral fractional factor. -/
theorem half_integral_factor_of_small_perturbation [Fintype V]
    {G : SimpleGraph V} (m : IsOrderMinimalCounterexample G) (f : V → ℕ)
    (cap : ∀ v, f v ≤ (G.neighborSet v).ncard)
    (changeBound : (∑ v, |(f v : ℤ) - 2|) ≤ 2) :
    ∃ w : V → V → ℚ, (∀ u v, w u v = w v u) ∧
      (∀ u v, ¬ G.Adj u v → w u v = 0) ∧
      (∀ u v, w u v = 0 ∨ w u v = 1/2 ∨ w u v = 1) ∧
      (∀ v, ∑ u, w v u = f v) := by
  apply exists_half_integral_factor G f
  intro S T dis
  have cap' (v : V) : (f v : ℤ) ≤ (G.neighborSet v).ncard := by
    exact_mod_cast cap v
  have h := fractional_factor_inequality_of_small_perturbation m (fun v => (f v : ℤ))
    cap' changeBound S T dis
  simp only [Finset.sum_sub_distrib, ← Nat.cast_sum] at h
  exact_mod_cast (show (↑(∑ v ∈ T, f v) : ℤ) ≤ ↑(∑ v ∈ S, f v) +
    ↑(∑ v ∈ T, (G.neighborSet v ∩ (↑S : Set V)ᶜ).ncard) by omega)

/-- The perturbed degree targets from §6.17 admit a half-integral factor
whose half-weight edges form disjoint simple odd cycles of the original graph. -/
theorem half_integral_factor_with_odd_cycles_of_small_perturbation [Fintype V]
    {G : SimpleGraph V} (m : IsOrderMinimalCounterexample G) (f : V → ℕ)
    (cap : ∀ v, f v ≤ (G.neighborSet v).ncard)
    (changeBound : (∑ v, |(f v : ℤ) - 2|) ≤ 2) :
    ∃ w : V → V → ℚ, (∀ u v, w u v = w v u) ∧
      (∀ u v, ¬ G.Adj u v → w u v = 0) ∧
      (∀ u v, w u v = 0 ∨ w u v = 1/2 ∨ w u v = 1) ∧
      (∀ v, ∑ u, w v u = f v) ∧
      ∃ (n : ℕ) (base : Fin n → V) (C : (i : Fin n) → G.Walk (base i) (base i)),
        (∀ i, (C i).IsCycle ∧ Odd (C i).length) ∧
        (∀ i j, i ≠ j → (C i).support.Disjoint (C j).support) ∧
        (∀ u v, w u v = 1/2 ↔ ∃ i, s(u,v) ∈ (C i).edges) :=
  half_integral_factor_odd_cycle_normal_form G f
    (half_integral_factor_of_small_perturbation m f cap changeBound)

/-- The half-weight cycles for the perturbed targets in §6.17 can be
chosen with no original edge between different cycles. -/
theorem half_integral_factor_with_separated_odd_cycles_of_small_perturbation [Fintype V]
    {G : SimpleGraph V} (m : IsOrderMinimalCounterexample G) (f : V → ℕ)
    (cap : ∀ v, f v ≤ (G.neighborSet v).ncard)
    (changeBound : (∑ v, |(f v : ℤ) - 2|) ≤ 2) :
    ∃ w : V → V → ℚ, (∀ u v, w u v = w v u) ∧
      (∀ u v, ¬ G.Adj u v → w u v = 0) ∧
      (∀ u v, w u v = 0 ∨ w u v = 1/2 ∨ w u v = 1) ∧
      (∀ v, ∑ u, w v u = f v) ∧
      ∃ (n : ℕ) (base : Fin n → V) (C : (i : Fin n) → G.Walk (base i) (base i)),
        (∀ i, (C i).IsCycle ∧ Odd (C i).length) ∧
        (∀ i j, i ≠ j → (C i).support.Disjoint (C j).support) ∧
        (∀ u v, w u v = 1/2 ↔ ∃ i, s(u,v) ∈ (C i).edges) ∧
        (∀ i j, i ≠ j → ∀ u ∈ (C i).support, ∀ v ∈ (C j).support, ¬ G.Adj u v) :=
  half_integral_factor_separated_odd_cycles G f
    (half_integral_factor_of_small_perturbation m f cap changeBound)

/-- A half-integral fractional two-factor of the original graph. -/
theorem half_integral_two_factor [Fintype V] {G : SimpleGraph V}
    (m : IsOrderMinimalCounterexample G) :
    ∃ w : V → V → ℚ, (∀ u v, w u v = w v u) ∧
      (∀ u v, ¬ G.Adj u v → w u v = 0) ∧
      (∀ u v, w u v = 0 ∨ w u v = 1/2 ∨ w u v = 1) ∧
      (∀ v, ∑ u, w v u = 2) := by
  exact half_integral_factor_of_small_perturbation m (fun _ => 2)
    (fun v => (by decide : 2 ≤ 3).trans (m.2.2.1 v)) (by simp)

/-- After deleting any one vertex, the actual induced graph has a
half-integral fractional two-factor. -/
theorem half_integral_two_factor_after_vertex_deletion [Fintype V]
    {G : SimpleGraph V} (m : IsOrderMinimalCounterexample G) (x : V) :
    let U : Set V := ({x} : Set V)ᶜ
    let H := G.induce U
    ∃ w : U → U → ℚ, (∀ u v, w u v = w v u) ∧
      (∀ u v, ¬ H.Adj u v → w u v = 0) ∧
      (∀ u v, w u v = 0 ∨ w u v = 1/2 ∨ w u v = 1) ∧
      (∀ v, ∑ u, w v u = 2) := by
  classical
  intro U H
  let f (v : V) : ℕ := if v = x then 0 else 2
  have cap (v : V) : f v ≤ (G.neighborSet v).ncard := by
    have d := m.2.2.1 v
    change 3 ≤ (G.neighborSet v).ncard at d
    unfold f
    split_ifs <;> omega
  have loss : (∑ v, |(f v : ℤ) - 2|) ≤ 2 := by
    have term (v : V) : |(f v : ℤ) - 2| = if v = x then 2 else 0 := by
      by_cases h : v = x <;> norm_num [f,h]
    simp [term]
  obtain ⟨w,symm,off,values,degree⟩ := half_integral_factor_of_small_perturbation m f cap loss
  have nonneg (v u : V) : 0 ≤ w v u := by
    rcases values v u with h|h|h <;> rw [h] <;> norm_num
  have zero (v : V) : w v x = 0 := by
    have d : ∑ u, w x u = 0 := by simpa [f] using degree x
    have le : w x v ≤ ∑ u, w x u :=
      Finset.single_le_sum (f := w x) (fun u _ => nonneg x u) (Finset.mem_univ v)
    rw [d] at le
    exact (symm v x).trans (le_antisymm le (nonneg x v))
  refine ⟨fun u v => w u.val v.val,fun u v => symm _ _,fun u v h => off _ _ h,
    fun u v => values _ _,?_⟩
  intro v
  have other : (∑ u : {y : V // ¬ y ∈ U}, w v.val u.val) = 0 := by
    apply Finset.sum_eq_zero
    intro u _
    have e : u.val = x := by simpa [U] using u.property
    rw [e,zero]
  have total := Fintype.sum_subtype_add_sum_subtype (fun u : V => u ∈ U) (w v.val)
  rw [other,add_zero,degree] at total
  have ne : v.val ≠ x := v.property
  simpa [f,ne] using total

/-- In a minimal counterexample either integral weight can be prescribed on
any given edge of a half-integral fractional two-factor. -/
theorem half_integral_two_factor_with_edge_weight [Fintype V]
    {G : SimpleGraph V} (m : IsOrderMinimalCounterexample G) {a b : V}
    (edge : G.Adj a b) (k : ℕ) (hk : k ≤ 1) :
    ∃ w : V → V → ℚ, (∀ u v, w u v = w v u) ∧
      (∀ u v, ¬ G.Adj u v → w u v = 0) ∧
      (∀ u v, w u v = 0 ∨ w u v = 1/2 ∨ w u v = 1) ∧
      (∀ v, ∑ u, w v u = 2) ∧ w a b = k := by
  classical
  let H := G.deleteEdges {s(a,b)}
  let r (v : V) : ℕ := if v = a ∨ v = b then 1 else 0
  let dose (v : V) := if k = 0 then 0 else r v
  let err (v : V) := if k = 0 then r v else 0
  let f (v : V) := 2 - dose v
  have rCap (v : V) : r v ≤ 1 := by unfold r; split_ifs <;> decide
  have split (v : V) : dose v + err v = r v := by by_cases h : k = 0 <;> simp [dose,err,h]
  have target (v : V) : f v + dose v = 2 := by
    have h := rCap v
    have h' := split v
    change 2 - dose v + dose v = 2
    omega
  have loss (P : Set V) (v : V) :
      (G.neighborSet v ∩ P).ncard ≤ (H.neighborSet v ∩ P).ncard + r v := by
    have drop (N : Set V) (u : V) : N.ncard ≤ (N \ {u}).ncard + 1 := by
      by_cases h : u ∈ N
      · exact (Set.ncard_diff_singleton_add_one h).symm.le
      · rw [Set.diff_singleton_eq_self h]; omega
    by_cases va : v = a
    · subst v
      have eq : H.neighborSet a ∩ P = (G.neighborSet a ∩ P) \ {b} := by
        ext u
        simp [H,edge.ne, and_comm, and_left_comm]
      simpa [eq,r] using drop (G.neighborSet a ∩ P) b
    · by_cases vb : v = b
      · subst v
        have eq : H.neighborSet b ∩ P = (G.neighborSet b ∩ P) \ {a} := by
          ext u
          simp [H,va, and_comm, and_left_comm]
        simpa [eq,r] using drop (G.neighborSet b ∩ P) a
      · have eq : H.neighborSet v = G.neighborSet v := by
          ext u
          simp [H,va,vb]
        simp [eq,r,va,vb]
  have totalR : (∑ v, r v) = 2 := by
    have eq (v : V) :
        r v = (if v = a then 1 else 0) + (if v = b then 1 else 0) := by
      by_cases va : v = a
      · subst v; simp [r,edge.ne]
      · simp [r,va]
    simp [eq,Finset.sum_add_distrib]
  have criterion (S T : Finset V) (dis : Disjoint S T) :
      (∑ v ∈ T, f v) ≤ (∑ v ∈ S, f v) +
        ∑ v ∈ T, (H.neighborSet v ∩ (↑S : Set V)ᶜ).ncard := by
    by_cases empty : S = ∅
    · subst S
      simp only [Finset.sum_empty,zero_add,Finset.coe_empty,Set.compl_empty,Set.inter_univ]
      apply Finset.sum_le_sum
      intro v _
      have d := m.2.2.1 v
      change 3 ≤ (G.neighborSet v).ncard at d
      have h := loss Set.univ v
      simp only [Set.inter_univ] at h
      have := rCap v
      have := target v
      omega
    have base := fractional_two_factor_slack m S T (Finset.nonempty_iff_ne_empty.mpr empty) dis
    have pay : ((∑ v ∈ S, dose v) + ∑ v ∈ T, err v) ≤ 2 := by
      have hS : (∑ v ∈ S, dose v) ≤ ∑ v ∈ S, r v :=
        Finset.sum_le_sum fun v _ => by have := split v; omega
      have hT : (∑ v ∈ T, err v) ≤ ∑ v ∈ T, r v :=
        Finset.sum_le_sum fun v _ => by have := split v; omega
      have total := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ (S ∪ T)) (f := r) (fun _ _ _ => Nat.zero_le _)
      rw [Finset.sum_union dis,totalR] at total
      omega
    have left : (∑ v ∈ S, f v) + (∑ v ∈ S, dose v) = 2 * S.card := by
      rw [← Finset.sum_add_distrib]
      simp [target, Nat.mul_comm]
    have right : (∑ v ∈ T, (G.neighborSet v ∩ (↑S : Set V)ᶜ).ncard) + (∑ v ∈ T, f v) ≤
        (∑ v ∈ T, (H.neighborSet v ∩ (↑S : Set V)ᶜ).ncard) + 2 * T.card +
          (∑ v ∈ T, err v) := by
      have h := Finset.sum_le_sum (s := T) (f := fun v =>
        (G.neighborSet v ∩ (↑S : Set V)ᶜ).ncard + f v) (g := fun v =>
        (H.neighborSet v ∩ (↑S : Set V)ᶜ).ncard + 2 + err v) (fun v _ => by
        have := loss (↑S : Set V)ᶜ v
        have := target v
        have := split v
        dsimp only
        omega)
      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h
      change _ ≤ (∑ v ∈ T, (H.neighborSet v ∩ (↑S : Set V)ᶜ).ncard) +
        T.card * 2 + (∑ v ∈ T, err v) at h
      rwa [Nat.mul_comm T.card 2] at h
    rw [← Nat.cast_sum] at base
    omega
  obtain ⟨w,symm,off,values,degree⟩ := exists_half_integral_factor H f criterion
  let contribution (u v : V) : ℚ := if s(u,v) = s(a,b) then k else 0
  have missing (u v : V) (h : s(u,v) = s(a,b)) : w u v = 0 := off u v (by simp [H,h])
  refine ⟨fun u v => w u v + contribution u v,?_,?_,?_,?_,?_⟩
  · intro u v
    change w u v + contribution u v = w v u + contribution v u
    rw [symm u v]
    have h : s(u,v) = s(v,u) := Sym2.eq_swap
    simp only [contribution,h]
  · intro u v no
    have notH : ¬ H.Adj u v := fun h => no (deleteEdges_adj.mp h).1
    have ne : s(u,v) ≠ s(a,b) := fun h => by
      have member : s(a,b) ∈ G.edgeSet := edge
      exact no (show s(u,v) ∈ G.edgeSet from h.symm ▸ member)
    have c : contribution u v = 0 := if_neg ne
    simp only [off u v notH,c,zero_add]
  · intro u v
    change w u v + contribution u v = 0 ∨ w u v + contribution u v = 1/2 ∨
      w u v + contribution u v = 1
    by_cases h : s(u,v) = s(a,b)
    · have c : contribution u v = k := if_pos h
      rw [missing u v h,c]
      interval_cases k <;> norm_num
    · have c : contribution u v = 0 := if_neg h
      simpa only [c,add_zero] using values u v
  · intro v
    have h : (∑ u, contribution v u) = (dose v : ℚ) := by
      have casesK : k = 0 ∨ k = 1 := by omega
      rcases casesK with k₀|k₁
      · simp [contribution,dose,k₀]
      · by_cases va : v = a
        · subst v
          simp [contribution,dose,k₁,r,edge.ne]
        · by_cases vb : v = b
          · subst v
            simp [contribution,dose,k₁,r,va]
          · simp [contribution,dose,k₁,va,vb,r]
    rw [Finset.sum_add_distrib,degree,h,← Nat.cast_add,target]
    norm_num
  · simp [contribution,missing a b rfl]

/-- The ordinary fractional two-factor can be chosen strictly between zero
and one on every edge at once. -/
theorem strict_fractional_two_factor [Fintype V] {G : SimpleGraph V}
    (m : IsOrderMinimalCounterexample G) :
    ∃ w : V → V → ℚ, (∀ u v, w u v = w v u) ∧
      (∀ u v, ¬ G.Adj u v → w u v = 0) ∧
      (∀ u v, G.Adj u v → 0 < w u v ∧ w u v < 1) ∧
      (∀ v, ∑ u, w v u = 2) := by
  classical
  let E := {p : V × V // G.Adj p.1 p.2}
  have witnesses (e : E) (k : Fin 2) := half_integral_two_factor_with_edge_weight m e.property
    k.val (by omega)
  choose w symm off values degree prescribed using witnesses
  let A := E × Fin 2
  let avg (u v : V) := (∑ e : A, w e.1 e.2 u v) / (Fintype.card A : ℚ)
  have range (e : A) (u v : V) : 0 ≤ w e.1 e.2 u v ∧ w e.1 e.2 u v ≤ 1 := by
    rcases values e.1 e.2 u v with h|h|h <;> rw [h] <;> norm_num
  have cardPos : 0 < (Fintype.card A : ℚ) := by
    obtain ⟨v⟩ := m.1
    have d : 3 ≤ (G.neighborSet v).ncard := m.2.2.1 v
    obtain ⟨u,hu⟩ := (Set.ncard_pos (s := G.neighborSet v)).mp (by omega)
    haveI : Nonempty A := ⟨⟨⟨(v,u),hu⟩,0⟩⟩
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card A)
  refine ⟨avg,?_,?_,?_,?_⟩
  · intro u v
    unfold avg
    apply congrArg (fun q : ℚ => q / (Fintype.card A : ℚ))
    exact Finset.sum_congr rfl (fun e _ => symm e.1 e.2 u v)
  · intro u v h
    simp [avg, fun e : A => off e.1 e.2 u v h]
  · intro u v h
    let e : E := ⟨(u,v),h⟩
    let lo : A := (e,0)
    let hi : A := (e,1)
    have low : w lo.1 lo.2 u v = 0 := prescribed e 0
    have high : w hi.1 hi.2 u v = 1 := prescribed e 1
    have pos : 0 < ∑ z : A, w z.1 z.2 u v := by
      have le := Finset.single_le_sum (f := fun z : A => w z.1 z.2 u v)
        (fun z _ => (range z u v).1) (Finset.mem_univ hi)
      linarith
    have lt : (∑ z : A, w z.1 z.2 u v) < (Fintype.card A : ℚ) := by
      calc
        _ < ∑ _z : A, (1 : ℚ) := Finset.sum_lt_sum
          (fun z _ => (range z u v).2) ⟨lo,Finset.mem_univ _,by rw [low]; norm_num⟩
        _ = _ := by simp
    exact ⟨div_pos pos cardPos, (div_lt_one cardPos).mpr lt⟩
  · intro v
    change (∑ u, (∑ e : A, w e.1 e.2 v u) / (Fintype.card A : ℚ)) = 2
    rw [← Finset.sum_div, Finset.sum_comm]
    simp only [degree, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [ne_of_gt cardPos]

end Erdos64.ShortCycleReductions
