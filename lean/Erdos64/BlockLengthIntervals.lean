import Erdos64.ShortCycleReductions
import Erdos64.CyclicBlockCompression

namespace Erdos64.CyclicBlockCompression

open scoped BigOperators

variable {ι : Type*} [DecidableEq ι]

/-- One contribution is chosen independently from the spectrum of each block. -/
def sumset (D : ι → Set ℕ) (s : Finset ι) : Set ℕ :=
  {n | ∃ f : ι → ℕ, (∀ i ∈ s, f i ∈ D i) ∧ ∑ i ∈ s, f i = n}

private theorem add_mem_sumset {D : ι → Set ℕ} {s : Finset ι} {i : ι} {a n : ℕ}
    (hi : i ∉ s) (ha : a ∈ D i) (hn : n ∈ sumset D s) : a + n ∈ sumset D (insert i s) := by
  obtain ⟨f, hf, hsum⟩ := hn
  refine ⟨fun j => if j = i then a else f j, ?_, ?_⟩
  · intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · simpa using ha
    · have hne : j ≠ i := fun h => hi (h ▸ hj)
      simp [hne, hf j hj]
  · rw [Finset.sum_insert hi]
    simp only [if_true]
    congr 1
    rw [← hsum]
    exact Finset.sum_congr rfl fun j hj => if_neg (show j ≠ i from fun h => hi (h ▸ hj))

private theorem uniform_gaps {D : ι → Set ℕ} (s : Finset ι) (d : ℕ)
    (h : ∀ i ∈ s, ∃ x ∈ D i, x + d ∈ D i) :
    ∃ u, ∀ k ≤ s.card, u + d * k ∈ sumset D s := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, fun k hk => ?_⟩
    have hk' : k = 0 := by simpa using hk
    subst k
    exact ⟨fun _ => 0, by simp, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨u, hu⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    obtain ⟨x, hx, hxd⟩ := h i (Finset.mem_insert_self i s)
    refine ⟨x + u, fun k hk => ?_⟩
    rw [Finset.card_insert_of_notMem hi] at hk
    by_cases hks : k ≤ s.card
    · simpa [Nat.add_assoc] using add_mem_sumset hi hx (hu k hks)
    · have he : k = s.card + 1 := by omega
      rw [he, Nat.mul_succ, show x + u + (d * s.card + d) = (x + d) + (u + d * s.card) by omega]
      exact add_mem_sumset hi hxd (hu _ le_rfl)

private theorem exists_seed_interval {D : ι → Set ℕ} {s : Finset ι} {M : ℕ}
    (hcard : 2 * M + 1 ≤ s.card)
    (hnear : ∀ i ∈ s, ∃ x ∈ D i, x + 1 ∈ D i ∨ x + 2 ∈ D i)
    (hodd : ∀ i ∈ s, ∃ x d, x ∈ D i ∧ x + d ∈ D i ∧ Odd d ∧ d ≤ M) :
    ∃ t ⊆ s, t.card ≤ M + 1 ∧ ∃ u, Set.Icc u (u + M) ⊆ sumset D t := by
  classical
  let ones := s.filter (fun i => ∃ x ∈ D i, x + 1 ∈ D i)
  by_cases hones : M ≤ ones.card
  · obtain ⟨t, ht, hc⟩ := Finset.exists_subset_card_eq hones
    obtain ⟨u, hu⟩ := uniform_gaps t 1 (fun i hi => (Finset.mem_filter.mp (ht hi)).2)
    refine ⟨t, ht.trans (Finset.filter_subset _ _), by omega, u, ?_⟩
    rintro z ⟨hlo, hhi⟩
    convert hu (z - u) (by omega) using 1
    omega
  · let twos := s \ ones
    have htc : M ≤ twos.card := by
      have hs : ones ⊆ s := Finset.filter_subset _ _
      have hd := Finset.card_sdiff_add_card_eq_card hs
      change twos.card + ones.card = s.card at hd
      omega
    obtain ⟨t, ht, hc⟩ := Finset.exists_subset_card_eq htc
    have hts : t ⊆ s := ht.trans Finset.sdiff_subset
    have hex : (s \ t).Nonempty := by
      apply Finset.sdiff_nonempty.mpr
      intro hs
      have hh := Finset.card_le_card hs
      omega
    obtain ⟨i, hi⟩ := hex
    obtain ⟨his, hit⟩ := Finset.mem_sdiff.mp hi
    obtain ⟨x, d, hx, hxd, hd, hdM⟩ := hodd i his
    obtain ⟨u, hu⟩ := uniform_gaps t 2 (fun j hj => by
      have hno := (Finset.mem_sdiff.mp (ht hj)).2
      obtain ⟨y, hy, hy'⟩ := hnear j (hts hj)
      exact ⟨y, hy, hy'.resolve_left (fun h => hno (Finset.mem_filter.mpr ⟨hts hj, y, hy, h⟩))⟩)
    refine ⟨insert i t, Finset.insert_subset his hts, by simp [hit, hc], x + u + d, ?_⟩
    rintro z ⟨hlo, hhi⟩
    let v := z - (x + u)
    have hv : z = x + u + v := by dsimp [v]; omega
    have hvlo : d ≤ v := by omega
    have hvhi : v ≤ 2 * M := by omega
    obtain ⟨q, hq⟩ := hd
    by_cases he : v % 2 = 0
    · have hsum := add_mem_sumset hit hx (hu (v / 2) (by omega))
      convert hsum using 1
      omega
    · have hsum := add_mem_sumset hit hxd (hu ((v - d) / 2) (by omega))
      convert hsum using 1
      omega

private theorem extend_interval {D : ι → Set ℕ} {t : Finset ι} {M l u : ℕ}
    (a b : ι → ℕ) (hwidth : l + M ≤ u) (hseed : Set.Icc l u ⊆ sumset D t)
    (s : Finset ι) (hdis : Disjoint s t)
    (hends : ∀ i ∈ s, a i ∈ D i ∧ b i ∈ D i ∧ a i ≤ b i ∧ b i ≤ a i + M) :
    Set.Icc (l + ∑ i ∈ s, a i) (u + ∑ i ∈ s, b i) ⊆ sumset D (s ∪ t) := by
  induction s using Finset.induction_on with
  | empty => simpa using hseed
  | @insert i s hi ih =>
    have hst : Disjoint s t := hdis.mono_left (Finset.subset_insert _ _)
    have hit : i ∉ t := fun h => Finset.disjoint_left.mp hdis (Finset.mem_insert_self i s) h
    have hiu : i ∉ s ∪ t := by simp [hi, hit]
    have hs := ih hst (fun j hj => hends j (Finset.mem_insert_of_mem hj))
    obtain ⟨ha, hb, hab, hgap⟩ := hends i (Finset.mem_insert_self i s)
    have hsum : (∑ i ∈ s, a i) ≤ ∑ i ∈ s, b i :=
      Finset.sum_le_sum fun j hj => (hends j (Finset.mem_insert_of_mem hj)).2.2.1
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.insert_union]
    intro z hz
    have hz' : z ∈ Set.Icc ((l + ∑ i ∈ s, a i) + a i) ((u + ∑ i ∈ s, b i) + b i) := by
      obtain ⟨hlo, hhi⟩ := hz
      exact ⟨by omega, by omega⟩
    rcases Erdos64.ShortCycleReductions.interval_add_endpoints (by omega) hz' with h | h
    · obtain ⟨hlo, hhi⟩ := h
      have hn := add_mem_sumset hiu ha (hs (a := z - a i) ⟨by omega, by omega⟩)
      simpa [Nat.add_sub_of_le (show a i ≤ z by omega)] using hn
    · obtain ⟨hlo, hhi⟩ := h
      have hn := add_mem_sumset hiu hb (hs (a := z - b i) ⟨by omega, by omega⟩)
      simpa [Nat.add_sub_of_le (show b i ≤ z by omega)] using hn

/-- The sumset contains every integer between the total of the minima plus
`M(M+1)` and the total of the maxima minus the same margin (§6.12). -/
theorem sumset_interval {D : ι → Set ℕ} {s : Finset ι} {M : ℕ}
    (a b : ι → ℕ) (hcard : 2 * M + 1 ≤ s.card)
    (hends : ∀ i ∈ s, a i ∈ D i ∧ b i ∈ D i)
    (hbound : ∀ i ∈ s, ∀ x ∈ D i, a i ≤ x ∧ x ≤ b i ∧ x ≤ M)
    (hnear : ∀ i ∈ s, ∃ x ∈ D i, x + 1 ∈ D i ∨ x + 2 ∈ D i)
    (hodd : ∀ i ∈ s, ∃ x d, x ∈ D i ∧ x + d ∈ D i ∧ Odd d) :
    Set.Icc ((∑ i ∈ s, a i) + M * (M + 1))
      ((∑ i ∈ s, b i) - M * (M + 1)) ⊆ sumset D s := by
  have hodd' : ∀ i ∈ s, ∃ x d, x ∈ D i ∧ x + d ∈ D i ∧ Odd d ∧ d ≤ M := by
    intro i hi
    obtain ⟨x, d, hx, hxd, hd⟩ := hodd i hi
    have h := (hbound i hi _ hxd).2.2
    exact ⟨x, d, hx, hxd, hd, by omega⟩
  obtain ⟨t, ht, hc, l, hl⟩ := exists_seed_interval hcard hnear hodd'
  have hcap : (∑ i ∈ t, b i) ≤ M * (M + 1) := calc
    (∑ i ∈ t, b i) ≤ ∑ _i ∈ t, M :=
      Finset.sum_le_sum fun i hi => (hbound i (ht hi) _ (hends i (ht hi)).2).2.2
    _ ≤ M * (M + 1) := by simpa [Nat.mul_comm] using Nat.mul_le_mul_left M hc
  have hu : l + M ≤ ∑ i ∈ t, b i := by
    obtain ⟨f, hf, hsum⟩ := hl (show l + M ∈ Set.Icc l (l + M) by exact ⟨by omega, le_rfl⟩)
    rw [← hsum]
    exact Finset.sum_le_sum fun i hi => (hbound i (ht hi) _ (hf i hi)).2.1
  have hdis : Disjoint (s \ t) t := Finset.disjoint_sdiff.symm
  have hext := extend_interval a b (le_refl (l + M)) hl (s \ t) hdis (fun i hi => by
    have his := (Finset.mem_sdiff.mp hi).1
    obtain ⟨ha,hb⟩ := hends i his
    have h := hbound i his _ hb
    exact ⟨ha, hb, h.1, by omega⟩)
  rw [Finset.sdiff_union_of_subset ht] at hext
  have hsa := Finset.sum_sdiff (f := a) ht
  have hsb := Finset.sum_sdiff (f := b) ht
  intro z hz
  obtain ⟨hzl, hzu⟩ := hz
  apply hext
  constructor
  · omega
  · omega

/-- In the absence of dyadic lengths in the filled interval, its lower
endpoint is within one margin of the power immediately below it. -/
theorem dyadic_offset_of_avoided_interval {L U C : ℕ}
    (hL : 3 ≤ L + C) (hU : 2 * L ≤ U) (hC : 0 < C)
    (havoid : ∀ k ≥ 2, 2 ^ k ∉ Set.Icc (L + C) (U - C)) :
    U - 2 * L < 3 * C ∧ ∃ j, L < 2 ^ j + C ∧ 2 ^ j < L + C := by
  refine ⟨Erdos64.ShortCycleReductions.cyclic_blocks_excess_lt hC hL havoid, ?_⟩
  let k := Nat.clog 2 (L + C)
  have hk : L + C ≤ 2 ^ k := Nat.le_pow_clog (by decide) _
  have hk₂ : 2 ≤ k := by
    by_contra! h
    have hu := Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ 1 by omega)
    norm_num at hu
    omega
  let j := k - 1
  have hpow : 2 ^ k = 2 * 2 ^ j := by
    have he : k = j + 1 := by dsimp [j]; omega
    conv_lhs => rw [he, pow_succ, mul_comm]
  have hj : 2 ^ j < L + C := Nat.pow_pred_clog_lt_self (by decide) (by omega)
  have hgt : U - C < 2 ^ k := by
    by_contra! h
    exact havoid k hk₂ ⟨hk, h⟩
  exact ⟨j, by omega, hj⟩

omit [DecidableEq ι] in
/-- Strictly unbalanced blocks can be counted using their positive excess. -/
theorem card_unbalanced_le_excess (s : Finset ι) (a b : ι → ℕ)
    (h : ∀ i ∈ s, 2 * a i ≤ b i) :
    (s.filter fun i => 2 * a i < b i).card ≤ (∑ i ∈ s, b i) - 2 * ∑ i ∈ s, a i := by
  have hsplit : ∑ i ∈ s, (b i - 2 * a i) = (∑ i ∈ s, b i) - 2 * ∑ i ∈ s, a i := by
    rw [Finset.sum_tsub_distrib s h, Finset.mul_sum]
  rw [← hsplit]
  calc
    _ = ∑ _i ∈ s.filter (fun i => 2 * a i < b i), 1 := by simp
    _ ≤ ∑ i ∈ s.filter (fun i => 2 * a i < b i), (b i - 2 * a i) :=
      Finset.sum_le_sum fun i hi => by have := (Finset.mem_filter.mp hi).2; omega
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

omit [DecidableEq ι] in
private theorem sum_weight_classes (s : Finset ι) (a : ι → ℕ) {M : ℕ}
    (h : ∀ i ∈ s, 1 ≤ a i ∧ a i ≤ M) :
    (∑ i ∈ s, a i) = ∑ d ∈ Finset.Icc 1 M, d * (s.filter fun i => a i = d).card := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := a)
    (fun i hi => Finset.mem_Icc.mpr (h i hi)) a]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.sum_const_nat (fun i hi => (Finset.mem_filter.mp hi).2), Nat.mul_comm]

private theorem retain_fewer_per_weight (a : ι → ℕ) (s : Finset ι) {d : ℕ} (hd : 0 < d) :
    ∃ t ⊆ s, (∑ i ∈ s, a i) ≡ (∑ i ∈ t, a i) [MOD d] ∧
      ∀ w, (t.filter fun i => a i = w).card < d := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hall : ∀ w, (s.filter fun i => a i = w).card < d
    · exact ⟨s, subset_rfl, Nat.ModEq.refl _, hall⟩
    · push_neg at hall
      obtain ⟨w, hw⟩ := hall
      obtain ⟨r, hr, hc⟩ := Finset.exists_subset_card_eq hw
      have hrs : r ⊆ s := hr.trans (Finset.filter_subset _ _)
      have hrne := Finset.card_pos.mp (hc ▸ hd)
      obtain ⟨t, ht, he, hclasses⟩ := ih (s \ r) (Finset.sdiff_ssubset hrs hrne)
      refine ⟨t, ht.trans Finset.sdiff_subset, ?_, hclasses⟩
      have hsum := Finset.sum_sdiff (f := a) hrs
      have hrw := Finset.sum_const_nat (s := r) (f := a)
        (fun i hi => (Finset.mem_filter.mp (hr hi)).2)
      rw [hc] at hrw
      rw [← hsum, hrw]
      have hkeep : (∑ i ∈ s \ r, a i) + d * w ≡ (∑ i ∈ s \ r, a i) [MOD d] := by
        simp [Nat.ModEq]
      exact hkeep.trans he

/-- Choose a largest balanced weight class and a congruent base outside it.
The base retains every strictly unbalanced block. -/
theorem exists_compression_base (s : Finset ι) (a b : ι → ℕ) {M C : ℕ}
    (hM : 3 ≤ M) (hC : C = M * (M + 1))
    (h : ∀ i ∈ s, 2 ≤ a i ∧ 2 * a i ≤ b i ∧ b i ≤ M)
    (hexcess : (∑ i ∈ s, b i) - 2 * ∑ i ∈ s, a i < 3 * C)
    (hlarge : 3 * C * M < ∑ i ∈ s, a i) :
    ∃ (d : ℕ) (group base : Finset ι), 0 < d ∧ 2 * d ≤ M ∧ group ⊆ s ∧ base ⊆ s ∧
      Disjoint base group ∧ (∀ i ∈ group, a i = d ∧ b i = 2 * a i) ∧
      (∀ i ∈ s, 2 * a i < b i → i ∈ base) ∧
      (∑ i ∈ s, a i) ≤ M * (d * group.card + 3 * C) ∧
      (∑ i ∈ base, a i) ≤ 5 * M ^ 3 ∧
      ((∑ i ∈ s, a i) ≡ (∑ i ∈ base, a i) [MOD d]) := by
  classical
  let bad := s.filter fun i => 2 * a i < b i
  let good := s \ bad
  have hbsub : bad ⊆ s := Finset.filter_subset _ _
  have hgsub : good ⊆ s := Finset.sdiff_subset
  have hbal (i : ι) (hi : i ∈ good) : b i = 2 * a i := by
    have ⟨his, hin⟩ := Finset.mem_sdiff.mp hi
    have hle := (h i his).2.1
    by_contra! hne
    exact hin (Finset.mem_filter.mpr ⟨his, by omega⟩)
  have hab (i : ι) (hi : i ∈ s) : 1 ≤ a i ∧ a i ≤ M := by
    obtain ⟨ha, hab, hb⟩ := h i hi
    omega
  have hbadcard : bad.card ≤ 3 * C :=
    (card_unbalanced_le_excess s a b (fun i hi => (h i hi).2.1)).trans hexcess.le
  have hbad : (∑ i ∈ bad, a i) ≤ 3 * C * M := calc
    _ ≤ ∑ _i ∈ bad, M := Finset.sum_le_sum fun i hi => (hab i (hbsub hi)).2
    _ ≤ _ := by simpa [Nat.mul_comm] using Nat.mul_le_mul_right M hbadcard
  have htotal := Finset.sum_sdiff (f := a) hbsub
  change (∑ i ∈ good, a i) + (∑ i ∈ bad, a i) = ∑ i ∈ s, a i at htotal
  have hgne : good.Nonempty := by
    by_contra! hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.sum_empty, zero_add] at htotal
    omega
  let weight (w : ℕ) := w * (good.filter fun i => a i = w).card
  obtain ⟨d, hdi, hmax⟩ := Finset.exists_max_image (good.image a) weight (hgne.image a)
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hdi
  have hd : 0 < a i := (hab i (hgsub hi)).1
  have hdM : 2 * a i ≤ M := (h i (hgsub hi)).2.1.trans (h i (hgsub hi)).2.2
  let group := good.filter fun j => a j = a i
  have hgroup : group ⊆ good := Finset.filter_subset _ _
  have hweights := sum_weight_classes good a (fun j hj => hab j (hgsub hj))
  have hgood : (∑ j ∈ good, a j) ≤ M * (a i * group.card) := by
    rw [hweights]
    calc
      _ ≤ ∑ _w ∈ Finset.Icc 1 M, (a i * group.card) := by
        apply Finset.sum_le_sum
        intro w _
        change weight w ≤ weight (a i)
        by_cases hw : w ∈ good.image a
        · exact hmax w hw
        · have he : (good.filter fun j => a j = w) = ∅ := by
            apply Finset.eq_empty_iff_forall_notMem.mpr
            intro j hj
            exact hw (Finset.mem_image.mpr ⟨j, (Finset.mem_filter.mp hj).1, (Finset.mem_filter.mp hj).2⟩)
          simp [weight, he]
      _ = _ := by simp [Nat.card_Icc]
  obtain ⟨t, ht, hmod, hlt⟩ := retain_fewer_per_weight a (good \ group) hd
  have htg : t ⊆ good := ht.trans Finset.sdiff_subset
  have htw := sum_weight_classes t a (fun j hj => hab j (hgsub (htg hj)))
  have htbound : (∑ j ∈ t, a j) ≤ M ^ 3 := by
    rw [htw]
    calc
      _ ≤ ∑ _w ∈ Finset.Icc 1 M, M * M := by
        apply Finset.sum_le_sum
        intro w hw
        exact Nat.mul_le_mul (Finset.mem_Icc.mp hw).2 ((hlt w).le.trans (by omega))
      _ = _ := by simp [Nat.card_Icc, pow_succ, Nat.mul_assoc]
  have hbadT : Disjoint bad t := Finset.disjoint_sdiff.mono_right htg
  have hbdg : Disjoint bad group := Finset.disjoint_sdiff.mono_right hgroup
  have htdg : Disjoint t group := Finset.disjoint_sdiff.symm.mono_left ht
  refine ⟨a i, group, bad ∪ t, hd, hdM, hgroup.trans hgsub,
    Finset.union_subset hbsub (htg.trans hgsub), Finset.disjoint_union_left.mpr ⟨hbdg, htdg⟩,
    fun j hj => ⟨(Finset.mem_filter.mp hj).2, hbal j (hgroup hj)⟩,
    fun j hj hj' => Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj, hj'⟩), ?_, ?_, ?_⟩
  · rw [Nat.mul_add, Nat.mul_comm M (3 * C)]
    omega
  · rw [Finset.sum_union hbadT]
    have hcap : 3 * C * M ≤ 4 * M ^ 3 := calc
      _ = (3 * (M + 1)) * (M * M) := by rw [hC]; ring
      _ ≤ (4 * M) * (M * M) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
    omega
  · have hdiff := Finset.sum_sdiff (f := a) hgroup
    have hgrp := Finset.sum_const_nat (s := group) (f := a)
      (fun j hj => (Finset.mem_filter.mp hj).2)
    have hzero : (∑ j ∈ group, a j) ≡ 0 [MOD a i] := by
      rw [hgrp, Nat.modEq_zero_iff_dvd]
      exact dvd_mul_left _ _
    rw [← htotal, ← hdiff, Finset.sum_union hbadT, Nat.add_comm (∑ j ∈ bad, a j)]
    simpa [Nat.add_assoc] using (hmod.add hzero).add_right (∑ j ∈ bad, a j)

private theorem restore_sumset {D : ι → Set ℕ} {s t : Finset ι} {l : ℕ}
    (ht : t ⊆ s) (hl : l ∈ sumset D t) (a : ι → ℕ)
    (ha : ∀ i ∈ s \ t, a i ∈ D i) : l + (∑ i ∈ s \ t, a i) ∈ sumset D s := by
  obtain ⟨f, hf, hsum⟩ := hl
  let g (i : ι) := if i ∈ t then f i else a i
  refine ⟨g, ?_, ?_⟩
  · intro i hi
    by_cases hit : i ∈ t
    · simpa [g, hit] using hf i hit
    · simpa [g, hit] using ha i (Finset.mem_sdiff.mpr ⟨hi, hit⟩)
  · have hgt : (∑ i ∈ t, g i) = l := by
      rw [← hsum]
      exact Finset.sum_congr rfl fun i hi => if_pos hi
    have hga : (∑ i ∈ s \ t, g i) = ∑ i ∈ s \ t, a i :=
      Finset.sum_congr rfl fun i hi => if_neg (Finset.mem_sdiff.mp hi).2
    rw [← Finset.sum_sdiff (f := g) ht, hgt, hga, Nat.add_comm]

/-- The numerical and sumset part of §6.12. Proper retained families with
at least three blocks model the smaller graphs obtained by rejoining blocks. -/
theorem order_bound_of_compressible_sumset {D : ι → Set ℕ} {s : Finset ι} {n M : ℕ}
    (a b : ι → ℕ) (hM : 3 ≤ M) (hn : n ≤ M * s.card)
    (hends : ∀ i ∈ s, a i ∈ D i ∧ b i ∈ D i)
    (hbound : ∀ i ∈ s, ∀ x ∈ D i, a i ≤ x ∧ x ≤ b i ∧ x ≤ M)
    (hbal : ∀ i ∈ s, 2 ≤ a i ∧ 2 * a i ≤ b i)
    (hnear : ∀ i ∈ s, ∃ x ∈ D i, x + 1 ∈ D i ∨ x + 2 ∈ D i)
    (hodd : ∀ i ∈ s, ∃ x d, x ∈ D i ∧ x + d ∈ D i ∧ Odd d)
    (havoid : ∀ j ≥ 2, 2 ^ j ∉ sumset D s)
    (hcompress : ∀ t ⊂ s, 3 ≤ t.card → ∃ j ≥ 2, 2 ^ j ∈ sumset D t) :
    n ≤ 2 ^ (M / 2 + 8) * M ^ 5 := by
  by_contra! hbig
  let C := M * (M + 1)
  let L := ∑ i ∈ s, a i
  let U := ∑ i ∈ s, b i
  have hL : 2 * s.card ≤ L := by
    simpa [L, Nat.mul_comm] using Finset.sum_le_sum (fun i hi => (hbal i hi).1)
  have hU : 2 * L ≤ U := by
    dsimp only [L, U]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => (hbal i hi).2
  have hscale : 4 * M ^ 4 < n := calc
    _ < 2 ^ (M / 2 + 8) * M ^ 5 := by
      have hp : 8 ≤ 2 ^ (M / 2 + 8) := by
        simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ M / 2 + 8 by omega)
      have hm : M ^ 4 ≤ M ^ 5 := Nat.pow_le_pow_right (by omega : 0 < M) (by decide)
      have h4 : 0 < M ^ 4 := by positivity
      have h8 := Nat.mul_le_mul hp hm
      omega
    _ < _ := hbig
  have hcard : 2 * M + 1 ≤ s.card := by
    by_contra! hlo
    have h := Nat.mul_le_mul_left M (show s.card ≤ 2 * M by omega)
    have hpow : M ^ 2 ≤ M ^ 4 := Nat.pow_le_pow_right (by omega : 0 < M) (by decide)
    rw [show M * (2 * M) = 2 * M ^ 2 by ring] at h
    omega
  have hlarge : 3 * C * M < L := by
    have hcap : M * (3 * C * M) ≤ 4 * M ^ 4 := calc
      _ = (3 * (M + 1)) * M ^ 3 := by dsimp [C]; ring
      _ ≤ (4 * M) * M ^ 3 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
    have hcap' := hcap.trans_lt hscale
    exact Nat.lt_of_mul_lt_mul_left (hcap'.trans_le (hn.trans (Nat.mul_le_mul_left M (by omega))))
  have hfill := sumset_interval a b hcard hends hbound hnear hodd
  have hiavoid : ∀ j ≥ 2, 2 ^ j ∉ Set.Icc (L + C) (U - C) :=
    fun j hj h => havoid j hj (hfill h)
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨hE, j, hjlo, hjhi⟩ := dyadic_offset_of_avoided_interval (by omega) hU hC hiavoid
  obtain ⟨d, group, base, hd, hdM, hg, hbase, hdis, hgroup, hbad, hweight, hbcap, hbmod⟩ :=
    exists_compression_base s a b hM rfl
      (fun i hi => ⟨(hbal i hi).1, (hbal i hi).2, (hbound i hi _ (hends i hi).2).2.2⟩) hE hlarge
  have hnL : 2 * n ≤ M * L := calc
    _ ≤ 2 * (M * s.card) := Nat.mul_le_mul_left 2 hn
    _ = M * (2 * s.card) := by ring
    _ ≤ _ := Nat.mul_le_mul_left M hL
  obtain ⟨k, hkj, kept, hkept, hkept₃, hklo, hshort, hshift⟩ :=
    exists_retained_block_count_of_large_order hM hd hdM hbig hnL hweight hbcap hbmod hjlo hjhi
  obtain ⟨keep, hkeep, hkc⟩ := Finset.exists_subset_card_eq hkept
  let t := base ∪ keep
  have ht : t ⊆ s := Finset.union_subset hbase (hkeep.trans hg)
  let L₀ := ∑ i ∈ t, a i
  have hlo : L₀ = (∑ i ∈ base, a i) + d * kept := by
    dsimp only [L₀, t]
    rw [Finset.sum_union (hdis.mono_right hkeep),
      Finset.sum_const_nat (fun i hi => (hgroup i (hkeep hi)).1), hkc, Nat.mul_comm kept d]
  have hproper : t ⊂ s := Finset.ssubset_iff_subset_ne.mpr ⟨ht, by
    intro he
    have hh : L₀ = L := by simp [L₀, L, he]
    omega⟩
  have hcardt : 3 ≤ t.card := by
    have hc := Finset.card_le_card (Finset.subset_union_right (s₁ := base) (s₂ := keep))
    change keep.card ≤ t.card at hc
    omega
  obtain ⟨e, he, hcycle⟩ := hcompress t hproper hcardt
  have homit (i : ι) (hi : i ∈ s \ t) : b i = 2 * a i := by
    obtain ⟨his, hit⟩ := Finset.mem_sdiff.mp hi
    have hle := (hbal i his).2
    by_contra! hh
    exact hit (Finset.mem_union_left _ (hbad i his (by omega)))
  have ha := Finset.sum_sdiff (f := a) ht
  change (∑ i ∈ s \ t, a i) + L₀ = L at ha
  have hb := Finset.sum_sdiff (f := b) ht
  change (∑ i ∈ s \ t, b i) + (∑ i ∈ t, b i) = U at hb
  have hab : (∑ i ∈ s \ t, b i) = 2 * (∑ i ∈ s \ t, a i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl homit
  have hlen : L₀ ≤ 2 ^ e ∧ 2 ^ e ≤ 2 * L₀ + (U - 2 * L) := by
    obtain ⟨f, hf, hsum⟩ := hcycle
    have hlow := Finset.sum_le_sum fun i hi => (hbound i (ht hi) _ (hf i hi)).1
    have hupp := Finset.sum_le_sum fun i hi => (hbound i (ht hi) _ (hf i hi)).2.1
    rw [hsum] at hlow hupp
    exact ⟨hlow, by omega⟩
  have hkc₀ : 5 * C < 2 ^ k := by
    have hc : C ≤ 2 * M ^ 3 := calc
      _ ≤ M * (2 * M) := Nat.mul_le_mul_left M (by omega)
      _ = 2 * M ^ 2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by omega : 0 < M) (by decide))
    have hp : 0 < M ^ 3 := by positivity
    omega
  have hj₂ : 2 ≤ j := by
    have hk₂ : 2 ≤ k := by
      by_contra! hk
      have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ 1 by omega)
      norm_num at hpow
      omega
    omega
  rcases restored_power_length hkc₀ (by omega : L₀ < 2 ^ k + C) (by omega : 2 ^ k < L₀ + C)
      hE hlen.1 hlen.2 (by omega : L₀ ≤ L) (by omega : 2 ^ k + L = 2 ^ j + L₀) with h | h
  · apply havoid j hj₂
    have hh := restore_sumset ht hcycle a (fun i hi => (hends i (Finset.mem_sdiff.mp hi).1).1)
    convert hh using 1
    omega
  · apply havoid (j + 1) (by omega)
    have hh := restore_sumset ht hcycle b (fun i hi => (hends i (Finset.mem_sdiff.mp hi).1).2)
    convert hh using 1
    omega

omit [DecidableEq ι] in
private theorem balanced_of_repeat {D : ι → Set ℕ} {s : Finset ι} {n M : ℕ}
    (a b : ι → ℕ) (h9 : 9 * M ^ 2 < n)
    (hends : ∀ i ∈ s, a i ∈ D i ∧ b i ∈ D i ∧ 2 ≤ a i)
    (hbound : ∀ i ∈ s, ∀ x ∈ D i, a i ≤ x ∧ x ≤ b i ∧ x ≤ M)
    (hrepeat : ∀ i ∈ s, ∀ h ≥ 3, h * M < n → ∃ j ≥ 2, h * a i ≤ 2 ^ j ∧ 2 ^ j ≤ h * b i) :
    ∀ i ∈ s, 2 ≤ a i ∧ 2 * a i ≤ b i := by
  intro i hi
  obtain ⟨_, hb, hmin⟩ := hends i hi
  refine ⟨hmin, ?_⟩
  by_contra! h
  obtain ⟨k, _, c, hc, hcb, hlow, hhi⟩ :=
    exists_copy_count_between_powers hmin (hbound i hi _ hb).1 h
  have hcn : c * M < n := calc
    _ ≤ (9 * b i) * M := Nat.mul_le_mul_right M hcb
    _ ≤ (9 * M) * M := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hbound i hi _ hb).2.2)
    _ = 9 * M ^ 2 := by ring
    _ < _ := h9
  obtain ⟨j, _, hjlo, hjhi⟩ := hrepeat i hi c hc hcn
  by_cases hj : j ≤ k
  · have := Nat.pow_le_pow_right (by decide : 0 < 2) hj
    omega
  · have := Nat.pow_le_pow_right (by decide : 0 < 2) (show k + 1 ≤ j by omega)
    omega

/-- Applying the repeated-block and retained-block reductions yields the
order bound of §6.12 for their endpoint spectra. -/
theorem order_bound_of_cyclic_sumset {D : ι → Set ℕ} {s : Finset ι} {n M : ℕ}
    (a b : ι → ℕ) (hn : n ≤ M * s.card)
    (hends : ∀ i ∈ s, a i ∈ D i ∧ b i ∈ D i ∧ 2 ≤ a i)
    (hbound : ∀ i ∈ s, ∀ x ∈ D i, a i ≤ x ∧ x ≤ b i ∧ x ≤ M)
    (hnear : ∀ i ∈ s, ∃ x ∈ D i, x + 1 ∈ D i ∨ x + 2 ∈ D i)
    (hodd : ∀ i ∈ s, ∃ x d, x ∈ D i ∧ x + d ∈ D i ∧ Odd d)
    (havoid : ∀ j ≥ 2, 2 ^ j ∉ sumset D s)
    (hrepeat : ∀ i ∈ s, ∀ h ≥ 3, h * M < n → ∃ j ≥ 2, h * a i ≤ 2 ^ j ∧ 2 ^ j ≤ h * b i)
    (hcompress : ∀ t ⊂ s, 3 ≤ t.card → ∃ j ≥ 2, 2 ^ j ∈ sumset D t) :
    n ≤ 2 ^ (M / 2 + 8) * M ^ 5 := by
  by_contra! hbig
  have hs : s.Nonempty := by
    by_contra! h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty, Nat.mul_zero] at hn
    omega
  obtain ⟨i, hi⟩ := hs
  obtain ⟨x, hx, hx'⟩ := hnear i hi
  have hxmin : 2 ≤ x := (hends i hi).2.2.trans (hbound i hi x hx).1
  have hM : 3 ≤ M := by
    rcases hx' with h | h <;> have := (hbound i hi _ h).2.2 <;> omega
  have h9 : 9 * M ^ 2 < n := by
    have hp : 9 ≤ 2 ^ (M / 2 + 8) := by
      have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ M / 2 + 8 by omega)
      norm_num at h
      omega
    exact (Nat.mul_le_mul hp (Nat.pow_le_pow_right (by omega : 0 < M) (by decide))).trans_lt hbig
  have hbal := balanced_of_repeat a b h9 hends hbound hrepeat
  exact hbig.not_ge (order_bound_of_compressible_sumset a b hM hn
    (fun i hi => ⟨(hends i hi).1, (hends i hi).2.1⟩) hbound hbal hnear hodd havoid hcompress)

/-- The shorter argument of §6.12 bounds the count of strictly unbalanced
blocks under the smaller threshold `9 M²`. -/
theorem fewer_unbalanced_of_cyclic_sumset {D : ι → Set ℕ} {s : Finset ι} {n M : ℕ}
    (a b : ι → ℕ) (hn : n ≤ M * s.card) (hbig : 9 * M ^ 2 < n)
    (hends : ∀ i ∈ s, a i ∈ D i ∧ b i ∈ D i ∧ 2 ≤ a i)
    (hbound : ∀ i ∈ s, ∀ x ∈ D i, a i ≤ x ∧ x ≤ b i ∧ x ≤ M)
    (hnear : ∀ i ∈ s, ∃ x ∈ D i, x + 1 ∈ D i ∨ x + 2 ∈ D i)
    (hodd : ∀ i ∈ s, ∃ x d, x ∈ D i ∧ x + d ∈ D i ∧ Odd d)
    (havoid : ∀ j ≥ 2, 2 ^ j ∉ sumset D s)
    (hrepeat : ∀ i ∈ s, ∀ h ≥ 3, h * M < n → ∃ j ≥ 2, h * a i ≤ 2 ^ j ∧ 2 ^ j ≤ h * b i) :
    (∀ i ∈ s, 2 * a i ≤ b i) ∧ (s.filter fun i => 2 * a i < b i).card < 3 * (M * (M + 1)) := by
  have hM : 0 < M := by by_contra! h; simp [show M = 0 by omega] at hn hbig; omega
  have hcard : 2 * M + 1 ≤ s.card := by
    by_contra! h
    have hn' := Nat.mul_le_mul_left M (show s.card ≤ 2 * M by omega)
    rw [show M * (2 * M) = 2 * M ^ 2 by ring] at hn'
    omega
  have hbal := balanced_of_repeat a b hbig hends hbound hrepeat
  have hmin : 2 * s.card ≤ ∑ i ∈ s, a i := by
    simpa [Nat.mul_comm] using Finset.sum_le_sum (fun i hi => (hbal i hi).1)
  have hfill := sumset_interval a b hcard
    (fun i hi => ⟨(hends i hi).1, (hends i hi).2.1⟩) hbound hnear hodd
  have hexcess := Erdos64.ShortCycleReductions.cyclic_blocks_excess_lt
    (C := M * (M + 1)) (by positivity) (by omega) (fun k hk hz => havoid k hk (hfill hz))
  have hstrict := (card_unbalanced_le_excess s a b (fun i hi => (hbal i hi).2)).trans_lt hexcess
  exact ⟨fun i hi => (hbal i hi).2, hstrict⟩

/-- If every block's maximum differs from twice its minimum, the shorter
argument already bounds the order by `3 M²(M+1)`. -/
theorem order_bound_of_ne_twice {D : ι → Set ℕ} {s : Finset ι} {n M : ℕ}
    (a b : ι → ℕ) (hn : n ≤ M * s.card)
    (hends : ∀ i ∈ s, a i ∈ D i ∧ b i ∈ D i ∧ 2 ≤ a i)
    (hbound : ∀ i ∈ s, ∀ x ∈ D i, a i ≤ x ∧ x ≤ b i ∧ x ≤ M)
    (hnear : ∀ i ∈ s, ∃ x ∈ D i, x + 1 ∈ D i ∨ x + 2 ∈ D i)
    (hodd : ∀ i ∈ s, ∃ x d, x ∈ D i ∧ x + d ∈ D i ∧ Odd d)
    (havoid : ∀ j ≥ 2, 2 ^ j ∉ sumset D s)
    (hrepeat : ∀ i ∈ s, ∀ h ≥ 3, h * M < n → ∃ j ≥ 2, h * a i ≤ 2 ^ j ∧ 2 ^ j ≤ h * b i)
    (hne : ∀ i ∈ s, b i ≠ 2 * a i) : n ≤ 3 * M ^ 2 * (M + 1) := by
  by_contra! hbig
  have hs : s.Nonempty := by
    by_contra! h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty, Nat.mul_zero] at hn
    omega
  obtain ⟨i, hi⟩ := hs
  have hM : 2 ≤ M := (hends i hi).2.2.trans (hbound i hi _ (hends i hi).1).2.2
  have h9 : 9 * M ^ 2 < n := calc
    _ = 9 * M ^ 2 := rfl
    _ ≤ (3 * (M + 1)) * M ^ 2 := Nat.mul_le_mul_right _ (by omega)
    _ = 3 * M ^ 2 * (M + 1) := by ring
    _ < _ := hbig
  obtain ⟨hbal, hcount⟩ :=
    fewer_unbalanced_of_cyclic_sumset a b hn h9 hends hbound hnear hodd havoid hrepeat
  rw [Finset.filter_eq_self.mpr (fun i hi => lt_of_le_of_ne (hbal i hi) (hne i hi).symm)] at hcount
  have hmul := Nat.mul_le_mul_left M hcount.le
  rw [show M * (3 * (M * (M + 1))) = 3 * M ^ 2 * (M + 1) by ring] at hmul
  omega

end Erdos64.CyclicBlockCompression
