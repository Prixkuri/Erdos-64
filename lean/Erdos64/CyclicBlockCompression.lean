import Erdos64.Stage
import Mathlib.FieldTheory.Finite.Basic

namespace Erdos64.CyclicBlockCompression

/-- The number of copies in the first reduction of §6.12. All crossing
lengths lie strictly between two consecutive powers of two. -/
theorem exists_copy_count_between_powers {a b : ℕ}
    (ha : 2 ≤ a) (hab : a ≤ b) (hb : b < 2 * a) :
    ∃ k ≥ 2, ∃ copies, 3 ≤ copies ∧ copies ≤ 9 * b ∧
      2 ^ k < copies * a ∧ copies * b < 2 ^ (k + 1) := by
  have hprod : 4 ≤ a * b := calc
    4 = 2 * 2 := rfl
    _ ≤ a * b := Nat.mul_le_mul ha (ha.trans hab)
  obtain ⟨k, hk, hlo, hhi⟩ := exists_pow_two_in_interval
    (L := 4 * (a * b)) (U := 8 * (a * b) - 2) (by omega) (by omega)
  let p := (2 : ℕ) ^ k
  change 4 * (a * b) ≤ p at hlo
  change p ≤ 8 * (a * b) - 2 at hhi
  let copies := p / a + 1
  have hd := Nat.div_mul_le_self p a
  have hr := Nat.mod_add_div p a
  have hmod := Nat.mod_lt p (by omega : 0 < a)
  have hcopy : copies * a = a * (p / a) + a := by dsimp [copies]; ring
  have hcopy_lo : p < copies * a := by omega
  have hcopy_hi : copies * a ≤ p + a := by rw [Nat.mul_comm] at hd; omega
  refine ⟨k, hk, copies, ?_, ?_, hcopy_lo, ?_⟩
  · by_contra! h
    have hle := Nat.mul_le_mul_right a (show copies ≤ 2 by omega)
    have hab' := Nat.mul_le_mul_left a (show 2 ≤ b by omega)
    omega
  · refine Nat.le_of_mul_le_mul_right (c := a) ?_ (by omega)
    calc
      copies * a ≤ p + a := hcopy_hi
      _ ≤ 9 * b * a := by
        have hle := Nat.mul_le_mul_right a (show 1 ≤ b by omega)
        rw [show 9 * b * a = 9 * (a * b) by ring]
        simp only [one_mul, Nat.mul_comm b] at hle
        omega
  · rw [pow_succ]
    change copies * b < p * 2
    apply Nat.lt_of_mul_lt_mul_left (a := a)
    calc
      a * (copies * b) = copies * a * b := by ring
      _ ≤ (p + a) * b := Nat.mul_le_mul_right b hcopy_hi
      _ < a * (p * 2) := by
        have hh := Nat.mul_le_mul_left p (show b + 1 ≤ 2 * a by omega)
        rw [Nat.mul_add, mul_one, ← Nat.mul_assoc, Nat.mul_comm p 2] at hh
        rw [Nat.add_mul, show a * (p * 2) = 2 * p * a by ring]
        omega

/-- The shorter scale in §6.12. The odd part of the weight supplies an
Euler period, and both scales are divisible by its power-of-two part. -/
theorem exists_congruent_power {d T j : ℕ} (hd : 0 < d) (hlarge : d ≤ T)
    (hT : 1 < T) (hj : T ≤ 2 ^ j) :
    ∃ i ≤ j, T ≤ 2 ^ i ∧ 2 ^ i ≤ 2 ^ d * T ∧
      (2 ^ i ≡ 2 ^ j [MOD d]) := by
  obtain ⟨a, b, hb, hd_eq⟩ := Nat.exists_eq_two_pow_mul_odd hd.ne'
  have hb_pos : 0 < b := by
    rw [hd_eq] at hd
    exact Nat.pos_of_mul_pos_left hd
  let k := Nat.clog 2 T
  have hklo : T ≤ 2 ^ k := Nat.le_pow_clog (by decide) T
  have hkj : k ≤ j := (Nat.clog_le_iff_le_pow (by decide)).2 hj
  have hka : a ≤ k := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).1
    calc
      2 ^ a ≤ d := by rw [hd_eq]; exact Nat.le_mul_of_pos_right _ hb_pos
      _ ≤ 2 ^ k := hlarge.trans hklo
  let p := b.totient
  let r := (j - k) % p
  have hp : 0 < p := Nat.totient_pos.2 hb_pos
  have hrd : r < d := (Nat.mod_lt _ hp).trans_le
    ((Nat.totient_le _).trans (by rw [hd_eq]; exact Nat.le_mul_of_pos_left _ (by positivity)))
  have hkr : k + r ≤ j := by
    have := Nat.mod_le (j - k) p
    dsimp [r]
    omega
  have hkhi : 2 ^ k ≤ 2 * T := by
    have h := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hT
    have hkpos : 0 < k := Nat.lt_clog_iff_pow_lt (by decide) |>.2 (by simpa using hT)
    change 2 ^ (k - 1) < T at h
    rw [show k = (k - 1) + 1 by omega, pow_succ]
    omega
  refine ⟨k + r, hkr, hklo.trans (Nat.pow_le_pow_right (by decide) (by omega)), ?_, ?_⟩
  · calc
      2 ^ (k + r) = 2 ^ r * 2 ^ k := by rw [pow_add, mul_comm]
      _ ≤ 2 ^ r * (2 * T) := Nat.mul_le_mul_left _ hkhi
      _ = 2 ^ (r + 1) * T := by rw [pow_succ, mul_assoc]
      _ ≤ 2 ^ d * T := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hrd)
  · rw [hd_eq]
    apply (Nat.modEq_and_modEq_iff_modEq_mul (hb.coprime_two_left.pow_left _)).1
    constructor
    · exact (Nat.modEq_zero_iff_dvd.2 (Nat.pow_dvd_pow 2 (by omega))).trans
        (Nat.modEq_zero_iff_dvd.2 (Nat.pow_dvd_pow 2 (hka.trans hkj))).symm
    · have he : j = k + r + p * ((j - k) / p) := by
        have := Nat.mod_add_div (j - k) p
        dsimp [r]
        omega
      conv_rhs => rw [he, pow_add, pow_mul]
      simpa using ((Nat.ModEq.pow_totient hb.coprime_two_left).pow ((j - k) / p)).symm.mul_left
        (2 ^ (k + r))

/-- Choose how many blocks of weight `d` to keep after the other retained blocks
have been chosen. The shorter sum preserves the offset from a dyadic scale. -/
theorem exists_retained_block_count {d T j C L Lbase blocks : ℕ}
    (hd : 0 < d) (hT : 1 < T) (hsize : Lbase + 3 * d + C < T)
    (hoffset₁ : L < 2 ^ j + C) (hoffset₂ : 2 ^ j < L + C)
    (hcongr : L ≡ Lbase [MOD d]) (hshort : 2 ^ d * T < 2 ^ j)
    (hcapacity : 2 ^ d * T + C ≤ d * blocks) :
    ∃ i < j, ∃ kept ≤ blocks, 3 < kept ∧ T ≤ 2 ^ i ∧
      Lbase + d * kept < L ∧ 2 ^ i + L = 2 ^ j + (Lbase + d * kept) := by
  have hTp : T ≤ 2 ^ d * T := le_mul_of_one_le_left' (by exact Nat.one_le_pow _ _ (by decide))
  obtain ⟨i, _, hiT, hiCap, hiCongr⟩ := exists_congruent_power hd
    (by omega : d ≤ T) hT (hTp.trans hshort.le)
  have hij : i < j := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hiCap.trans_lt hshort)
  let newL := 2 ^ i + L - 2 ^ j
  have hshift : 2 ^ i + L = 2 ^ j + newL := by dsimp [newL]; omega
  have hbase : Lbase ≤ newL := by omega
  have hmod : newL ≡ Lbase [MOD d] := by
    apply Nat.ModEq.add_left_cancel' (2 ^ j)
    rw [← hshift]
    exact hiCongr.add hcongr
  have hdvd : d ∣ newL - Lbase := Nat.modEq_zero_iff_dvd.mp
    (by simpa using Nat.ModEq.sub hbase (le_refl _) hmod (Nat.ModEq.refl _))
  obtain ⟨kept, hkept⟩ := hdvd
  have hnew : newL = Lbase + d * kept := by omega
  refine ⟨i, hij, kept, ?_, ?_, hiT, ?_, ?_⟩
  · exact Nat.le_of_mul_le_mul_left (by omega) hd
  · by_contra! h
    have := Nat.mul_le_mul_left d h
    omega
  · have := hiCap.trans_lt hshort
    omega
  · omega

/-- The numerical bound of §6.12 provides enough blocks for the shorter scale.
`Lbase` counts the shortest contributions already retained outside the chosen
weight group. -/
theorem exists_retained_block_count_of_large_order {n M d j L Lbase blocks : ℕ}
    (hM : 3 ≤ M) (hd : 0 < d) (hdM : 2 * d ≤ M)
    (hn : 2 ^ (M / 2 + 8) * M ^ 5 < n) (hnL : 2 * n ≤ M * L)
    (hgroup : L ≤ M * (d * blocks + 3 * (M * (M + 1))))
    (hbase : Lbase ≤ 5 * M ^ 3) (hcongr : L ≡ Lbase [MOD d])
    (hoffset₁ : L < 2 ^ j + M * (M + 1)) (hoffset₂ : 2 ^ j < L + M * (M + 1)) :
    ∃ i < j, ∃ kept ≤ blocks, 3 < kept ∧ 16 * M ^ 3 ≤ 2 ^ i ∧
      Lbase + d * kept < L ∧ 2 ^ i + L = 2 ^ j + (Lbase + d * kept) := by
  let C := M * (M + 1)
  let T := 16 * M ^ 3
  let B := 2 ^ d * T
  have hMpos : 0 < M := by omega
  have hM2 : M ≤ M ^ 2 := by simpa using Nat.pow_le_pow_right hMpos (show 1 ≤ 2 by decide)
  have hM3 : M ^ 2 ≤ M ^ 3 := Nat.pow_le_pow_right hMpos (by decide)
  have hC : C ≤ 2 * M ^ 3 := calc
    C ≤ M * (2 * M) := Nat.mul_le_mul_left M (by omega)
    _ = 2 * M ^ 2 := by ring
    _ ≤ 2 * M ^ 3 := by omega
  have hT : 1 < T := by dsimp [T]; omega
  have hTB : T ≤ B := le_mul_of_one_le_left' (Nat.one_le_pow _ _ (by decide))
  have hCB : 4 * C ≤ B := by dsimp [T] at hTB; omega
  have hbn : 2 * B * M ^ 2 < n := calc
    2 * B * M ^ 2 = 2 ^ (d + 5) * M ^ 5 := by
      simp only [B, T, pow_add]
      ring
    _ ≤ 2 ^ (M / 2 + 8) * M ^ 5 := Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) (by omega))
    _ < n := hn
  have hshort : B < 2 ^ j := by
    by_contra! h
    have hL : L ≤ 2 * B * M := by
      have h' := Nat.le_mul_of_pos_right (2 * B) hMpos
      change L < 2 ^ j + C at hoffset₁
      omega
    have h := Nat.mul_le_mul_left M hL
    rw [show M * (2 * B * M) = 2 * B * M ^ 2 by ring] at h
    omega
  have hcapacity : B + C ≤ d * blocks := by
    by_contra! h
    have hL : L ≤ M * (2 * B) :=
      hgroup.trans (Nat.mul_le_mul_left _ (by omega))
    have h := Nat.mul_le_mul_left M hL
    rw [show M * (M * (2 * B)) = 2 * B * M ^ 2 by ring] at h
    omega
  have hsize : Lbase + 3 * d + C < T := by dsimp [T]; omega
  exact exists_retained_block_count hd hT hsize
    hoffset₁ hoffset₂ hcongr hshort hcapacity

/-- The compressed interval can contain only the two consecutive dyadic scales. -/
theorem power_in_compressed_interval {C E L k j : ℕ}
    (hscale : 5 * C < 2 ^ k) (hlo : L < 2 ^ k + C) (hhi : 2 ^ k < L + C)
    (hE : E < 3 * C) (hx : L ≤ 2 ^ j) (hy : 2 ^ j ≤ 2 * L + E) :
    j = k ∨ j = k + 1 := by
  by_cases hsmall : j < k
  · have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show j + 1 ≤ k by omega)
    rw [pow_succ] at h
    omega
  by_cases hbig : k + 1 < j
  · have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show k + 2 ≤ j by omega)
    simp only [pow_succ] at h
    omega
  omega

/-- Reinsert omitted blocks at their shortest or longest lengths when every
omitted block has longest contribution twice its shortest contribution. -/
theorem restored_power_length {C E L₀ L k j t : ℕ}
    (hscale : 5 * C < 2 ^ k) (hlo : L₀ < 2 ^ k + C) (hhi : 2 ^ k < L₀ + C)
    (hE : E < 3 * C) (hx : L₀ ≤ 2 ^ t) (hy : 2 ^ t ≤ 2 * L₀ + E)
    (hL : L₀ ≤ L) (hshift : 2 ^ k + L = 2 ^ j + L₀) :
    2 ^ t + (L - L₀) = 2 ^ j ∨ 2 ^ t + 2 * (L - L₀) = 2 ^ (j + 1) := by
  rcases power_in_compressed_interval hscale hlo hhi hE hx hy with rfl | rfl
  · exact Or.inl (by omega)
  · exact Or.inr (by simp only [pow_succ]; omega)

end Erdos64.CyclicBlockCompression
