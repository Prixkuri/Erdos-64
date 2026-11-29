import Erdos64.GraphReduction
import Erdos64.SpectralGrowth
import Erdos64.ProjectedTrace
import Erdos64.FiberGirth

namespace Erdos64.HighEvenGirth

open SimpleGraph Erdos64.Nonbacktracking Erdos64.FiberCollision

variable {V W : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable [Fintype W] [DecidableEq W] {J : SimpleGraph W}

/-- A collision-free part of the trace argument. This conclusion requires
only graph data and integer inequalities, including for a many-to-one projection. -/
theorem hasCycleLength_of_short_cubic_projection [Nonempty V] (φ : G →g J)
    (hφ : ∀ v, Set.InjOn φ (G.neighborSet v)) (hc : ∀ v, G.degree v = 3)
    {r : ℕ} (hr : 2 ≤ r) (hg : r < J.girth) (hn : 3 * Fintype.card V < 2 ^ r) :
    HasCycleLength J (2*r) := by
  classical
  let x := Classical.choice (inferInstance : Nonempty V)
  obtain ⟨y, hy⟩ := (G.degree_pos_iff_exists_adj x).mp (by rw [hc]; decide)
  letI : Nonempty G.Dart := ⟨⟨(x,y),hy⟩⟩
  have hρ : ENNReal.ofReal 2 ≤ spectralRadius ℂ (matrix G (R := ℂ)) := by
    have h := SpectralGrowth.uniform_growth G (fun v => (hc v) ▸ (by decide : 2 ≤ 3))
    have hnum : (Fintype.card G.Dart : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simpa [hc, hnum, mul_div_cancel_left₀, Real.exp_log] using h
  have hzero := badCount_eq_zero_of_half_lt_girth φ hφ (2*r) (by omega)
  apply hasCycleLength_of_spectral_count φ (rate := 2) (by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]) hρ
    (fun v => (hc v).le) ⟨r, by omega⟩ (by omega)
  have hpow : (Real.sqrt 2) ^ (2*r) = (2 : ℝ)^r := by
    rw [pow_mul, Real.sq_sqrt (by norm_num)]
  rw [hzero, Nat.cast_zero, zero_add, hpow, two_mul, pow_add]
  exact mul_lt_mul_of_pos_right (by exact_mod_cast hn) (by positivity)

/-- Vertex splitting removes an upper degree bound. For every nonempty
finite graph of minimum degree three, each length 2r satisfying these two
integer tests occurs as a simple cycle in that very graph. -/
theorem hasCycleLength_of_edge_count_and_girth [Nonempty V] (hmin : ∀ v, 3 ≤ G.degree v)
    {r : ℕ} (hr : 2 ≤ r) (hg : r < G.girth) (hm : 6 * G.edgeFinset.card < 2 ^ r) :
    HasCycleLength G (2*r) := by
  classical
  letI : Nonempty (SplitVertex G) :=
    ⟨⟨Classical.choice (inferInstance : Nonempty V), 0⟩⟩
  have hc (a : SplitVertex G) : (splitGraph G).degree a = 3 := by
    rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
    exact split_neighbor_card_of_three_le a (hmin a.1)
  apply hasCycleLength_of_short_cubic_projection (splitProjection G) splitProjection_injOn hc hr hg
  rw [card_split_vertices (G := G) (fun v => (by have := hmin v; omega))]
  have hempty : (Finset.univ.filter fun v => G.degree v = 2) = ∅ := by
    ext v
    simp [show G.degree v ≠ 2 by have := hmin v; omega]
  rw [hempty, Finset.card_empty]
  omega

/-- Dyadic specialization, with the short cycle constructed by the previous theorem. -/
theorem hasPowerCycle_of_edge_count_and_girth [Nonempty V] (hmin : ∀ v, 3 ≤ G.degree v)
    {k : ℕ} (hk : 1 ≤ k) (hg : 2 ^ k < G.girth) (hm : 6 * G.edgeFinset.card < 2 ^ (2^k)) :
    HasPowerCycle G := by
  have hr : 2 ≤ 2 ^ k := (show 2 ^ 1 ≤ 2 ^ k from Nat.pow_le_pow_right (by decide) hk)
  exact ⟨k+1, by omega, by simpa [pow_succ, Nat.mul_comm] using
    (hasCycleLength_of_edge_count_and_girth hmin hr hg hm)⟩

end Erdos64.HighEvenGirth
