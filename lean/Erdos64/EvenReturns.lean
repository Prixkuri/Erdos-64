import Erdos64.Stage
import Erdos64.TwoColourReturns

namespace Erdos64.TwoColourReturns

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {x : V}

/-- The edges record simple paths avoiding the apex, with the prescribed lengths. -/
def returnGraph (G : SimpleGraph V) (x : V) (length : ℕ → ℕ) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ p : G.Walk u v, p.IsPath ∧ x ∉ p.support ∧
    ∃ k ≥ 2, p.length = length k
  symm := by
    rintro u v ⟨hne, p, hp, hx, k, hk, hl⟩
    exact ⟨hne.symm, p.reverse, hp.reverse, by simpa, k, hk, by simpa using hl⟩
  loopless := fun _ h => h.1 rfl

/-- Closing an apex-avoiding path adds exactly two edges. -/
theorem close_return {u v : V} (hu : G.Adj x u) (hv : G.Adj x v)
    (p : G.Walk u v) (hp : p.IsPath) (hx : x ∉ p.support) (hne : u ≠ v) :
    (Walk.cons hu (p.concat hv.symm)).IsCycle := by
  apply (Walk.cons_isCycle_iff _ _).mpr
  refine ⟨(Walk.concat_isPath_iff hv.symm).mpr ⟨hp, hx⟩, ?_⟩
  rw [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton]
  rintro (he | he)
  · exact hx (p.fst_mem_support_of_mem_edges he)
  · have huv : u = v := by
      simpa [Sym2.eq_iff, hu.ne, hv.ne, hu.ne.symm, hv.ne.symm, eq_comm] using he
    exact hne huv

private theorem mem_closed_return_at_apex {u v z : V} (hu : G.Adj x u) (hv : G.Adj x v)
    (p : G.Walk u v) (hx : x ∉ p.support) :
    s(x, z) ∈ (Walk.cons hu (p.concat hv.symm)).edges ↔ z = u ∨ z = v := by
  have havoid : s(x, z) ∉ p.edges := fun he => hx (p.fst_mem_support_of_mem_edges he)
  simp [Walk.edges_concat, havoid, hu.ne, hv.ne, eq_comm]

/-- The partition condition and distinct return partners yield two cycle witnesses
through each counted apex edge. The other incident edge at the apex differs. -/
theorem exists_even_returns {S : Finset V} {a : ℕ}
    (hS : ∀ w ∈ S, G.Adj x w) (ha : a ≤ S.card)
    (partition : ∀ D ⊆ S, D.card = a → ∀ f : V → Bool,
      (∃ u ∈ D, ∃ v ∈ D, f u = false ∧ f v = false ∧
        (returnGraph G x (fun k => 2 ^ k)).Adj u v) ∨
      (∃ u ∈ D, ∃ v ∈ D, f u = true ∧ f v = true ∧
        (returnGraph G x (fun k => 2 ^ k - 4)).Adj u v)) :
    ∃ W ⊆ S, S.card - a + 3 ≤ W.card ∧
      ∀ w ∈ W, ∃ r ∈ S, ∃ b ∈ S, ∃ (hr : G.Adj x w) (hr' : G.Adj r x)
          (hb' : G.Adj b x) (p : G.Walk w r) (q : G.Walk w b) (i j : ℕ),
        r ≠ b ∧ 2 ≤ i ∧ 2 ≤ j ∧
        (Walk.cons hr (p.concat hr')).IsCycle ∧
        (Walk.cons hr (q.concat hb')).IsCycle ∧
        s(x, r) ∈ (Walk.cons hr (p.concat hr')).edges ∧
        s(x, r) ∉ (Walk.cons hr (q.concat hb')).edges ∧
        (Walk.cons hr (p.concat hr')).length = 2 ^ i + 2 ∧
        (Walk.cons hr (q.concat hb')).length = 2 ^ j - 2 := by
  classical
  let R := returnGraph G x (fun k => 2 ^ k)
  let B := returnGraph G x (fun k => 2 ^ k - 4)
  have hunsat D (hD : D ⊆ S) (hDa : D.card = a) :
      ¬ ∃ f, Satisfies R B D f := by
    rintro ⟨f, hf⟩
    rcases partition D hD hDa f with ⟨u, hu, v, hv, hfu, hfv, he⟩ |
      ⟨u, hu, v, hv, hfu, hfv, he⟩
    · simpa [hfu, hfv] using (hf u hu v hv).1 he
    · simpa [hfu, hfv] using (hf u hu v hv).2 he
  refine ⟨goodVertices R B S, fun _ hw => ((mem_goodVertices R B).mp hw).1,
    count_good_of_unsatisfiable_subsets R B ha hunsat, ?_⟩
  intro w hw
  obtain ⟨hwS, r, hr, b, hb, ⟨hwr, p, hp, hpx, i, hi, hpl⟩,
    ⟨hwb, q, hq, hqx, j, hj, hql⟩, hrb⟩ := (mem_goodVertices R B).mp hw
  have hpow : 2 ^ 2 ≤ (2 : ℕ) ^ j := Nat.pow_le_pow_right (by decide) hj
  exact ⟨r, hr, b, hb, hS w hwS, (hS r hr).symm, (hS b hb).symm, p, q, i, j,
    hrb, hi, hj, close_return (hS w hwS) (hS r hr) p hp hpx hwr,
    close_return (hS w hwS) (hS b hb) q hq hqx hwb,
    (mem_closed_return_at_apex (hS w hwS) (hS r hr) p hpx).mpr (Or.inr rfl),
    fun he => ((mem_closed_return_at_apex (hS w hwS) (hS b hb) q hqx).mp he).elim
      hwr.symm hrb,
    by simp [hpl], by simp [hql]; omega⟩

end Erdos64.TwoColourReturns
