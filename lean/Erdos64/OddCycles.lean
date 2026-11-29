import Erdos64.BipartiteProjection
import Mathlib.Combinatorics.SimpleGraph.Bipartite

namespace Erdos64.ShortCycleReductions

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

private theorem exists_repeated_tail_vertex {v : V} (p : G.Walk v v)
    (hp : ¬ p.support.tail.Nodup) :
    ∃ i j : ℕ, 0 < i ∧ i < j ∧ j ≤ p.length ∧ p.getVert i = p.getVert j := by
  rw [List.nodup_iff_injective_getElem] at hp
  simp only [Function.Injective, not_forall, _root_.not_imp] at hp
  obtain ⟨i, j, he, hne⟩ := hp
  have hl : p.support.tail.length = p.length := by simp [p.length_support]
  have hp' (k : Fin p.support.tail.length) :
      p.getVert (k.val + 1) = p.support.tail[k.val] := by
    have hk : k.val < p.length := k.isLt.trans_le hl.le
    rw [p.getVert_eq_support_getElem (by omega), List.getElem_tail]
  have hne' : i.val ≠ j.val := fun h => hne (Fin.ext h)
  have hi : i.val < p.length := i.isLt.trans_le hl.le
  have hj : j.val < p.length := j.isLt.trans_le hl.le
  rcases lt_or_gt_of_ne hne' with h | h
  · exact ⟨i.val + 1, j.val + 1, by omega, by omega, by omega,
      (hp' i).trans (he.trans (hp' j).symm)⟩
  · exact ⟨j.val + 1, i.val + 1, by omega, by omega, by omega,
      (hp' j).trans (he.symm.trans (hp' i).symm)⟩

/-- Every odd closed walk contains a witness to the existence of an odd simple cycle. -/
theorem odd_cycle_of_odd_closed_walk {v : V} (p : G.Walk v v) (hp : Odd p.length) :
    ∃ n, Odd n ∧ HasCycleLength G n := by
  classical
  suffices h : ∀ n, ∀ (v : V) (p : G.Walk v v), p.length = n → Odd n →
      ∃ n, Odd n ∧ HasCycleLength G n from h p.length v p rfl hp
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro v p hlen ho
    by_cases hn : p.support.tail.Nodup
    · have hone : p.length ≠ 1 := fun h => (Walk.adj_of_length_eq_one h).ne rfl
      obtain ⟨k, hk⟩ := ho
      exact ⟨n, ⟨k, hk⟩, hlen ▸ cycleLength_of_nodup_tail p hn (by omega)⟩
    obtain ⟨i, j, hi, hij, hj, he⟩ := exists_repeated_tail_vertex p hn
    have hend : (p.drop i).getVert (j - i) = p.getVert i := by
      rw [Walk.drop_getVert, show i + (j - i) = j by omega, ← he]
    let a := ((p.drop i).take (j - i)).copy rfl hend
    let b := (p.take i).append ((p.drop j).copy he.symm rfl)
    have ha : a.length = j - i := by simp [a, min_eq_left (by omega : j - i ≤ p.length - i)]
    have hb : b.length = i + (p.length - j) := by simp [b, min_eq_left (by omega : i ≤ p.length)]
    have h₁ : a.length < n := by omega
    have h₂ : b.length < n := by omega
    obtain ⟨k, hk⟩ := ho
    by_cases haOdd : Odd a.length
    · exact ih a.length h₁ _ a rfl haOdd
    · apply ih b.length h₂ _ b rfl
      rw [Nat.odd_iff] at haOdd ⊢
      omega

/-- A graph with no odd simple cycle admits a two-colouring. -/
theorem bipartite_of_no_odd_cycle (h : ∀ n, Odd n → ¬ HasCycleLength G n) : G.IsBipartite := by
  classical
  have heven {v : V} (p : G.Walk v v) : p.length % 2 = 0 := by
    by_contra! he
    obtain ⟨n, hn, hc⟩ := odd_cycle_of_odd_closed_walk p (Nat.odd_iff.mpr (by omega))
    exact h n hn hc
  let root (C : G.ConnectedComponent) := Classical.choose C.exists_rep
  have hroot (v : V) : G.Reachable (root (G.connectedComponentMk v)) v :=
    ConnectedComponent.exact (Classical.choose_spec (G.connectedComponentMk v).exists_rep)
  let p (v : V) : G.Walk (root (G.connectedComponentMk v)) v := Classical.choice (hroot v)
  refine ⟨Coloring.mk (fun v => ⟨(p v).length % 2, Nat.mod_lt _ (by decide)⟩) ?_⟩
  intro v w hadj he
  have hpar : (p v).length % 2 = (p w).length % 2 := congrArg Fin.val he
  have hr : root (G.connectedComponentMk w) = root (G.connectedComponentMk v) :=
    congrArg root (ConnectedComponent.connectedComponentMk_eq_of_adj hadj).symm
  have hp := heven (((p v).concat hadj).append ((p w).copy hr rfl).reverse)
  simp only [Walk.length_append, Walk.length_reverse, Walk.length_copy, Walk.length_concat] at hp
  omega

/-- In a nonbipartite graph some simple cycle has odd length. -/
theorem odd_cycle_of_not_bipartite (h : ¬ G.IsBipartite) : ∃ n, Odd n ∧ HasCycleLength G n := by
  by_contra! hn
  exact h (bipartite_of_no_odd_cycle hn)

end Erdos64.ShortCycleReductions
