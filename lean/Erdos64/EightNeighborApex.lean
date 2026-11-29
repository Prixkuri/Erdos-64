import Erdos64.VertexDeletion

/-! Four-terminal labels and the punctured binary code in section 6.14. -/
namespace Erdos64.EightNeighborApex

abbrev Label := Finset (Fin 4)

/-- The two labels at a marked column differ only in its own coordinate. -/
theorem marked_labels : ∀ (i : Fin 4) (a b : Label),
    (∀ j, j ≠ i → j ∈ a ∧ j ∈ b) → symmDiff a b = {i} →
    (a = Finset.univ ∧ b = Finset.univ.erase i) ∨
    (b = Finset.univ ∧ a = Finset.univ.erase i) := by native_decide

/-- The odd labels at an unmarked column have complementary weights one and three. -/
theorem unmarked_labels : ∀ (a b c : Label),
    (∀ v ∈ ({a,b,c} : Finset Label), v.card ≠ 0 ∧ v.card ≠ 2) →
    symmDiff a b = c →
    ∃ i : Fin 4, ({a,b,c} : Finset Label) =
      {Finset.univ, {i}, Finset.univ.erase i} := by
  set_option maxRecDepth 100000 in
  set_option maxHeartbeats 0 in native_decide

/-- Puncture at none. Encode the punctured word together with either no error
or a flip in one of its remaining coordinates. -/
theorem punctured_packing {n : ℕ} {C : Type*} [Fintype C]
    (word : C → Option (Fin n) → Bool)
    (dist : ∀ a b, a ≠ b →
      4 ≤ (Finset.univ.filter fun i => word a i ≠ word b i).card) :
    Fintype.card C * (n + 1) ≤ 2 ^ n := by
  classical
  let encode (p : C × Option (Fin n)) (i : Fin n) : Bool :=
    if p.2 = some i then !(word p.1 (some i)) else word p.1 (some i)
  have hinj : Function.Injective encode := by
    rintro ⟨a,i⟩ ⟨b,j⟩ h
    have hab : a = b := by
      by_contra ne
      have sub : (Finset.univ.filter fun k => word a k ≠ word b k) ⊆
          ({none,i,j} : Finset (Option (Fin n))) := by
        intro k hk
        by_contra hn
        cases k with
        | none => simp at hn
        | some k =>
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
          have he := congrFun h k
          have hi : i ≠ some k := Ne.symm hn.2.1
          have hj : j ≠ some k := Ne.symm hn.2.2
          exact (Finset.mem_filter.mp hk).2 (by simpa [encode,hi,hj] using he)
      have hsize := Finset.card_le_card sub
      have hthree : ({none,i,j} : Finset (Option (Fin n))).card ≤ 3 := by
        exact (Finset.card_insert_le ..).trans (by
          have := Finset.card_insert_le i ({j} : Finset (Option (Fin n)))
          simp at this
          omega)
      exact (by have := dist a b ne; omega : False)
    subst b
    congr 1
    by_contra ne
    cases i with
    | some k =>
      have hj : j ≠ some k := Ne.symm ne
      have := congrFun h k
      simp [encode,hj] at this
    | none =>
      cases j with
      | none => exact ne rfl
      | some k =>
        have := congrFun h k
        simp [encode] at this
  simpa using Fintype.card_le_of_injective encode hinj

/-- The packing bound for the even subspace, combined with the degree balance
and the dimension estimate, excludes apex degrees below eleven. -/
theorem two_high_degree_bound {s q d k : ℕ} (hq : 4 ≤ q) (hd : 4 ≤ d)
    (balance : d + q = s + 3) (dimension : d ≤ k + 2)
    (packing : 2 ^ k * s ≤ 2 ^ (s - 1)) : 11 ≤ s + q := by
  by_contra! h
  have cases' : (s = 5 ∧ q = 4 ∧ d = 4) ∨ (s = 6 ∧ q = 4 ∧ d = 5) := by omega
  rcases cases' with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · have hk : 2 ≤ k := by omega
    have hp : (2 : ℕ)^2 ≤ 2^k := Nat.pow_le_pow_right (by decide) hk
    norm_num at packing hp
    omega
  · have hk : 3 ≤ k := by omega
    have hp : (2 : ℕ)^3 ≤ 2^k := Nat.pow_le_pow_right (by decide) hk
    norm_num at packing hp
    omega

end Erdos64.EightNeighborApex


