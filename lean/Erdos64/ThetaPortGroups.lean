import Mathlib.Algebra.BigOperators.Group.List.Basic

namespace Erdos64
variable {α : Type*}

/-- Group indivisible port blocks of weight one or two. The unfinished prefix
has weight at most two and all finished groups have weight three or four. -/
private theorem port_groups_with_remainder (weight : α → ℕ) (ports : List α)
    (small : ∀ p ∈ ports, 1 ≤ weight p ∧ weight p ≤ 2) :
    ∃ (rest : List α) (groups : List (List α)), rest ++ groups.flatten = ports ∧
      (rest.map weight).sum ≤ 2 ∧ ∀ g ∈ groups, 3 ≤ (g.map weight).sum ∧ (g.map weight).sum ≤ 4 := by
  induction ports with
  | nil => exact ⟨[],[],by simp,by simp,by simp⟩
  | cons p ps ih =>
    obtain ⟨r,gs,eq,hr,hgs⟩ := ih (fun q h => small q (List.mem_cons_of_mem _ h))
    have hp := small p List.mem_cons_self
    by_cases full : 3 ≤ weight p + (r.map weight).sum
    · refine ⟨[],(p::r)::gs,by simp [eq],by simp,?_⟩
      intro g hg
      rcases List.mem_cons.mp hg with rfl | h
      · simp only [List.map_cons,List.sum_cons]
        exact ⟨full,by omega⟩
      · exact hgs g h
    · exact ⟨p::r,gs,by simp [eq],by simp; omega,hgs⟩

/-- Each port block is kept intact. Flattening recovers the original list,
and every resulting vertex copy has degree between three and six. -/
theorem partition_port_blocks (weight : α → ℕ) (ports : List α)
    (small : ∀ p ∈ ports, 1 ≤ weight p ∧ weight p ≤ 2) (degree : 3 ≤ (ports.map weight).sum) :
    ∃ groups : List (List α), groups.flatten = ports ∧
      ∀ g ∈ groups, 3 ≤ (g.map weight).sum ∧ (g.map weight).sum ≤ 6 := by
  obtain ⟨r,gs,eq,hr,hgs⟩ := port_groups_with_remainder weight ports small
  cases gs with
  | nil =>
    have same : r = ports := by simpa using eq
    rw [← same] at degree
    omega
  | cons g gs =>
    refine ⟨(r++g)::gs,by simpa [List.append_assoc] using eq,?_⟩
    intro block hblock
    rcases List.mem_cons.mp hblock with rfl | h
    · have bounds := hgs g List.mem_cons_self
      rw [List.map_append,List.sum_append]
      omega
    · have bounds := hgs block (List.mem_cons_of_mem _ h)
      omega

end Erdos64
