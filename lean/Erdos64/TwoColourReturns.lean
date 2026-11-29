import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Card

/-! The finite two-colour counting argument for near-dyadic returns. -/

namespace Erdos64.TwoColourReturns

variable {V : Type*} (red blue : SimpleGraph V)

/-- Red edges must meet a true vertex, while blue edges must meet a false vertex. -/
def Satisfies (D : Finset V) (f : V → Bool) : Prop :=
  ∀ u ∈ D, ∀ v ∈ D, (red.Adj u v → f u = true ∨ f v = true) ∧
    (blue.Adj u v → f u = false ∨ f v = false)

/-- A red and a blue edge from the same vertex with distinct other endpoints in `D`. -/
def DistinctReturns (D : Finset V) (w : V) : Prop :=
  ∃ r ∈ D, ∃ b ∈ D, red.Adj w r ∧ blue.Adj w b ∧ r ≠ b

theorem DistinctReturns.mono {D S : Finset V} {w : V} (hDS : D ⊆ S)
    (h : DistinctReturns red blue D w) : DistinctReturns red blue S w := by
  obtain ⟨r, hr, b, hb, h⟩ := h
  exact ⟨r, hDS hr, b, hDS hb, h⟩

noncomputable def goodVertices (D : Finset V) : Finset V := by
  classical
  exact D.filter (DistinctReturns red blue D)

@[simp] theorem mem_goodVertices {D : Finset V} {w : V} :
    w ∈ goodVertices red blue D ↔ w ∈ D ∧ DistinctReturns red blue D w := by
  classical
  simp [goodVertices]

section Restore

variable [DecidableEq V]

private theorem extend_value {D : Finset V} {w : V} {f : V → Bool} {c : Bool}
    (hf : Satisfies red blue (D.erase w) f)
    (hr : ∀ v ∈ D.erase w, red.Adj w v → c = true ∨ f v = true)
    (hb : ∀ v ∈ D.erase w, blue.Adj w v → c = false ∨ f v = false) :
    ∃ g, Satisfies red blue D g := by
  refine ⟨fun v => if v = w then c else f v, ?_⟩
  intro u hu v hv
  by_cases huw : u = w
  · subst u
    by_cases hvw : v = w
    · subst v
      simp
    · have hv' := Finset.mem_erase.mpr ⟨hvw, hv⟩
      simpa [hvw] using And.intro (hr v hv') (hb v hv')
  · have hu' := Finset.mem_erase.mpr ⟨huw, hu⟩
    by_cases hvw : v = w
    · subst v
      constructor
      · intro h
        simpa [huw, or_comm] using hr u hu' h.symm
      · intro h
        simpa [huw, or_comm] using hb u hu' h.symm
    · simpa [huw, hvw] using hf u hu' v (Finset.mem_erase.mpr ⟨hvw, hv⟩)

/-- A vertex without distinct returns can be restored to any satisfying assignment
on the remaining vertices. -/
private theorem extend_of_no_distinct_returns {D : Finset V} {w : V} {f : V → Bool}
    (hf : Satisfies red blue (D.erase w) f) (hn : ¬ DistinctReturns red blue D w) :
    ∃ g, Satisfies red blue D g := by
  classical
  by_cases hR : ∃ r ∈ D.erase w, red.Adj w r
  · by_cases hB : ∃ b ∈ D.erase w, blue.Adj w b
    · obtain ⟨r, hr, hwr⟩ := hR
      obtain ⟨b, hb, hwb⟩ := hB
      have same {r' b' : V} (hr' : r' ∈ D.erase w) (hb' : b' ∈ D.erase w)
          (hwr' : red.Adj w r') (hwb' : blue.Adj w b') : r' = b' :=
        Classical.byContradiction fun hne =>
          hn ⟨r', Finset.mem_of_mem_erase hr', b', Finset.mem_of_mem_erase hb', hwr', hwb', hne⟩
      have hrb := same hr hb hwr hwb
      apply extend_value red blue (c := !f r) hf
      · intro v hv hwv
        have he := (same hv hb hwv hwb).trans hrb.symm
        subst v
        cases f r <;> simp
      · intro v hv hwv
        have he := same hr hv hwr hwv
        subst v
        cases f r <;> simp
    · exact extend_value red blue (c := true) hf (fun _ _ _ => Or.inl rfl)
        (fun v hv hwv => (hB ⟨v, hv, hwv⟩).elim)
  · exact extend_value red blue (c := false) hf (fun v hv hwv => (hR ⟨v, hv, hwv⟩).elim)
      (fun _ _ _ => Or.inl rfl)

end Restore

/-- An unsatisfiable finite set has a subset of at least three vertices, each with
distinct red and blue partners in that subset. -/
theorem exists_core {D : Finset V} (h : ¬ ∃ f, Satisfies red blue D f) :
    ∃ C ⊆ D, 3 ≤ C.card ∧ ∀ w ∈ C, DistinctReturns red blue C w := by
  classical
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    by_cases hg : ∀ w ∈ D, DistinctReturns red blue D w
    · refine ⟨D, Finset.Subset.rfl, ?_, hg⟩
      have hne : D.Nonempty := by
        by_contra hn
        have he := Finset.not_nonempty_iff_eq_empty.mp hn
        subst D
        exact h ⟨fun _ => false, by simp [Satisfies]⟩
      obtain ⟨w, hw⟩ := hne
      obtain ⟨r, hr, b, hb, hwr, hwb, hrb⟩ := hg w hw
      have hsub : ({w, r, b} : Finset V) ⊆ D :=
        Finset.insert_subset hw (Finset.insert_subset hr (Finset.singleton_subset_iff.mpr hb))
      have hcard : ({w, r, b} : Finset V).card = 3 := by
        simp [Finset.card_insert_of_notMem, hwr.ne, hwb.ne, hrb]
      exact hcard ▸ Finset.card_le_card hsub
    · push_neg at hg
      obtain ⟨w, hw, hn⟩ := hg
      have he : ¬ ∃ f, Satisfies red blue (D.erase w) f := by
        rintro ⟨f, hf⟩
        exact h (extend_of_no_distinct_returns red blue hf hn)
      obtain ⟨C, hC, hsize, hgood⟩ := ih (D.erase w) (Finset.erase_ssubset hw) he
      exact ⟨C, hC.trans (Finset.erase_subset w D), hsize, hgood⟩

/-- At least three vertices of an unsatisfiable set have distinct returns in the set. -/
theorem three_good_of_unsatisfiable {D : Finset V} (h : ¬ ∃ f, Satisfies red blue D f) :
    3 ≤ (goodVertices red blue D).card := by
  obtain ⟨C, hCD, hc, hg⟩ := exists_core red blue h
  refine hc.trans (Finset.card_le_card ?_)
  intro w hw
  exact (mem_goodVertices red blue).mpr ⟨hCD hw, (hg w hw).mono red blue hCD⟩

/-- If a monotone choice of vertices has size at least three on every `a`-element
subset, its size on the full set is at least `|S| - a + 3`. -/
theorem count_of_three_on_subsets {goods : Finset V → Finset V}
    (hsub : ∀ D, goods D ⊆ D) (hmono : Monotone goods)
    {S : Finset V} {a : Nat} (ha : a ≤ S.card)
    (h : ∀ D ⊆ S, D.card = a → 3 ≤ (goods D).card) :
    S.card - a + 3 ≤ (goods S).card := by
  classical
  obtain ⟨D₀, hD₀, hcard₀⟩ := Finset.exists_subset_card_eq ha
  have ha3 : 3 ≤ a := by
    rw [← hcard₀]
    exact (h D₀ hD₀ hcard₀).trans (Finset.card_le_card (hsub D₀))
  let G := goods S
  let B := S \ G
  have hGS : G ⊆ S := hsub S
  have hsum : B.card + G.card = S.card := Finset.card_sdiff_add_card_eq_card hGS
  change S.card - a + 3 ≤ G.card
  by_contra hn
  have hb : a - 2 ≤ B.card := by omega
  obtain ⟨E, hEB, hE⟩ := Finset.exists_subset_card_eq hb
  have hES : E ⊆ S := hEB.trans Finset.sdiff_subset
  have hrem := Finset.card_sdiff_add_card_eq_card hES
  obtain ⟨F, hF, hcardF⟩ := Finset.exists_subset_card_eq
    (show 2 ≤ (S \ E).card by omega)
  have hdis : Disjoint E F := Finset.disjoint_left.mpr fun _ he hf =>
    (Finset.mem_sdiff.mp (hF hf)).2 he
  let D := E ∪ F
  have hDS : D ⊆ S := Finset.union_subset hES (hF.trans Finset.sdiff_subset)
  have hcardD : D.card = a := by
    change (E ∪ F).card = a
    rw [Finset.card_union_of_disjoint hdis, hE, hcardF]
    omega
  have hgood := h D hDS hcardD
  have hDF : goods D ⊆ F := by
    intro w hw
    rcases Finset.mem_union.mp (hsub D hw) with hwE | hwF
    · exact ((Finset.mem_sdiff.mp (hEB hwE)).2 (hmono hDS hw)).elim
    · exact hwF
  have hbound := Finset.card_le_card hDF
  omega

/-- If all `a`-element subsets are unsatisfiable, at least `|S| - a + 3` vertices
of `S` have distinct red and blue partners in `S`. -/
theorem count_good_of_unsatisfiable_subsets {S : Finset V} {a : Nat} (ha : a ≤ S.card)
    (h : ∀ D ⊆ S, D.card = a → ¬ ∃ f, Satisfies red blue D f) :
    S.card - a + 3 ≤ (goodVertices red blue S).card := by
  apply count_of_three_on_subsets (fun _ _ hw => ((mem_goodVertices red blue).mp hw).1) ?_ ha
    (fun D hD hcard => three_good_of_unsatisfiable red blue (h D hD hcard))
  intro D E hDE w hw
  obtain ⟨hwD, hp⟩ := (mem_goodVertices red blue).mp hw
  exact (mem_goodVertices red blue).mpr ⟨hDE hwD, hp.mono red blue hDE⟩

end Erdos64.TwoColourReturns
