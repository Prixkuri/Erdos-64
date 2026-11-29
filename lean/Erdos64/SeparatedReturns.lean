import Erdos64.EvenReturns
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Max

namespace Erdos64.TwoColourReturns

open SimpleGraph

variable {V : Type*} {red blue : SimpleGraph V}

/-- The blue-independent sets that are maximal within `D`. -/
def MaximalBlue (blue : SimpleGraph V) (D T : Finset V) : Prop :=
  T ⊆ D ∧ blue.IsIndepSet (T : Set V) ∧
    ∀ w ∈ D, w ∉ T → ∃ v ∈ T, blue.Adj w v

private theorem extend_blue_independent {D I : Finset V}
    (hI : I ⊆ D) (hi : blue.IsIndepSet (I : Set V)) :
    ∃ T, I ⊆ T ∧ MaximalBlue blue D T := by
  classical
  let candidates := D.powerset.filter (fun T => I ⊆ T ∧ blue.IsIndepSet (T : Set V))
  have hm {T} : T ∈ candidates ↔ T ⊆ D ∧ I ⊆ T ∧ blue.IsIndepSet (T : Set V) := by
    simp [candidates]
  obtain ⟨T, hT, hmax⟩ := Finset.exists_max_image candidates Finset.card
    ⟨I, hm.mpr ⟨hI, Finset.Subset.rfl, hi⟩⟩
  obtain ⟨hTD, hIT, hblue⟩ := hm.mp hT
  refine ⟨T, hIT, hTD, hblue, ?_⟩
  intro w hw hnot
  by_contra hn
  push_neg at hn
  have hinsert : blue.IsIndepSet (↑(insert w T : Finset V) : Set V) := by
    intro u hu v hv huv huv'
    change u ∈ insert w T at hu
    change v ∈ insert w T at hv
    rcases Finset.mem_insert.mp hu with heU | hu'
    · rcases Finset.mem_insert.mp hv with heV | hv'
      · exact huv (heU.trans heV.symm)
      · exact hn _ hv' (heU ▸ huv')
    · rcases Finset.mem_insert.mp hv with heV | hv'
      · exact hn _ hu' (heV ▸ huv'.symm)
      · exact hblue hu' hv' huv huv'
  have hnew : insert w T ∈ candidates :=
    hm.mpr ⟨Finset.insert_subset hw hTD, hIT.trans (Finset.subset_insert _ _), hinsert⟩
  have hle := hmax _ hnew
  rw [Finset.card_insert_of_notMem hnot] at hle
  omega

/-- After choosing any free vertex outside the maximal blue-independent set,
a red edge remains outside it and both of its nonfree endpoints are good. -/
def ForcedRed (red blue : SimpleGraph V) (D : Finset V) (good : V → Prop) : Prop :=
  ∀ T, MaximalBlue blue D T → ∀ free ∈ D, free ∉ T →
    ∃ u ∈ D, ∃ v ∈ D, u ∉ T ∧ v ∉ T ∧ red.Adj u v ∧
      (u ≠ free → good u) ∧ (v ≠ free → good v)

/-- The forced red-edge condition makes the constraints on the good vertices
themselves unsatisfiable. The original blue edge guarantees a free vertex. -/
theorem good_unsatisfiable_of_forced_red {D : Finset V} {good : V → Prop}
    [DecidablePred good] (hB : ∃ u ∈ D, ∃ v ∈ D, blue.Adj u v)
    (hforce : ForcedRed red blue D good) :
    ¬ ∃ f, Satisfies red blue (D.filter good) f := by
  classical
  rintro ⟨f, hf⟩
  let I := (D.filter good).filter (fun w => f w = true)
  have hID : I ⊆ D := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hi : blue.IsIndepSet (I : Set V) := by
    intro u hu v hv _ he
    obtain ⟨huD, huf⟩ := Finset.mem_filter.mp (show u ∈ I from hu)
    obtain ⟨hvD, hvf⟩ := Finset.mem_filter.mp (show v ∈ I from hv)
    simpa [huf, hvf] using (hf u huD v hvD).2 he
  obtain ⟨T, hIT, hT⟩ := extend_blue_independent hID hi
  have hfree : ∃ w ∈ D, w ∉ T := by
    obtain ⟨u, hu, v, hv, he⟩ := hB
    by_cases hut : u ∈ T
    · exact ⟨v, hv, fun hvt => hT.2.1 hut hvt he.ne he⟩
    · exact ⟨u, hu, hut⟩
  obtain ⟨z, hz, hzT⟩ := hfree
  have hgoodfree : ∃ w ∈ D, w ∉ T ∧ good w := by
    obtain ⟨u, hu, v, hv, huT, hvT, he, hug, hvg⟩ := hforce T hT z hz hzT
    by_cases huz : u = z
    · exact ⟨v, hv, hvT, hvg (fun hvz => he.ne (huz.trans hvz.symm))⟩
    · exact ⟨u, hu, huT, hug huz⟩
  obtain ⟨w, hw, hwT, hwg⟩ := hgoodfree
  obtain ⟨u, hu, v, hv, huT, hvT, he, hug, hvg⟩ := hforce T hT w hw hwT
  have memGood {y : V} (hy : y ∈ D) (hyg : y ≠ w → good y) : y ∈ D.filter good :=
    Finset.mem_filter.mpr ⟨hy, by by_cases h : y = w; exacts [h.symm ▸ hwg, hyg h]⟩
  have huG := memGood hu hug
  have hvG := memGood hv hvg
  exact ((hf u huG v hvG).1 he).elim
    (fun h => huT (hIT (Finset.mem_filter.mpr ⟨huG,h⟩)))
    (fun h => hvT (hIT (Finset.mem_filter.mpr ⟨hvG,h⟩)))

variable {G : SimpleGraph V} {x : V}

/-- The two return paths start with different edges at their common endpoint
and finish at distinct partners, so closing them separates both ends. -/
def Separated (G : SimpleGraph V) (x : V) (D : Finset V) (w : V) : Prop :=
  ∃ r ∈ D, ∃ b ∈ D, w ≠ r ∧ w ≠ b ∧ r ≠ b ∧
    ∃ (p : G.Walk w r) (q : G.Walk w b) (i j : Nat),
      p.IsPath ∧ q.IsPath ∧ x ∉ p.support ∧ x ∉ q.support ∧
      2 ≤ i ∧ 2 ≤ j ∧ p.length = 2 ^ i ∧ q.length = 2 ^ j - 4 ∧ p.snd ≠ q.snd

private theorem snd_concat {u v z : V} (p : G.Walk u v) (e : G.Adj v z) (hne : u ≠ v) :
    (p.concat e).snd = p.snd := by
  cases p with
  | nil => exact (hne rfl).elim
  | cons _ q => rw [Walk.concat_cons, Walk.snd_cons, Walk.snd_cons]

/-- Close both paths through the apex. The second vertices of the remainders
give the different edges after the common edge, and the closing partners differ. -/
theorem Separated.cycles {D : Finset V} {w : V} (h : Separated G x D w)
    (hxw : G.Adj x w) (hD : ∀ z ∈ D, G.Adj x z) :
    ∃ (p q : G.Walk w x) (i j : Nat),
      p.snd ≠ q.snd ∧ p.penultimate ≠ q.penultimate ∧ 2 ≤ i ∧ 2 ≤ j ∧
      (Walk.cons hxw p).IsCycle ∧ (Walk.cons hxw q).IsCycle ∧
      (Walk.cons hxw p).length = 2 ^ i + 2 ∧ (Walk.cons hxw q).length = 2 ^ j - 2 := by
  obtain ⟨r, hr, b, hb, hwr, hwb, hrb, p, q, i, j, hp, hq, hpx, hqx, hi, hj,
    hpl, hql, hsnd⟩ := h
  have hpow : 2 ^ 2 ≤ (2 : ℕ) ^ j := Nat.pow_le_pow_right (by decide) hj
  refine ⟨p.concat (hD r hr).symm, q.concat (hD b hb).symm, i, j,
    ?_, by simpa only [Walk.penultimate_concat] using hrb, hi, hj,
    close_return hxw (hD r hr) p hp hpx hwr, close_return hxw (hD b hb) q hq hqx hwb,
    by simp [hpl], by simp [hql]; omega⟩
  rw [snd_concat _ _ hwr, snd_concat _ _ hwb]
  exact hsnd

/-- The forced red-edge premise on every `a`-set yields many genuinely
separated return witnesses. -/
theorem count_separated_returns {S : Finset V} {a : Nat} (ha : a ≤ S.card)
    (hblue : ∀ D ⊆ S, D.card = a → ∃ u ∈ D, ∃ v ∈ D,
      (returnGraph G x (fun k => 2 ^ k - 4)).Adj u v)
    (hforce : ∀ D ⊆ S, D.card = a →
      ForcedRed (returnGraph G x (fun k => 2 ^ k))
        (returnGraph G x (fun k => 2 ^ k - 4)) D (Separated G x D)) :
    ∃ W ⊆ S, S.card - a + 3 ≤ W.card ∧ ∀ w ∈ W, Separated G x S w := by
  classical
  let goods : Finset V → Finset V := fun D => D.filter (Separated G x D)
  have hsub (D) : goods D ⊆ D := Finset.filter_subset _ _
  have hmono : Monotone goods := by
    intro D T hDT w hw
    obtain ⟨hwD, r, hr, b, hb, hs⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨hDT hwD, r, hDT hr, b, hDT hb, hs⟩
  refine ⟨goods S, hsub S, count_of_three_on_subsets hsub hmono ha ?_,
    fun _ hw => (Finset.mem_filter.mp hw).2⟩
  intro D hDS hcard
  have hu := good_unsatisfiable_of_forced_red (hblue D hDS hcard) (hforce D hDS hcard)
  exact (three_good_of_unsatisfiable _ _ hu).trans
    (Finset.card_le_card fun _ hw => ((mem_goodVertices _ _).mp hw).1)

end Erdos64.TwoColourReturns
