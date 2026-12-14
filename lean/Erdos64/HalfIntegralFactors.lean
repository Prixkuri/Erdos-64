import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Set.Card
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Erdos64.ShortCycleReductions
open SimpleGraph
open scoped Classical

private def slots {V : Type*} (f : V → ℕ) (A : Finset V) :
    Finset (Σ v, Fin (f v)) :=
  A.sigma fun _ => Finset.univ

private theorem card_slots {V : Type*} (f : V → ℕ) (A : Finset V) :
    (slots f A).card = ∑ v ∈ A, f v := by
  simp [slots, Finset.card_sigma]

private theorem exists_balanced_arcs {V E : Type*} [Fintype V] [Fintype E]
    (src dst : E → V) (f : V → ℕ)
    (cut : ∀ A B : Finset V, (∑ v ∈ A, f v) ≤
      (∑ v ∈ B, f v) + (Finset.univ.filter fun e => src e ∈ A ∧ dst e ∉ B).card) :
    ∃ D : Finset E, ∀ v, (D.filter fun e => src e = v).card = f v ∧
      (D.filter fun e => dst e = v).card = f v := by
  classical
  let P := (Σ v, Fin (f v)) ⊕ E
  -- An unused arc joins its two copies; a used arc joins a slot at each end.
  let rel : P → P → Prop
    | .inl s, .inr e => src e = s.1
    | .inr e, .inl s => dst e = s.1
    | .inr e, .inr e' => e = e'
    | .inl _, .inl _ => False
  have hall (I : Finset P) :
      I.card ≤ (Finset.univ.filter fun b => ∃ a ∈ I, rel a b).card := by
    let A := I.toLeft.image Sigma.fst
    let B := I.toRight.image dst
    let C := Finset.univ.filter fun e => src e ∈ A ∧ dst e ∉ B
    let N := Finset.univ.filter fun b => ∃ a ∈ I, rel a b
    have first : I.toLeft ⊆ slots f A := by
      intro s hs
      exact Finset.mem_sigma.mpr ⟨Finset.mem_image_of_mem _ hs, Finset.mem_univ _⟩
    have dis : Disjoint I.toRight C := by
      apply Finset.disjoint_left.mpr
      intro e he hc
      exact (Finset.mem_filter.mp hc).2.2 (Finset.mem_image_of_mem _ he)
    have below : (slots f B).disjSum (I.toRight ∪ C) ⊆ N := by
      rintro (s|e) h
      · have hs := (Finset.mem_sigma.mp (Finset.inl_mem_disjSum.mp h)).1
        obtain ⟨e,he,eq⟩ := Finset.mem_image.mp hs
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, .inr e, Finset.mem_toRight.mp he, eq⟩
      · rcases Finset.mem_union.mp (Finset.inr_mem_disjSum.mp h) with he|he
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, .inr e, Finset.mem_toRight.mp he, rfl⟩
        · obtain ⟨s,hs,eq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp he).2.1
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, .inl s, Finset.mem_toLeft.mp hs, eq.symm⟩
    have h₁ := Finset.card_le_card first
    have h₂ := Finset.card_le_card below
    have h₃ := cut A B
    rw [card_slots] at h₁
    rw [Finset.card_disjSum, card_slots, Finset.card_union_of_disjoint dis] at h₂
    rw [← Finset.card_toLeft_add_card_toRight]
    change _ ≤ N.card
    change _ ≤ _ + C.card at h₃
    omega
  let options (p : P) := Finset.univ.filter (rel p)
  have hall' (I : Finset P) : I.card ≤ (I.biUnion options).card := by
    have eq : I.biUnion options = Finset.univ.filter (fun b => ∃ a ∈ I, rel a b) := by
      ext b
      simp [options]
    rw [eq]
    exact hall I
  obtain ⟨g,inj,good⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' options).mp hall'
  let σ := Equiv.ofBijective g ⟨inj, Finite.surjective_of_injective inj⟩
  have forward (p : P) : rel p (σ p) := (Finset.mem_filter.mp (good p)).2
  have backward (p : P) : rel (σ.symm p) p := by
    simpa using forward (σ.symm p)
  let D := Finset.univ.filter fun e : E => σ (.inr e) ≠ .inr e
  have memD (e : E) : e ∈ D ↔ σ (.inr e) ≠ .inr e := by simp [D]
  have out (s : Σ v, Fin (f v)) : ∃ e : E, σ (.inl s) = .inr e ∧ src e = s.1 := by
    have h := forward (.inl s)
    cases eq : σ (.inl s) with
    | inl t => rw [eq] at h; exact h.elim
    | inr e => rw [eq] at h; exact ⟨e,rfl,h⟩
  have inc (s : Σ v, Fin (f v)) : ∃ e : E, σ.symm (.inl s) = .inr e ∧ dst e = s.1 := by
    have h := backward (.inl s)
    cases eq : σ.symm (.inl s) with
    | inl t => rw [eq] at h; exact h.elim
    | inr e => rw [eq] at h; exact ⟨e,rfl,h⟩
  choose outgoing outEq outSrc using out
  choose incoming inEq inDst using inc
  refine ⟨D, fun v => ⟨?_,?_⟩⟩
  · symm
    rw [← Fintype.card_fin (f v), ← Finset.card_univ]
    apply Finset.card_bij (fun i _ => outgoing ⟨v,i⟩)
    · intro i _
      refine Finset.mem_filter.mpr ⟨(memD _).mpr ?_, outSrc _⟩
      intro eq
      have clash := σ.injective ((outEq ⟨v,i⟩).trans eq.symm)
      cases clash
    · intro i _ j _ eq
      have clash := σ.injective ((outEq ⟨v,i⟩).trans
        ((congrArg Sum.inr eq).trans (outEq ⟨v,j⟩).symm))
      simpa using Sum.inl.inj clash
    · intro e he
      obtain ⟨used, hv⟩ := Finset.mem_filter.mp he
      have h := backward (.inr e)
      cases eq : σ.symm (.inr e) with
      | inr d =>
        rw [eq] at h
        change d = e at h
        subst d
        exact ((memD e).mp used (σ.symm_apply_eq.mp eq).symm).elim
      | inl s =>
        have se : s.1 = v := by rw [eq] at h; exact h.symm.trans hv
        obtain ⟨w,i⟩ := s
        change w = v at se
        subst w
        have hit : (.inr (outgoing ⟨v,i⟩) : P) = .inr e :=
          (outEq ⟨v,i⟩).symm.trans (σ.symm_apply_eq.mp eq).symm
        exact ⟨i,Finset.mem_univ _,Sum.inr.inj hit⟩
  · symm
    rw [← Fintype.card_fin (f v), ← Finset.card_univ]
    apply Finset.card_bij (fun i _ => incoming ⟨v,i⟩)
    · intro i _
      refine Finset.mem_filter.mpr ⟨(memD _).mpr ?_,inDst _⟩
      intro eq
      have clash := (σ.symm_apply_eq.mp (inEq ⟨v,i⟩)).trans eq
      cases clash
    · intro i _ j _ eq
      have clash := σ.symm.injective ((inEq ⟨v,i⟩).trans
        ((congrArg Sum.inr eq).trans (inEq ⟨v,j⟩).symm))
      simpa using Sum.inl.inj clash
    · intro e he
      obtain ⟨used,hv⟩ := Finset.mem_filter.mp he
      have h := forward (.inr e)
      cases eq : σ (.inr e) with
      | inr d =>
        rw [eq] at h
        change e = d at h
        subst d
        exact ((memD e).mp used eq).elim
      | inl s =>
        have se : s.1 = v := by rw [eq] at h; exact h.symm.trans hv
        obtain ⟨w,i⟩ := s
        change w = v at se
        subst w
        have hit : (.inr (incoming ⟨v,i⟩) : P) = .inr e :=
          (inEq ⟨v,i⟩).symm.trans (σ.apply_eq_iff_eq_symm_apply.mp eq).symm
        exact ⟨i,Finset.mem_univ _,Sum.inr.inj hit⟩

private abbrev Arc {V : Type*} (G : SimpleGraph V) := {e : V × V // G.Adj e.1 e.2}

private def src {V : Type*} {G : SimpleGraph V} (e : Arc G) := e.val.1
private def dst {V : Type*} {G : SimpleGraph V} (e : Arc G) := e.val.2

private theorem card_arc_cut {V : Type*} [Fintype V] (G : SimpleGraph V) (A B : Finset V) :
    (Finset.univ.filter fun e : Arc G => src e ∈ A ∧ dst e ∉ B).card =
      ∑ v ∈ A, (G.neighborSet v ∩ (↑B : Set V)ᶜ).ncard := by
  classical
  let L : Finset (Arc G) := Finset.univ.filter fun e => dst e ∉ B
  have same : (L.filter fun e => src e ∈ A) =
      Finset.univ.filter fun e : Arc G => src e ∈ A ∧ dst e ∉ B := by
    ext e
    simp [L,and_comm]
  rw [← same, ← Finset.sum_card_fiberwise_eq_card_filter L A src]
  apply Finset.sum_congr rfl
  intro v _
  let N := G.neighborSet v ∩ (↑B : Set V)ᶜ
  rw [Set.ncard_eq_toFinset_card' N]
  apply Finset.card_bij (fun e _ => dst e)
  · intro e he
    obtain ⟨h,eq⟩ := Finset.mem_filter.mp he
    exact Set.mem_toFinset.mpr ⟨eq ▸ e.property,(Finset.mem_filter.mp h).2⟩
  · intro e he d hd eq
    apply Subtype.ext
    exact Prod.ext ((Finset.mem_filter.mp he).2.trans (Finset.mem_filter.mp hd).2.symm) eq
  · intro w hw
    obtain ⟨vw,off⟩ := Set.mem_toFinset.mp hw
    exact ⟨⟨(v,w),vw⟩,Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,off⟩,rfl⟩,rfl⟩

private theorem arc_cut_of_disjoint_inequalities {V : Type*} [Fintype V]
    (G : SimpleGraph V) (f : V → ℕ)
    (criterion : ∀ S T : Finset V, Disjoint S T →
      (∑ v ∈ T, f v) ≤ (∑ v ∈ S, f v) +
        ∑ v ∈ T, (G.neighborSet v ∩ (↑S : Set V)ᶜ).ncard)
    (A B : Finset V) :
    (∑ v ∈ A, f v) ≤ (∑ v ∈ B, f v) +
      (Finset.univ.filter fun e : Arc G => src e ∈ A ∧ dst e ∉ B).card := by
  classical
  let S := B \ A
  let T := A \ B
  let C (P Q : Finset V) := Finset.univ.filter fun e : Arc G => src e ∈ P ∧ dst e ∉ Q
  change _ ≤ _ + (C A B).card
  have dis : Disjoint S T := Finset.disjoint_left.mpr fun v hs ht =>
    (Finset.mem_sdiff.mp ht).2 (Finset.mem_sdiff.mp hs).1
  have h := criterion S T dis
  rw [← card_arc_cut] at h
  change _ ≤ _ + (C T S).card at h
  -- If an arc from A \ B ends in A ∩ B, reverse it into the desired cut.
  let swap (e : Arc G) : Arc G := ⟨(dst e,src e),e.property.symm⟩
  have smaller : (C T S).card ≤ (C A B).card := by
    apply Finset.card_le_card_of_injOn (fun e => if dst e ∈ B then swap e else e)
    · intro e he
      have ⟨ha,hb⟩ := (Finset.mem_filter.mp he).2
      have ⟨ha',hb'⟩ := Finset.mem_sdiff.mp ha
      by_cases hit : dst e ∈ B
      · have inside : dst e ∈ A := by
          by_contra off
          exact hb (Finset.mem_sdiff.mpr ⟨hit,off⟩)
        simp only [if_pos hit]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,inside,hb'⟩
      · simp only [if_neg hit]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha',hit⟩
    · intro a ha b hb eq
      have aoff := (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha).2.1).2
      have boff := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hb).2.1).2
      by_cases x : dst a ∈ B <;> by_cases y : dst b ∈ B
      · simp only [if_pos x,if_pos y] at eq
        exact Subtype.ext (Prod.ext (congrArg dst eq) (congrArg src eq))
      · simp only [if_pos x,if_neg y] at eq
        exact (boff (congrArg src eq ▸ x)).elim
      · simp only [if_neg x,if_pos y] at eq
        exact (aoff ((congrArg src eq).symm ▸ y)).elim
      · simpa only [if_neg x,if_neg y] using eq
  have splitA : (∑ v ∈ T, f v) + (∑ v ∈ A ∩ B, f v) = ∑ v ∈ A, f v := by
    rw [← Finset.sum_union (Finset.disjoint_left.mpr fun v ht hi =>
      (Finset.mem_sdiff.mp ht).2 (Finset.mem_inter.mp hi).2)]
    congr 1
    ext v
    by_cases a : v ∈ A <;> by_cases b : v ∈ B <;> simp [a,b]
  have splitB : (∑ v ∈ S, f v) + (∑ v ∈ A ∩ B, f v) = ∑ v ∈ B, f v := by
    rw [← Finset.sum_union (Finset.disjoint_left.mpr fun v hs hi =>
      (Finset.mem_sdiff.mp hs).2 (Finset.mem_inter.mp hi).1)]
    congr 1
    ext v
    by_cases a : v ∈ A <;> by_cases b : v ∈ B <;> simp [a,b]
  omega

/-- The disjoint-set inequalities suffice for symmetric half-integral
edge weights with the prescribed incident sums. Nonedges have weight zero. -/
theorem exists_half_integral_factor {V : Type*} [Fintype V] (G : SimpleGraph V) (f : V → ℕ)
    (criterion : ∀ S T : Finset V, Disjoint S T →
      (∑ v ∈ T, f v) ≤ (∑ v ∈ S, f v) +
        ∑ v ∈ T, (G.neighborSet v ∩ (↑S : Set V)ᶜ).ncard) :
    ∃ w : V → V → ℚ, (∀ u v, w u v = w v u) ∧
      (∀ u v, ¬ G.Adj u v → w u v = 0) ∧
      (∀ u v, w u v = 0 ∨ w u v = 1/2 ∨ w u v = 1) ∧
      (∀ v, ∑ u, w v u = f v) := by
  classical
  obtain ⟨D,deg⟩ := exists_balanced_arcs (E := Arc G) src dst f
    (arc_cut_of_disjoint_inequalities G f criterion)
  let pick (u v : V) : ℕ := if ∃ e ∈ D, e.val = (u,v) then 1 else 0
  have row (v : V) : (∑ u, pick v u) = f v := by
    rw [← (deg v).1]
    have same : (Finset.univ.filter fun u => ∃ e ∈ D, e.val = (v,u)) =
        (D.filter fun e => src e = v).image dst := by
      ext u
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
      constructor
      · rintro ⟨e,he,h⟩
        exact ⟨e,⟨he,congrArg Prod.fst h⟩,congrArg Prod.snd h⟩
      · rintro ⟨e,⟨he,h⟩,eq⟩
        exact ⟨e,he,Prod.ext h eq⟩
    have inject : Set.InjOn dst (↑(D.filter fun e => src e = v) : Set (Arc G)) := by
      intro a ha b hb eq
      exact Subtype.ext (Prod.ext ((Finset.mem_filter.mp ha).2.trans
        (Finset.mem_filter.mp hb).2.symm) eq)
    rw [show (∑ u, pick v u) = _ from Finset.sum_boole _ _,same,
      Finset.card_image_of_injOn inject]
    rfl
  have col (v : V) : (∑ u, pick u v) = f v := by
    rw [← (deg v).2]
    have same : (Finset.univ.filter fun u => ∃ e ∈ D, e.val = (u,v)) =
        (D.filter fun e => dst e = v).image src := by
      ext u
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
      constructor
      · rintro ⟨e,he,h⟩
        exact ⟨e,⟨he,congrArg Prod.snd h⟩,congrArg Prod.fst h⟩
      · rintro ⟨e,⟨he,h⟩,eq⟩
        exact ⟨e,he,Prod.ext eq h⟩
    have inject : Set.InjOn src (↑(D.filter fun e => dst e = v) : Set (Arc G)) := by
      intro a ha b hb eq
      exact Subtype.ext (Prod.ext eq ((Finset.mem_filter.mp ha).2.trans
        (Finset.mem_filter.mp hb).2.symm))
    rw [show (∑ u, pick u v) = _ from Finset.sum_boole _ _,same,
      Finset.card_image_of_injOn inject]
    rfl
  let w (u v : V) := ((pick u v : ℚ) + pick v u) / 2
  refine ⟨w,fun u v => by simp [w,add_comm],?_,?_,?_⟩
  · intro u v off
    have zero (a b : V) (h : ¬ G.Adj a b) : pick a b = 0 := by
      apply if_neg
      rintro ⟨e,_,eq⟩
      have edge : G.Adj e.val.1 e.val.2 := e.property
      rw [eq] at edge
      exact h edge
    simp [w,zero u v off,zero v u (fun edge => off edge.symm)]
  · intro u v
    unfold w pick
    split_ifs <;> norm_num
  · intro v
    change (∑ u, ((pick v u : ℚ) + pick u v) / 2) = (f v : ℚ)
    rw [← Finset.sum_div,Finset.sum_add_distrib, ← Nat.cast_sum, ← Nat.cast_sum,row,col]
    ring

end Erdos64.ShortCycleReductions
