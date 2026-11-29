import Erdos64.ApexLabelClassification

namespace Erdos64.EightNeighborApex
open ShortCycleReductions
open scoped Classical
universe u
variable {U W : Type u}

def InLabelBlock (i : Fin 4) (l : Label) : Prop :=
  l = {i} ∨ l = Finset.univ.erase i

private theorem block_unique : ∀ (i j : Fin 4) (l : Label),
    InLabelBlock i l → l ∈ ({Finset.univ,{j},Finset.univ.erase j} : Finset Label) → i = j := by
  unfold InLabelBlock
  decide

/-- Realize a label block by pairs of opposite labels at its unmarked
columns. Its only missing incidence at a marked column is a single
vertex of complementary label at its own named column. -/
theorem label_block_routes (N : W → Finset U) (mark : W → Prop)
    (name : Fin 4 ≃ {w // mark w}) (label : U → Label)
    (sizes : ∀ w, (N w).card = if mark w then 2 else 3)
    (marked : ∀ i, (N (name i).val).image label = {Finset.univ,Finset.univ.erase i})
    (unmarked : ∀ w, ¬ mark w → ∃ j : Fin 4,
      (N w).image label = {Finset.univ,{j},Finset.univ.erase j}) (i : Fin 4) :
    let A := {u // InLabelBlock i (label u)}
    let B := {w // (N w).image label = {Finset.univ,{i},Finset.univ.erase i}}
    ∃ (lost : A) (ends : B → A × A),
      (∀ w : B, label (ends w).1.val = {i} ∧ label (ends w).2.val = Finset.univ.erase i) ∧
      (∀ (a : A) (w : B), a ∈ Sym2.mk (ends w) ↔ a.val ∈ N w.val) ∧
      (∀ (a : A) (w : W), a.val ∈ N w →
        (N w).image label = {Finset.univ,{i},Finset.univ.erase i} ∨
        (a = lost ∧ w = (name i).val)) ∧ lost.val ∈ N (name i).val := by
  classical
  let A := {u // InLabelBlock i (label u)}
  let triple (j : Fin 4) : Finset Label := {Finset.univ,{j},Finset.univ.erase j}
  let B := {w // (N w).image label = triple i}
  have ct : ∀ j, (triple j).card = 3 := by dsimp [triple]; decide
  have cp : ∀ j : Fin 4, ({Finset.univ,Finset.univ.erase j} : Finset Label).card = 2 := by decide
  have inj (w : W) : Set.InjOn label (N w) := by
    apply Finset.card_image_iff.mp
    rw [sizes]
    split_ifs with h
    · let m : {w // mark w} := ⟨w,h⟩
      have eq := marked (name.symm m)
      rw [name.apply_symm_apply] at eq
      exact eq ▸ cp _
    · obtain ⟨j,hj⟩ := unmarked w h
      exact hj ▸ ct j
  obtain ⟨p,hp,lp⟩ := Finset.mem_image.mp (show Finset.univ.erase i ∈ (N (name i).val).image label by
    rw [marked]; simp)
  let lost : A := ⟨p,Or.inr lp⟩
  have pick (w : B) : ∃ a ∈ N w.val, label a = {i} := Finset.mem_image.mp (w.property.symm ▸ (by simp [triple]))
  have pick' (w : B) : ∃ b ∈ N w.val, label b = Finset.univ.erase i :=
    Finset.mem_image.mp (w.property.symm ▸ (by simp [triple]))
  choose a ha la using pick
  choose b hb lb using pick'
  let ends (w : B) : A × A := (⟨a w,Or.inl (la w)⟩,⟨b w,Or.inr (lb w)⟩)
  refine ⟨lost,ends,fun w => ⟨la w,lb w⟩,?_,?_,hp⟩
  · intro v w
    rw [Sym2.mem_iff]
    constructor
    · rintro (rfl|rfl)
      · exact ha w
      · exact hb w
    · intro h
      rcases v.property with hv|hv
      · exact Or.inl (Subtype.ext (inj w.val h (ha w) (hv.trans (la w).symm)))
      · exact Or.inr (Subtype.ext (inj w.val h (hb w) (hv.trans (lb w).symm)))
  · intro v w h
    have hit := Finset.mem_image_of_mem label h
    by_cases mw : mark w
    · let m : {w // mark w} := ⟨w,mw⟩
      let j := name.symm m
      have eq : (name j).val = w := congrArg Subtype.val (name.apply_symm_apply m)
      rw [← eq,marked] at hit
      have inTriple : label v.val ∈ triple j := by
        simp only [Finset.mem_insert,Finset.mem_singleton,triple] at hit ⊢
        tauto
      have ij := block_unique i j _ v.property inTriple
      subst j
      right
      have atI : (name i).val = w := ij.symm ▸ eq
      have lv : label v.val = Finset.univ.erase i := by
        have rule : ∀ (k : Fin 4) (l : Label), InLabelBlock k l →
            l ∈ ({Finset.univ,Finset.univ.erase k} : Finset Label) → l = Finset.univ.erase k := by
          unfold InLabelBlock
          decide
        exact rule i _ v.property (ij.symm ▸ hit)
      refine ⟨Subtype.ext (inj w h (atI ▸ hp) (lv.trans lp.symm)),atI.symm⟩
    · obtain ⟨j,hj⟩ := unmarked w mw
      have ij := block_unique i j _ v.property (hj ▸ hit)
      exact Or.inl (ij.symm ▸ hj)

/-- The four label blocks are disjoint on the carrier shore, so one
contains at most one of the four marked carriers. -/
theorem exists_block_with_one_mark_or_less (label : U → Label) (T : Finset U) (four : T.card = 4) :
    ∃ i : Fin 4, (T.filter fun u => InLabelBlock i (label u)).card ≤ 1 := by
  classical
  let D (i : Fin 4) := T.filter fun u => InLabelBlock i (label u)
  have dis : (Finset.univ : Finset (Fin 4)).toSet.PairwiseDisjoint D := by
    intro i _ j _ diff
    apply Finset.disjoint_left.mpr
    intro u hi hj
    have mem : label u ∈ ({Finset.univ,{j},Finset.univ.erase j} : Finset Label) := by
      rcases (Finset.mem_filter.mp hj).2 with h|h <;> simp [h]
    exact diff (block_unique i j _ (Finset.mem_filter.mp hi).2 mem)
  have subset : Finset.univ.biUnion D ⊆ T := by
    intro u hu
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hu
    exact (Finset.mem_filter.mp hi).1
  have cap := Finset.card_le_card subset
  rw [Finset.card_biUnion dis,four] at cap
  by_contra! all
  have lower := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 4)))
    (f := fun _ => 2) (g := fun i => (D i).card) (fun i _ => all i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at lower
  omega

end Erdos64.EightNeighborApex
