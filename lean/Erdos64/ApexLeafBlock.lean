import Erdos64.ApexSeriesParallel

/-! The minimum-degree condition and the leaf-block attachment control the marks. -/

namespace Erdos64.ApexSeriesParallel

open SimpleGraph

variable {V : Type*} {H : SimpleGraph V}

/-- A piece of an induced leaf block. Further gluing can add edges only at its terminals. -/
structure BlockPiece (H : SimpleGraph V) (B : Set V) where
  vertices : Set V
  subset_block : vertices ⊆ B
  left : vertices
  right : vertices
  internal_closed : ∀ u : vertices, u ≠ left → u ≠ right →
    ∀ v ∈ B, H.Adj u v → v ∈ vertices

def Network.leftVertex (N : Network) : N.carrier := ⟨0, by
  change 0 < N.internal + 2
  omega⟩

def Network.rightVertex (N : Network) : N.carrier := ⟨1, by
  change 1 < N.internal + 2
  omega⟩

/-- A labeling of an induced piece, with its prescribed terminals. -/
structure BlockPiece.Presentation {B : Set V} (P : BlockPiece H B) (N : Network) where
  bounded : N.Bounded
  label : N.graph.induce N.carrier ≃g H.induce P.vertices
  left_eq : label N.leftVertex = P.left
  right_eq : label N.rightVertex = P.right

def BlockPiece.Presents {B : Set V} (P : BlockPiece H B) (N : Network) : Prop :=
  Nonempty (P.Presentation N)

private theorem Network.mem_neighbors_of_adj {N : Network} {u v : Nat}
    (h : N.graph.Adj u v) : v ∈ N.neighbors u := by
  rcases h.2 with he | he
  · exact List.mem_filterMap.mpr ⟨(u, v), he, by simp⟩
  · exact List.mem_filterMap.mpr ⟨(v, u), he, by simp [h.1.symm]⟩

private theorem BlockPiece.Presentation.adj_apex_of_small {B : Set V} {P : BlockPiece H B}
    {N : Network} (p : P.Presentation N) {x : V} (u : N.carrier)
    (hmin : 3 ≤ (H.neighborSet (p.label u : V)).ncard)
    (hclosed : ∀ v, H.Adj (p.label u : V) v → v ≠ x → v ∈ P.vertices)
    (hsmall : (N.neighbors u).length ≤ 2) : H.Adj x (p.label u : V) := by
  classical
  by_contra hnot
  let label : Nat → V := fun w => if hw : w ∈ N.carrier then p.label ⟨w, hw⟩ else x
  let S : Set Nat := (↑(N.neighbors u).toFinset : Set Nat)
  have hs (v : V) (hv : H.Adj (p.label u : V) v) : v ∈ label '' S := by
    have hvx : v ≠ x := fun he => hnot (he ▸ hv.symm)
    let v' : P.vertices := ⟨v, hclosed v hv hvx⟩
    let w := p.label.symm v'
    have he : p.label w = v' := p.label.apply_symm_apply v'
    have hadj : (N.graph.induce N.carrier).Adj u w := by
      apply p.label.map_adj_iff.mp
      rw [he]
      exact hv
    refine ⟨w, List.mem_toFinset.mpr (N.mem_neighbors_of_adj hadj), ?_⟩
    simpa [label, w.property] using congrArg Subtype.val he
  have hle : (H.neighborSet (p.label u : V)).ncard ≤ S.ncard :=
    (Set.ncard_le_ncard hs (Set.toFinite _)).trans
    (Set.ncard_image_le (s := S) (f := label))
  have hS : S.ncard ≤ (N.neighbors u).length :=
    (Set.ncard_coe_finset _).le.trans (List.toFinset_card_le _)
  omega

private def BlockPiece.Presentation.copy {B : Set V} {P : BlockPiece H B} {N : Network}
    (p : P.Presentation N) : (N.graph.induce N.carrier).Copy H :=
  ((SimpleGraph.Embedding.induce P.vertices).comp p.label.toEmbedding).toCopy

private theorem BlockPiece.Presentation.apex_avoid {B : Set V} {P : BlockPiece H B}
    {N : Network} (p : P.Presentation N) {x : V} (hx : x ∉ B) : x ∉ Set.range p.copy := by
  rintro ⟨u, rfl⟩
  exact hx (P.subset_block (p.label u).property)

/-- Every marked internal label maps to an apex neighbor. Its piece preserves all block
neighbors, and the only vertex that can have external neighbors is the block attachment. -/
theorem BlockPiece.Presentation.realized {B : Set V} {P : BlockPiece H B} {N : Network}
    (p : P.Presentation N) {x a : V} (hx : x ∉ B)
    (hmin : ∀ v ∈ B, 3 ≤ (H.neighborSet v).ncard)
    (hclosed : ∀ u ∈ B, u ≠ a → ∀ v, H.Adj u v → v ≠ x → v ∈ B)
    (ha : ∀ u : P.vertices, (u : V) = a → u = P.left ∨ u = P.right) :
    N.Realized H x := by
  refine ⟨p.bounded, p.copy, p.apex_avoid hx, ?_⟩
  intro u hu
  obtain ⟨hint, hsmall⟩ := Bool.and_eq_true_iff.mp hu
  have htwo : 2 ≤ (u : Nat) := by simpa using hint
  have hlen : (N.neighbors u).length = 2 := by simpa using hsmall
  have hnleft : p.label u ≠ P.left := by
    rw [← p.left_eq]
    intro he
    have he' : (u : Nat) = 0 := congrArg Subtype.val (p.label.injective he)
    omega
  have hnright : p.label u ≠ P.right := by
    rw [← p.right_eq]
    intro he
    have he' : (u : Nat) = 1 := congrArg Subtype.val (p.label.injective he)
    omega
  have huB := P.subset_block (p.label u).property
  have hna : (p.label u : V) ≠ a := fun he => (ha _ he).elim hnleft hnright
  exact p.adj_apex_of_small u (hmin _ huB)
    (fun v hv hvx => P.internal_closed (p.label u) hnleft hnright v
      (hclosed _ huB hna v hv hvx) hv) hlen.le

/-- If the attachment lies in a piece it is automatically a terminal when it has a
neighbor in the block outside that piece. -/
theorem BlockPiece.attachment_terminal_of_missing_neighbor {B : Set V}
    (P : BlockPiece H B) {a z : V} (hz : z ∈ B) (haz : H.Adj a z)
    (hzP : z ∉ P.vertices) (u : P.vertices) (hu : (u : V) = a) :
    u = P.left ∨ u = P.right := by
  by_contra h
  push Not at h
  exact hzP (P.internal_closed u h.1 h.2 z hz (hu ▸ haz))

/-- The whole block as a piece, rooted at an edge incident to the attachment. -/
def BlockPiece.root (H : SimpleGraph V) (B : Set V) (a b : B) : BlockPiece H B :=
  ⟨B, Set.Subset.rfl, a, b, fun _ _ _ _ hv _ => hv⟩

private theorem BlockPiece.Presentation.root_direct {B : Set V} {a b : B} {N : Network}
    (p : (BlockPiece.root H B a b).Presentation N) (hab : H.Adj a b) : N.direct := by
  have h : (N.graph.induce N.carrier).Adj N.leftVertex N.rightVertex := by
    apply p.label.map_adj_iff.mp
    rw [p.left_eq, p.right_eq]
    exact hab
  exact List.contains_iff.mpr (N.mem_neighbors_of_adj h)

private theorem BlockPiece.Presentation.root_nontrivial {B : Set V} {a b : B} {N : Network}
    (p : (BlockPiece.root H B a b).Presentation N) (hsize : 3 ≤ B.ncard) :
    0 < N.internal := by
  have he := Nat.card_congr p.label.toEquiv
  change Nat.card N.carrier = Nat.card B at he
  let e : N.carrier ≃ Fin (N.internal + 2) :=
    ⟨fun w => ⟨w, w.property⟩, fun w => ⟨w, w.isLt⟩, fun _ => rfl, fun _ => rfl⟩
  have hc : Nat.card N.carrier = N.internal + 2 := (Nat.card_congr e).trans (Nat.card_fin _)
  change 3 ≤ Nat.card B at hsize
  omega

private theorem triangle_neighbors_length (u : triangle.carrier) :
    (triangle.neighbors u).length ≤ 2 := by
  have hu := u.property
  change (u : Nat) < 3 at hu
  have he : (u : Nat) = 0 ∨ (u : Nat) = 1 ∨ (u : Nat) = 2 := by omega
  rcases he with he | he | he <;> rw [he] <;> decide

/-- A rooted leaf block admitting a series-parallel decomposition forces a four- or
eight-cycle. Each piece has all block neighbors at its interior vertices, and contains
the attachment only at a terminal. -/
theorem apex_cycle_of_leaf_block {B : Set V} {x : V} (a b : B) (hab : H.Adj a b)
    (hx : x ∉ B) (hsize : 3 ≤ B.ncard)
    (hmin : ∀ v ∈ B, 3 ≤ (H.neighborSet v).ncard)
    (hclosed : ∀ u ∈ B, u ≠ (a : V) → ∀ v, H.Adj u v → v ≠ x → v ∈ B)
    (hd : Decomposition (fun (P : BlockPiece H B) N =>
      (∀ u : P.vertices, (u : V) = a → u = P.left ∨ u = P.right) ∧ P.Presents N)
      (BlockPiece.root H B a b)) : HasCycleLength H 4 ∨ HasCycleLength H 8 := by
  apply hd.apex_cycle_of_root
  · rintro P N ⟨ha, ⟨p⟩⟩
    exact p.realized hx hmin hclosed ha
  · rintro N ⟨_, ⟨p⟩⟩
    exact ⟨p.root_direct hab, p.root_nontrivial hsize⟩
  · rintro ⟨_, ⟨p⟩⟩
    refine ⟨p.copy, p.apex_avoid hx, ?_⟩
    intro u v huv
    have marked (w : triangle.carrier) (hw : (p.label w : V) ≠ a) :
        H.Adj x (p.copy w) :=
      p.adj_apex_of_small w (hmin _ (p.label w).property)
        (hclosed _ (p.label w).property hw) (triangle_neighbors_length w)
    by_cases hu : (p.label u : V) = a
    · exact Or.inr (marked v (fun hv => huv (p.label.injective (Subtype.ext (hu.trans hv.symm)))))
    · exact Or.inl (marked u hu)

end Erdos64.ApexSeriesParallel
