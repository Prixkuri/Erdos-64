import Erdos64.ThetaPortPartition
import Erdos64.ThetaPortSplit

namespace Erdos64
open SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The neighbors assigned to the distinct copies of one vertex. -/
structure PortGrouping (v : V) (L : ℕ) where
  parts : Finset (Finset V)
  apart : (parts : Set (Finset V)).PairwiseDisjoint id
  cover : parts.biUnion id = G.neighborFinset v
  low : G.degree v ≤ 2 → parts = {G.neighborFinset v}
  high : 3 ≤ G.degree v → ∀ A ∈ parts, 3 ≤ A.card ∧ A.card ≤ 6
  protects : ∀ {a} (C : G.Walk a a), C.IsCycle → C.length ≤ L → v ∈ C.support →
    ∃ A ∈ parts, (C.toSubgraph.neighborSet v).toFinset ⊆ A

theorem exists_port_grouping (v : V) (L : ℕ) (free : ∀ T : Theta G, 2*L-1 < T.size) :
    Nonempty (PortGrouping G v L) := by
  classical
  by_cases low : G.degree v ≤ 2
  · refine ⟨⟨{G.neighborFinset v}, by simp, by simp, fun _ => rfl, ?_, ?_⟩⟩
    · intro h; omega
    · intro a C hc cl hv
      refine ⟨_,Finset.mem_singleton_self _,?_⟩
      intro w hw
      simp only [Set.mem_toFinset] at hw
      exact (G.mem_neighborFinset ..).mpr (C.toSubgraph.adj_sub hw)
  obtain ⟨B,size,dis,cover,cycle⟩ := exists_short_cycle_port_partition v L free
  have total : 3 ≤ (B.toList.map Finset.card).sum := by
    have h : B.toList.toFinset = B := by simp
    have count := Finset.card_biUnion dis
    simp only [id_eq] at count
    rw [← List.sum_toFinset Finset.card B.nodup_toList,h, ← count,cover,
      card_neighborFinset_eq_degree]
    omega
  obtain ⟨gs,flat,bounds⟩ := partition_port_blocks Finset.card B.toList
    (fun b hb => size b (Finset.mem_toList.mp hb)) total
  have nodup := List.nodup_flatten.mp (flat ▸ B.nodup_toList : gs.flatten.Nodup)
  let group (g : List (Finset V)) := g.toFinset.biUnion id
  have inside {g : List (Finset V)} (hg : g ∈ gs) {b : Finset V} (hb : b ∈ g) : b ∈ B := by
    apply Finset.mem_toList.mp
    rw [← flat]
    exact List.mem_flatten.mpr ⟨g,hg,hb⟩
  have belongs {b : Finset V} (hb : b ∈ B) : ∃ g ∈ gs, b ∈ g := by
    apply List.mem_flatten.mp
    rw [flat]
    exact Finset.mem_toList.mpr hb
  have sz {g : List (Finset V)} (hg : g ∈ gs) : (group g).card = (g.map Finset.card).sum := by
    change (g.toFinset.biUnion id).card = _
    rw [Finset.card_biUnion (dis.subset (fun b hb => inside hg (List.mem_toFinset.mp hb)))]
    simpa only [id_eq] using List.sum_toFinset Finset.card (nodup.1 g hg)
  let parts := gs.toFinset.image group
  have part {g : List (Finset V)} (hg : g ∈ gs) : group g ∈ parts :=
    Finset.mem_image.mpr ⟨g,List.mem_toFinset.mpr hg,rfl⟩
  have subset_group {b : Finset V} {g : List (Finset V)} (hb : b ∈ g) : b ⊆ group g :=
    fun _ hw => Finset.mem_biUnion.mpr ⟨b,List.mem_toFinset.mpr hb,hw⟩
  refine ⟨⟨parts,?_,?_,fun h => (low h).elim,?_,?_⟩⟩
  · intro A hA D hD ne
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hD
    have h₁ := List.mem_toFinset.mp hg
    have h₂ := List.mem_toFinset.mp hk
    have sep := nodup.2.forall (fun _ _ h => h.symm) h₁ h₂ (fun e => ne (congrArg group e))
    apply Finset.disjoint_left.mpr
    intro w hw hw'
    obtain ⟨b,hb,h⟩ := Finset.mem_biUnion.mp hw
    obtain ⟨c,hc,h'⟩ := Finset.mem_biUnion.mp hw'
    have hb' := List.mem_toFinset.mp hb
    have hc' := List.mem_toFinset.mp hc
    exact Finset.disjoint_left.mp (dis (inside h₁ hb') (inside h₂ hc')
      (fun e => List.disjoint_left.mp sep hb' (e ▸ hc'))) h h'
  · rw [← cover]
    ext w
    constructor
    · intro hw
      obtain ⟨A,hA,h⟩ := Finset.mem_biUnion.mp hw
      obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨b,hb,mem⟩ := Finset.mem_biUnion.mp h
      exact Finset.mem_biUnion.mpr ⟨b,inside (List.mem_toFinset.mp hg) (List.mem_toFinset.mp hb),mem⟩
    · intro hw
      obtain ⟨b,hb,h⟩ := Finset.mem_biUnion.mp hw
      obtain ⟨g,hg,bg⟩ := belongs hb
      exact Finset.mem_biUnion.mpr ⟨group g,part hg,subset_group bg h⟩
  · intro _ A hA
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hA
    rw [sz (List.mem_toFinset.mp hg)]
    exact bounds g (List.mem_toFinset.mp hg)
  · intro a C hc cl hv
    obtain ⟨g,hg,bg⟩ := belongs (cycle C hc cl hv)
    exact ⟨_,part hg,subset_group bg⟩

namespace PortGrouping
variable {G} {v : V} {L : ℕ}

private theorem contains (A : PortGrouping G v L) {w} (e : G.Adj v w) :
    ∃ i : ↥A.parts, w ∈ i.val := by
  have h := (G.mem_neighborFinset v w).mpr e
  rw [← A.cover] at h
  obtain ⟨b,hb,hw⟩ := Finset.mem_biUnion.mp h
  exact ⟨⟨b,hb⟩,hw⟩

noncomputable def owner (A : PortGrouping G v L) {w} (e : G.Adj v w) : ↥A.parts :=
  (A.contains e).choose

theorem owner_eq (A : PortGrouping G v L) {w} (e : G.Adj v w) (i : ↥A.parts) :
    A.owner e = i ↔ w ∈ i.val := by
  have h : w ∈ (A.owner e).val := (A.contains e).choose_spec
  refine ⟨fun eq => eq ▸ h,fun hw => ?_⟩
  by_contra ne
  exact Finset.disjoint_left.mp (A.apart (A.owner e).property i.property
    (fun he => ne (Subtype.ext he))) h hw

private theorem part_adj (A : PortGrouping G v L) (i : ↥A.parts) {w} (hw : w ∈ i.val) :
    G.Adj v w := by
  apply (G.mem_neighborFinset v w).mp
  rw [← A.cover]
  exact Finset.mem_biUnion.mpr ⟨i.val,i.property,hw⟩

noncomputable def fiberEquiv (A : PortGrouping G v L) (i : ↥A.parts) :
    {w : G.neighborSet v // A.owner w.property = i} ≃ ↥i.val where
  toFun w := ⟨w.val.val,(A.owner_eq _ i).mp w.property⟩
  invFun w := ⟨⟨w.val,A.part_adj i w.property⟩,(A.owner_eq _ i).mpr w.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem same_owner_on_cycle (A : PortGrouping G v L) (C : G.Walk v v)
    (hc : C.IsCycle) (cl : C.length ≤ L) :
    A.owner (C.adj_snd hc.not_nil) = A.owner (C.adj_penultimate hc.not_nil).symm := by
  obtain ⟨b,hb,sub⟩ := A.protects C hc cl C.start_mem_support
  have ends := hc.neighborSet_toSubgraph_endpoint
  have first : C.snd ∈ b := sub (by simp [ends])
  have last : C.penultimate ∈ b := sub (by simp [ends])
  exact ((A.owner_eq _ ⟨b,hb⟩).mpr first).trans ((A.owner_eq _ ⟨b,hb⟩).mpr last).symm

end PortGrouping

/-- Choose the port partitions simultaneously, including the singleton part
for every isolated or low-degree vertex. -/
noncomputable def shortCycleGroups (L : ℕ) (free : ∀ T : Theta G, 2*L-1 < T.size)
    (v : V) : PortGrouping G v L := (exists_port_grouping G v L free).some

namespace PortGrouping
variable {G} {L : ℕ} (A : ∀ v, PortGrouping G v L)

noncomputable def assignment {v w : V} (e : G.Adj v w) : ↥(A v).parts := (A v).owner e

theorem degree_eq (v : V) (i : ↥(A v).parts) :
    (portSplit (assignment A)).degree ⟨v,i⟩ = i.val.card := by
  rw [degree_copy]
  exact (Nat.card_congr ((A v).fiberEquiv i)).trans (by simp)

theorem low_copies {v : V} (low : G.degree v ≤ 2) :
    Fintype.card ↥(A v).parts = 1 := by simp [(A v).low low]

theorem low_degree_eq {v : V} (low : G.degree v ≤ 2) (i : ↥(A v).parts) :
    (portSplit (assignment A)).degree ⟨v,i⟩ = G.degree v := by
  have h := i.property
  have eq := congrArg (fun s : Finset (Finset V) => i.val ∈ s) ((A v).low low)
  have h := Finset.mem_singleton.mp (eq.mp h)
  rw [degree_eq, h, card_neighborFinset_eq_degree]

theorem high_copy_degrees {v : V} (high : 3 ≤ G.degree v) (i : ↥(A v).parts) :
    3 ≤ (portSplit (assignment A)).degree ⟨v,i⟩ ∧ (portSplit (assignment A)).degree ⟨v,i⟩ ≤ 6 := by
  rw [degree_eq]
  exact (A v).high high i.val i.property

theorem bounded_degree (u : Σ v, ↥(A v).parts) : (portSplit (assignment A)).degree u ≤ 6 := by
  obtain ⟨v,i⟩ := u
  by_cases low : G.degree v ≤ 2
  · rw [low_degree_eq A low]; omega
  · exact (high_copy_degrees A (by omega) i).2

theorem paths_project {u v : Σ w, ↥(A w).parts} (p : (portSplit (assignment A)).Walk u v)
    (hp : p.IsPath) (hl : p.length ≤ L) : (p.map (portProjection (assignment A))).IsPath := by
  apply portSplit_short_paths _ _ _ p hp hl
  exact fun {x} => (A x).same_owner_on_cycle

theorem order_bounds :
    Fintype.card V ≤ Fintype.card (Σ v, ↥(A v).parts) ∧
    3 * Fintype.card (Σ v, ↥(A v).parts) ≤ 3 * Fintype.card V + 2 * G.edgeFinset.card := by
  classical
  have has (v : V) : (A v).parts.Nonempty := by
    by_cases low : G.degree v ≤ 2
    · rw [(A v).low low]; simp
    obtain ⟨w,hw⟩ := Finset.card_pos.mp (show 0 < (G.neighborFinset v).card by
      rw [card_neighborFinset_eq_degree]; omega)
    rw [← (A v).cover] at hw
    obtain ⟨b,hb,_⟩ := Finset.mem_biUnion.mp hw
    exact ⟨b,hb⟩
  let pick (v : V) : ↥(A v).parts := ⟨(has v).choose,(has v).choose_spec⟩
  refine ⟨Fintype.card_le_of_injective (fun v => Sigma.mk v (pick v)) (fun _ _ h => congrArg Sigma.fst h),?_⟩
  apply card_portSplit_le (assignment A)
  intro v
  by_cases low : G.degree v ≤ 2
  · exact Or.inl (low_copies A low).le
  · exact Or.inr (fun i => (high_copy_degrees A (by omega) i).1)

theorem marked_path_projects (marks : Set V)
    (low : ∀ v ∈ marks, G.degree v ≤ 2)
    {a b : Σ v, ↥(A v).parts} (ha : a.1 ∈ marks) (ne : a ≠ b)
    (p : (portSplit (assignment A)).Walk a b) (hp : p.IsPath) (len : p.length ≤ L) :
    a.1 ≠ b.1 ∧ (p.map (portProjection (assignment A))).IsPath ∧
      (p.map (portProjection (assignment A))).length = p.length := by
  refine ⟨?_,paths_project A p hp len,Walk.length_map ..⟩
  obtain ⟨x,i⟩ := a
  obtain ⟨y,j⟩ := b
  intro eq
  change x = y at eq
  subst y
  have card := low_copies A (low x ha)
  have one := Fintype.card_le_one_iff.mp card.le i j
  exact ne (congrArg (Sigma.mk x) one)

end PortGrouping
end Erdos64
