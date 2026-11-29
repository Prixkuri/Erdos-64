import Erdos64.GraphRouting
import Mathlib.Combinatorics.SimpleGraph.Connectivity.WalkDecomp

namespace Erdos64
open SimpleGraph
variable {V W : Type*} {H : SimpleGraph W} {G : SimpleGraph V}

/-- A short path that projects onto a simple cycle must close at the same
copy of its base vertex. Splitting the ports of every short cycle together
is used to supply this hypothesis. -/
def ShortCyclesClose (f : H →g G) (L : ℕ) : Prop :=
  ∀ {a b : W} (p : H.Walk a b) (eq : f b = f a), p.length ≤ L →
    ((p.map f).copy rfl eq).IsCycle → b = a

theorem short_path_projects_to_path (f : H →g G) (L : ℕ)
    (localInj : ∀ a, Set.InjOn f (H.neighborSet a)) (close : ShortCyclesClose f L)
    {a b : W} (p : H.Walk a b) (simple : p.IsPath) (short : p.length ≤ L) :
    (p.map f).IsPath := by
  classical
  induction p with
  | nil => simp
  | @cons a v b e q ih =>
    have len : q.length + 1 ≤ L := short
    have qs := ih simple.of_cons (by omega)
    rw [Walk.map_cons, Walk.cons_isPath_iff]
    refine ⟨qs,?_⟩
    rw [Walk.support_map]
    rintro ha
    obtain ⟨z,hz,eq⟩ := List.mem_map.mp ha
    have ne : z ≠ a := fun h => ((Walk.cons_isPath_iff ..).mp simple).2 (h ▸ hz)
    let pre := q.takeUntil z hz
    have pl : pre.length ≤ q.length := q.length_takeUntil_le hz
    have p2 : 2 ≤ pre.length := by
      by_contra! small
      rcases (show pre.length = 0 ∨ pre.length = 1 by omega) with zero | one
      · have vz : v = z := Walk.eq_of_length_eq_zero zero
        exact (f.map_adj e).ne ((congrArg f vz).trans eq).symm
      · exact ne (localInj v (Walk.adj_of_length_eq_one one) e.symm eq)
    have ps : (pre.map f).IsPath := by
      have h := congrArg (Walk.map f) (q.take_spec hz)
      rw [Walk.map_append] at h
      exact Walk.IsPath.of_append_left (h ▸ qs : ((pre.map f).append ((q.dropUntil z hz).map f)).IsPath)
    let r := (pre.map f).copy rfl eq
    have rs : r.IsPath := (Walk.isPath_copy ..).mpr ps
    have rl : 2 ≤ r.length := by simpa [r] using p2
    have cyc : (Walk.cons (f.map_adj e) r).IsCycle :=
      (Walk.cons_isCycle_iff ..).mpr ⟨rs,HighEvenGirth.end_edge_not_mem_of_length r rs rl⟩
    apply ne (close (Walk.cons e pre) eq (by simp; omega) ?_)
    simpa only [Walk.map_cons, Walk.copy_cons] using cyc

/-- The projection is injective on any vertex set whose pairs can be joined
by simple paths of length at most the tested scale. -/
theorem injOn_of_short_connections (f : H →g G) (L : ℕ)
    (localInj : ∀ a, Set.InjOn f (H.neighborSet a)) (close : ShortCyclesClose f L)
    (S : Set W) (paths : ∀ a ∈ S, ∀ b ∈ S, ∃ p : H.Walk a b, p.IsPath ∧ p.length ≤ L) :
    Set.InjOn f S := by
  intro a ha b hb eq
  obtain ⟨p,hp,hl⟩ := paths a ha b hb
  have simple := short_path_projects_to_path f L localInj close p hp hl
  let q := (p.map f).copy rfl eq.symm
  have qs : q.IsPath := (Walk.isPath_copy ..).mpr simple
  have zero := (Walk.isPath_iff_eq_nil q).mp qs
  apply Walk.eq_of_length_eq_zero (p := p)
  simpa [q] using congrArg Walk.length zero

/-- A finite connected subgraph with at most L edges projects injectively on
its entire vertex set, including pairs that do not lie on a prescribed route. -/
theorem injective_on_small_connected_graph (f : H →g G) (L : ℕ)
    (localInj : ∀ a, Set.InjOn f (H.neighborSet a)) (close : ShortCyclesClose f L)
    {U : Type*} [Fintype U] (J : SimpleGraph U) [DecidableRel J.Adj]
    (connected : J.Connected) (small : J.edgeFinset.card ≤ L)
    (embed : J →g H) (inj : Function.Injective embed) : Function.Injective (f.comp embed) := by
  classical
  intro a b eq
  obtain ⟨p,hp,_⟩ := (connected a b).exists_path_of_dist
  have sub : p.edges.toFinset ⊆ J.edgeFinset := by
    intro e he
    exact J.mem_edgeFinset.mpr (p.edges_subset_edgeSet (List.mem_toFinset.mp he))
  have len := (Finset.card_le_card sub).trans small
  rw [List.toFinset_card_of_nodup hp.isTrail.edges_nodup, Walk.length_edges] at len
  let q := p.map embed
  have qpath : q.IsPath := (Walk.map_isPath_iff_of_injective inj).mpr hp
  have qs := short_path_projects_to_path f L localInj close q qpath (by simpa [q] using len)
  let r := (q.map f).copy rfl eq.symm
  have rs : r.IsPath := (Walk.isPath_copy ..).mpr qs
  have zero := congrArg Walk.length ((Walk.isPath_iff_eq_nil r).mp rs)
  exact Walk.eq_of_length_eq_zero (p := p) (by simpa [r,q] using zero)

end Erdos64
