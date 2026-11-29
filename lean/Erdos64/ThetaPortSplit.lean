import Erdos64.ThetaShortProjection

namespace Erdos64
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V} {Copy : V → Type*}

/-- An incident edge selects one copy at each of its two endpoints. -/
def portSplit (port : ∀ {x y}, G.Adj x y → Copy x) : SimpleGraph (Sigma Copy) where
  Adj a b := ∃ e : G.Adj a.1 b.1, port e = a.2 ∧ port e.symm = b.2
  symm _ _ := fun ⟨e,h,k⟩ => ⟨e.symm,k,h⟩
  loopless _ := fun ⟨e,_⟩ => e.ne rfl

def portProjection (port : ∀ {x y}, G.Adj x y → Copy x) : portSplit port →g G where
  toFun := Sigma.fst
  map_rel' := fun ⟨e,_⟩ => e

theorem portProjection_local (port : ∀ {x y}, G.Adj x y → Copy x) (a : Sigma Copy) :
    Set.InjOn (portProjection port) ((portSplit port).neighborSet a) := by
  rintro ⟨b,j⟩ ⟨e,_,h⟩ ⟨b',j'⟩ ⟨e',_,k⟩ eq
  change b = b' at eq
  subst b'
  exact congrArg (Sigma.mk b) (h.symm.trans k)

/-- Neighbors of one copy correspond exactly to the incident ports assigned to it. -/
def copyNeighborEquiv (port : ∀ {x y}, G.Adj x y → Copy x) (v : V) (i : Copy v) :
    (portSplit port).neighborSet ⟨v,i⟩ ≃ {w : G.neighborSet v // port w.property = i} where
  toFun w := ⟨⟨w.val.1, (portProjection port).map_adj w.property⟩,
    by obtain ⟨e,hi,hj⟩ := w.property; exact hi⟩
  invFun w := ⟨⟨w.val.val,port w.val.property.symm⟩, w.val.property,w.property,rfl⟩
  left_inv := by
    rintro ⟨⟨w,j⟩,e,hi,hj⟩
    exact Subtype.ext (congrArg (Sigma.mk w) hj)
  right_inv := fun _ => rfl

theorem degree_copy [Fintype V] [∀ x, Fintype (Copy x)] [DecidableRel G.Adj]
    (port : ∀ {x y}, G.Adj x y → Copy x) [DecidableRel (portSplit port).Adj] (v : V) (i : Copy v) :
    (portSplit port).degree ⟨v,i⟩ = Nat.card {w : G.neighborSet v // port w.property = i} := by
  rw [← Nat.card_congr (copyNeighborEquiv port v i),Nat.card_eq_fintype_card,card_neighborSet_eq_degree]

section
variable [Fintype V] [∀ x, Fintype (Copy x)] [DecidableRel G.Adj]
    (port : ∀ {x y}, G.Adj x y → Copy x) [DecidableRel (portSplit port).Adj]

theorem sum_degree_copies (v : V) : ∑ i : Copy v, (portSplit port).degree ⟨v,i⟩ = G.degree v := by
  classical
  let f (w : G.neighborSet v) : Copy v := port w.property
  have e := Fintype.card_congr (Equiv.sigmaFiberEquiv f)
  simpa only [degree_copy port, Nat.card_eq_fintype_card, Fintype.card_sigma,
    card_neighborSet_eq_degree, f] using e

/-- Each original edge survives once, even when both endpoints are split. -/
theorem card_edges_portSplit : (portSplit port).edgeFinset.card = G.edgeFinset.card := by
  have eq := (portSplit port).sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sigma] at eq
  simp_rw [sum_degree_copies port] at eq
  rw [G.sum_degrees_eq_twice_card_edges] at eq
  omega

/-- Keeping a single copy or giving every copy at least three ports controls
the order after splitting, including isolated vertices. -/
theorem card_portSplit_le (h : ∀ v, Fintype.card (Copy v) ≤ 1 ∨
    ∀ i : Copy v, 3 ≤ (portSplit port).degree ⟨v,i⟩) :
    3 * Fintype.card (Sigma Copy) ≤ 3 * Fintype.card V + 2 * G.edgeFinset.card := by
  have localBound (v : V) : 3 * Fintype.card (Copy v) ≤ 3 + G.degree v := by
    rcases h v with one | many
    · omega
    · have := Finset.sum_le_sum (s := (Finset.univ : Finset (Copy v))) (fun i _ => many i)
      simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,sum_degree_copies port] at this
      omega
  have bound := Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun v _ => localBound v)
  simpa only [Fintype.card_sigma, ← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ, smul_eq_mul, G.sum_degrees_eq_twice_card_edges, Nat.mul_comm 3, ← Finset.sum_mul] using bound

end

private theorem getVert_map_hom {W : Type*} {H : SimpleGraph W} (f : H →g G)
    {x y : W} (p : H.Walk x y) (n : ℕ) : (p.map f).getVert n = f (p.getVert n) := by
  induction p generalizing n with
  | nil => simp
  | cons e q ih => cases n with
    | zero => rfl
    | succ n => exact ih n

/-- Protecting the two incident edges at the root of each short cycle
makes every lift of that cycle return to its starting copy. -/
theorem portProjection_closes (port : ∀ {x y}, G.Adj x y → Copy x) (L : ℕ)
    (protect : ∀ {v : V} (C : G.Walk v v) (hc : C.IsCycle), C.length ≤ L →
      port (C.adj_snd hc.not_nil) = port (C.adj_penultimate hc.not_nil).symm) :
    ShortCyclesClose (portProjection port) L := by
  rintro ⟨v,i⟩ ⟨w,j⟩ p eq hl hc
  change w = v at eq
  subst w
  let f := portProjection port
  let C : G.Walk v v := p.map f
  change C.IsCycle at hc
  have cp : C.length = p.length := Walk.length_map ..
  have non : ¬ p.Nil := by
    rw [Walk.nil_iff_length_eq]
    have := hc.three_le_length
    omega
  obtain ⟨e,first,_⟩ := p.adj_snd non
  obtain ⟨e',_,last⟩ := p.adj_penultimate non
  have pair := protect C hc (cp ▸ hl)
  have hs : C.snd = p.snd.1 := getVert_map_hom f p 1
  have he : C.penultimate = p.penultimate.1 := by
    change (p.map f).getVert (C.length - 1) = _
    rw [cp,getVert_map_hom]
    rfl
  have transport (u t : V) (h : u = t) (a : G.Adj v u) (b : G.Adj v t) :
      port a = port b := by subst t; rfl
  have left := transport _ _ hs (C.adj_snd hc.not_nil) e
  have right := transport _ _ he (C.adj_penultimate hc.not_nil).symm e'.symm
  exact congrArg (Sigma.mk v) (last.symm.trans (right.symm.trans (pair.symm.trans (left.trans first))))

theorem portSplit_short_paths (port : ∀ {x y}, G.Adj x y → Copy x) (L : ℕ)
    (protect : ∀ {v : V} (C : G.Walk v v) (hc : C.IsCycle), C.length ≤ L →
      port (C.adj_snd hc.not_nil) = port (C.adj_penultimate hc.not_nil).symm)
    {a b : Sigma Copy} (p : (portSplit port).Walk a b) (hp : p.IsPath) (hl : p.length ≤ L) :
    (p.map (portProjection port)).IsPath :=
  short_path_projects_to_path _ _ (portProjection_local port) (portProjection_closes port L protect) p hp hl

end Erdos64
