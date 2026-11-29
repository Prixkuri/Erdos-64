import Erdos64.BipartiteCore
import Erdos64.GraphReduction

namespace Erdos64.ShortCycleReductions

open SimpleGraph

universe u
variable {V W : Type u}

/-- Split a walk at an occurrence of an unoriented edge. -/
private theorem split_at_edge {H : SimpleGraph W} {s t : W} (p : H.Walk s t)
    {x y : W} (he : s(x,y) ∈ p.edges) :
    (∃ (a : H.Walk s x) (h : H.Adj x y) (b : H.Walk y t),
      a.append (.cons h b) = p) ∨
    (∃ (a : H.Walk s y) (h : H.Adj y x) (b : H.Walk x t),
      a.append (.cons h b) = p) := by
  induction p with
  | nil => simp at he
  | @cons s v t hsv p ih =>
    rw [Walk.edges_cons, List.mem_cons] at he
    rcases he with he | he
    · rw [Sym2.eq_iff] at he
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨.nil, hsv, p, rfl⟩
      · exact Or.inr ⟨.nil, hsv, p, rfl⟩
    · rcases ih he with ⟨a,h,b,hab⟩ | ⟨a,h,b,hab⟩
      · exact Or.inl ⟨.cons hsv a,h,b,congrArg (Walk.cons hsv) hab⟩
      · exact Or.inr ⟨.cons hsv a,h,b,congrArg (Walk.cons hsv) hab⟩

private theorem cycle_rotate_split {H : SimpleGraph W} {s x y : W}
    (a : H.Walk s x) (h : H.Adj x y) (b : H.Walk y s)
    (hc : (a.append (.cons h b)).IsCycle) :
    (Walk.cons h (b.append a)).IsCycle := by
  change ((Walk.cons h b).append a).IsCycle
  refine ⟨⟨⟨?_⟩, by simp⟩, ?_⟩
  · rw [Walk.edges_append]
    exact List.Perm.nodup_iff (List.perm_append_comm) |>.mpr
      (by simpa only [Walk.edges_append] using hc.edges_nodup)
  · rw [Walk.tail_support_append]
    exact List.Perm.nodup_iff (List.perm_append_comm) |>.mpr
      (by simpa only [Walk.tail_support_append] using hc.support_nodup)

private theorem tail_avoids {H : SimpleGraph W} {S : Set W}
    (hS : ∀ ⦃a b⦄, H.Adj a b → a ∉ S ∧ b ∉ S)
    {a b : W} (q : H.Walk a b) : ∀ z ∈ q.support.tail, z ∉ S := by
  induction q with
  | nil => simp
  | @cons u v w huv t ih =>
    intro z hz
    change z ∈ t.support at hz
    rw [t.support_eq_cons, List.mem_cons] at hz
    exact hz.elim (fun e => e.symm ▸ (hS huv).2) (ih z)

private theorem cycle_lift_one_edge {D H : SimpleGraph W} {x y : W} {S : Set W}
    (hS : ∀ ⦃a b⦄, H.Adj a b → a ∉ S ∧ b ∉ S)
    (hH : ∀ ⦃a b⦄, H.Adj a b → D.Adj a b ∨ s(a,b) = s(x,y))
    (r : D.Walk x y) (hr : r.IsPath)
    (hrS : ∀ z ∈ r.support.tail, z ≠ y → z ∈ S)
    {n : ℕ} (hn : 4 ≤ n) (hc : HasCycleLength H n) (hD : ¬ HasCycleLength D n) :
    HasCycleLength D (n - 1 + r.length) := by
  obtain ⟨v,p,hp,hlen⟩ := hc
  have hmissing : s(x,y) ∈ p.edges := by
    by_contra he
    have hincl : ∀ e ∈ p.edges, e ∈ D.edgeSet := by
      intro e hem
      induction e using Sym2.ind with
      | h a b =>
        exact (hH (p.edges_subset_edgeSet hem)).resolve_right (fun h => he (h ▸ hem))
    exact hD ⟨v,p.transfer D hincl,hp.transfer hincl,by simpa using hlen⟩
  have lift {a b : W} (q : H.Walk b a) (hxy : H.Adj a b)
      (hq : (Walk.cons hxy q).IsCycle) (hql : q.length + 1 = n)
      (he : s(a,b) = s(x,y)) (l : D.Walk a b) (hl : l.IsPath)
      (hlS : ∀ z ∈ l.support.tail, z ≠ b → z ∈ S)
      (hll : l.length = r.length) : HasCycleLength D (n - 1 + r.length) := by
    obtain ⟨hqpath,hqedge⟩ := (Walk.cons_isCycle_iff _ _).mp hq
    have hincl : ∀ e ∈ q.edges, e ∈ D.edgeSet := by
      intro e hem
      induction e using Sym2.ind with
      | h a' b' =>
        exact (hH (q.edges_subset_edgeSet hem)).resolve_right
          (fun h => hqedge ((h.trans he.symm) ▸ hem))
    let q' := q.transfer D hincl
    have hq' := hqpath.transfer hincl
    have hqS := tail_avoids hS q
    have hlen' : (l.append q').length = n - 1 + r.length := by
      simp only [q', Walk.length_append, Walk.length_transfer, hll]
      omega
    rw [← hlen']
    apply cycleLength_of_nodup_tail (l.append q') _ (by omega)
    rw [Walk.tail_support_append, show q'.support = q.support from q.support_transfer hincl,
      List.nodup_append']
    refine ⟨hl.support_nodup.tail,hqpath.support_nodup.tail,?_⟩
    intro z hz hzq
    have hb : z ≠ b := by
      have hh := hqpath.support_nodup
      rw [q.support_eq_cons] at hh
      exact fun h => (List.nodup_cons.mp hh).1 (h ▸ hzq)
    exact hqS z hzq (hlS z hz hb)
  rcases split_at_edge p hmissing with ⟨a,h,b,hab⟩ | ⟨a,h,b,hab⟩
  · apply lift (b.append a) h (cycle_rotate_split a h b (hab ▸ hp)) _ rfl r hr hrS rfl
    rw [← hab, Walk.length_append, Walk.length_cons] at hlen
    simp only [Walk.length_append]
    omega
  · apply lift (b.append a) h (cycle_rotate_split a h b (hab ▸ hp)) _
      (by rw [Sym2.eq_swap]) r.reverse hr.reverse _ (by simp)
    · rw [← hab, Walk.length_append, Walk.length_cons] at hlen
      simp only [Walk.length_append]
      omega
    · intro z hz hzx
      have hmem : z ∈ r.support := by simpa using List.mem_of_mem_tail hz
      apply hrS z _ _
      · rw [r.support_eq_cons] at hmem
        exact (List.mem_cons.mp hmem).resolve_left hzx
      · intro he
        subst z
        have hh := hr.reverse.support_nodup
        rw [r.reverse.support_eq_cons] at hh
        exact (List.nodup_cons.mp hh).1 hz


private def edgeReduction (D : SimpleGraph W) (S : Set W) (u v : W) : SimpleGraph W where
  Adj a b := a ∉ S ∧ b ∉ S ∧ (D.Adj a b ∨ s(a,b) = s(u,v)) ∧ a ≠ b
  symm := fun _ _ ⟨ha,hb,h,hn⟩ =>
    ⟨hb,ha,h.elim (fun e => Or.inl e.symm) (fun e => Or.inr (Sym2.eq_swap.trans e)),hn.symm⟩
  loopless := fun _ h => h.2.2.2 rfl

private theorem degree_le_edgeReduction [Fintype W] (D : SimpleGraph W) (S : Set W)
    {u v : W} (hu : u ∉ S) (hv : v ∉ S) (huv : u ≠ v) (hnew : ¬ D.Adj u v)
    (hends : ∀ ⦃x y⦄, x ∉ S → y ∈ S → D.Adj x y → x = u ∨ x = v)
    (hunique : ∀ ⦃x y z⦄, x ∉ S → y ∈ S → z ∈ S → D.Adj x y → D.Adj x z → y = z)
    (a : (Sᶜ : Set W)) :
    Nat.card (D.neighborSet a.val) ≤ Nat.card (((edgeReduction D S u v).induce Sᶜ).neighborSet a) := by
  classical
  let f (b : D.neighborSet a.val) : ((edgeReduction D S u v).induce Sᶜ).neighborSet a :=
    if hb : b.val ∈ S then
      if h : a.val = u then
        ⟨⟨v,hv⟩,a.property,hv,Or.inr (by change s(a.val,v) = s(u,v); rw [h]),by change a.val ≠ v; simpa only [h] using huv⟩
      else
        have he := (hends a.property hb b.property).resolve_left h
        ⟨⟨u,hu⟩,a.property,hu,Or.inr (by change s(a.val,u) = s(u,v); rw [he,Sym2.eq_swap]),by change a.val ≠ u; simpa only [he] using huv.symm⟩
    else
      ⟨⟨b.val,hb⟩,a.property,hb,Or.inl b.property,b.property.ne⟩
  apply Nat.card_le_card_of_injective f
  intro b c he
  have he' := congrArg (fun x : ((edgeReduction D S u v).induce Sᶜ).neighborSet a => x.val.val) he
  by_cases hb : b.val ∈ S <;> by_cases hc : c.val ∈ S
  · exact Subtype.ext (hunique a.property hb hc b.property c.property)
  · by_cases ha : a.val = u
    · have e : v = c.val := by simpa [f,hb,hc,ha] using he'
      exact (hnew (ha ▸ e.symm ▸ c.property)).elim
    · have haa := (hends a.property hb b.property).resolve_left ha
      have e : u = c.val := by simpa [f,hb,hc,ha] using he'
      exact (hnew (haa ▸ e.symm ▸ c.property).symm).elim
  · by_cases ha : a.val = u
    · have e : b.val = v := by simpa [f,hb,hc,ha] using he'
      exact (hnew (ha ▸ e ▸ b.property)).elim
    · have haa := (hends a.property hc c.property).resolve_left ha
      have e : b.val = u := by simpa [f,hb,hc,ha] using he'
      exact (hnew (haa ▸ e ▸ b.property).symm).elim
  · exact Subtype.ext (by simpa [f,hb,hc] using he')

private theorem cycle_length_le_order [Fintype W] {J : SimpleGraph W} {n : ℕ}
    (h : HasCycleLength J n) : n ≤ Nat.card W := by
  obtain ⟨v,p,hp,rfl⟩ := h
  rw [Nat.card_eq_fintype_card]
  simpa using hp.support_nodup.length_le_card

/-- Replacing a deleted path by a fresh edge preserves the degrees of the
surviving vertices when only the two endpoints lose a neighbour. -/
theorem near_dyadic_of_path_replacement [Finite V] [Fintype W]
    {G : SimpleGraph V} (hG : IsOrderMinimalCounterexample G)
    (D : SimpleGraph W) (hD : ¬ HasPowerCycle D)
    (S : Set W) (hS : S.Nonempty)
    (hsize : 2 * Nat.card W - 3 < Nat.card V)
    {u v : W} (hu : u ∉ S) (hv : v ∉ S) (huv : u ≠ v) (hnew : ¬ D.Adj u v)
    (hends : ∀ ⦃x y⦄, x ∉ S → y ∈ S → D.Adj x y → x = u ∨ x = v)
    (hunique : ∀ ⦃x y z⦄, x ∉ S → y ∈ S → z ∈ S → D.Adj x y → D.Adj x z → y = z)
    (hmin : ∀ x ∉ S, 2 ≤ Nat.card (D.neighborSet x))
    (hlow : ∃ a : (Sᶜ : Set W), ∀ w : (Sᶜ : Set W), w ≠ a → 3 ≤ Nat.card (D.neighborSet w.val))
    : ∃ k ≥ 2, 2^k ≤ Nat.card W - 1 ∧ ∀ (r : D.Walk u v), r.IsPath →
      (∀ z ∈ r.support.tail, z ≠ v → z ∈ S) → HasCycleLength D (2^k - 1 + r.length) := by
  classical
  let J := (edgeReduction D S u v).induce Sᶜ
  obtain ⟨a, ha⟩ := hlow
  have hdegree := degree_le_edgeReduction D S hu hv huv hnew hends hunique
  have hsm : Nat.card (Sᶜ : Set W) < Nat.card W :=
    by rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]; refine Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective ?_; exact
      (by obtain ⟨x,hx⟩ := hS; exact fun h => by obtain ⟨⟨y,hy⟩,rfl⟩ := h x; exact hy hx)
  obtain ⟨k,hk,hc⟩ := powerCycle_of_small_graph_with_one_degree_two G hG J a
    ((hmin a.val a.property).trans (hdegree a))
    (fun w hw => (ha w hw).trans (hdegree w)) (by omega)
  refine ⟨k,hk,(cycle_length_le_order hc).trans (by omega),?_⟩
  intro r hr hrS
  obtain ⟨p,c,hc,hl⟩ := hc
  let f : J →g edgeReduction D S u v := ⟨Subtype.val, fun h => h⟩
  exact cycle_lift_one_edge (D := D) (H := edgeReduction D S u v) (S := S)
    (fun {_ _} h => ⟨h.1,h.2.1⟩) (fun {_ _} h => h.2.2.1) r hr hrS
    (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hk)
    ⟨p.val,c.map f,hc.map Subtype.val_injective,by simpa using hl⟩ (fun h => hD ⟨k,hk,h⟩)

private theorem possible_low_outside [Fintype W] (D : SimpleGraph W)
    {S : Set W} {a b u : W} (ha : a ∈ S) (hu : u ∉ S)
    (hd : ∀ x, x ≠ a → x ≠ b → 3 ≤ Nat.card (D.neighborSet x)) :
    ∃ c : (Sᶜ : Set W), ∀ w : (Sᶜ : Set W), w ≠ c → 3 ≤ Nat.card (D.neighborSet w.val) := by
  by_cases hb : b ∈ S
  · exact ⟨⟨u,hu⟩,fun w _ => hd w.val (fun e => w.property (e.symm ▸ ha))
      (fun e => w.property (e.symm ▸ hb))⟩
  · exact ⟨⟨b,hb⟩,fun w hw => hd w.val (fun e => w.property (e.symm ▸ ha))
      (fun e => hw (Subtype.ext e))⟩

private theorem neighbors_two [Fintype W] {D : SimpleGraph W} {a h k : W}
    (ha : Nat.card (D.neighborSet a) = 2)
    (hah : D.Adj a h) (hak : D.Adj a k) (hhk : h ≠ k) :
    ∀ z, D.Adj a z ↔ z = h ∨ z = k := by
  classical
  have hc : D.degree a = 2 := by
    simpa only [Nat.card_eq_fintype_card,card_neighborSet_eq_degree] using ha
  have he : ({h,k} : Finset W) = D.neighborFinset a := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> simpa using ‹D.Adj a _›
    · simp [hc,hhk]
  intro z
  rw [← D.mem_neighborFinset, ← he]
  simp

/-- The nontriangle branch of §6.11 suppresses a degree-two vertex. -/
theorem near_dyadic_of_nontriangle_degree_two [Finite V] [Fintype W]
    {G : SimpleGraph V} (hG : IsOrderMinimalCounterexample G)
    (D : SimpleGraph W) (hD : ¬ HasPowerCycle D)
    (hsize : 2 * Nat.card W - 3 < Nat.card V) {a b h k : W}
    (ha : Nat.card (D.neighborSet a) = 2)
    (hmin : ∀ x, 2 ≤ Nat.card (D.neighborSet x))
    (hlow : ∀ x, x ≠ a → x ≠ b → 3 ≤ Nat.card (D.neighborSet x))
    (hah : D.Adj a h) (hak : D.Adj a k) (hhk : h ≠ k) (hnew : ¬ D.Adj h k) :
    ∃ j ≥ 2, 2^j ≤ Nat.card W - 1 ∧ HasCycleLength D (2^j + 1) := by
  let S : Set W := {a}
  have hh : h ∉ S := hah.ne.symm
  have hk : k ∉ S := hak.ne.symm
  let r : D.Walk h k := .cons hah.symm (.cons hak .nil)
  have hr : r.IsPath := by
    rw [Walk.isPath_def]
    simp [r,hah.ne.symm,hak.ne,hhk]
  obtain ⟨j,hj,hbound,hlift⟩ := near_dyadic_of_path_replacement hG D hD S ⟨a,rfl⟩
    hsize hh hk hhk hnew (fun {x y} _ hy hxy => by
      obtain rfl : y = a := hy
      exact (neighbors_two ha hah hak hhk x).mp hxy.symm)
    (fun {x y z} _ hy hz _ _ => (show y = a from hy).trans (show z = a from hz).symm)
    (fun x _ => hmin x) (possible_low_outside D (show a ∈ S from rfl) hh hlow)
  have hc := hlift r hr (fun z hz hn => by simpa [r, S, hn] using hz)
  have hp : 1 ≤ (2 : ℕ)^j := Nat.one_le_pow _ _ (by decide)
  exact ⟨j,hj,hbound,by convert hc using 1; change 2^j + 1 = 2^j - 1 + 2; omega⟩

private theorem third_neighbor [Fintype W] {D : SimpleGraph W} {a h k : W}
    (ha : Nat.card (D.neighborSet a) = 3) (hah : D.Adj a h) (hak : D.Adj a k) (hhk : h ≠ k) :
    ∃ z, z ≠ h ∧ z ≠ k ∧ D.Adj a z ∧
      ∀ w, D.Adj a w ↔ w = h ∨ w = k ∨ w = z := by
  classical
  have hc : D.degree a = 3 := by
    simpa only [Nat.card_eq_fintype_card,card_neighborSet_eq_degree] using ha
  obtain ⟨z,hz,hn⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := {h,k}) (t := D.neighborFinset a) (by simp [hc,hhk])
  have hz' := (D.mem_neighborFinset a z).mp hz
  obtain ⟨hzh,hzk⟩ : z ≠ h ∧ z ≠ k := by simpa using hn
  refine ⟨z,hzh,hzk,hz',?_⟩
  have he : ({h,k,z} : Finset W) = D.neighborFinset a := by
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      simp only [Finset.mem_insert,Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> simpa using ‹D.Adj a _›
    · rw [card_neighborFinset_eq_degree,hc]
      exact (Finset.card_eq_three.mpr ⟨h,k,z,hhk,hzh.symm,hzk.symm,rfl⟩).ge
  intro w
  rw [← D.mem_neighborFinset, ← he]
  simp

/-- A degree-two triangle with two degree-three corners supplies a cycle
three steps above a power of two. -/
theorem near_dyadic_of_cubic_triangle [Finite V] [Fintype W]
    {G : SimpleGraph V} (hG : IsOrderMinimalCounterexample G)
    (D : SimpleGraph W) (hD : ¬ HasPowerCycle D)
    (hsize : 2 * Nat.card W - 3 < Nat.card V) {a b h k : W}
    (ha : Nat.card (D.neighborSet a) = 2)
    (hmin : ∀ x, 2 ≤ Nat.card (D.neighborSet x))
    (hlow : ∀ x, x ≠ a → x ≠ b → 3 ≤ Nat.card (D.neighborSet x))
    (hah : D.Adj a h) (hak : D.Adj a k) (hhk : D.Adj h k)
    (hdh : Nat.card (D.neighborSet h) = 3) (hdk : Nat.card (D.neighborSet k) = 3) :
    ∃ j ≥ 2, 2^j ≤ Nat.card W - 1 ∧ HasCycleLength D (2^j + 3) ∧ HasCycleLength D (2^j + 2) := by
  have hf : ¬ HasCycleLength D 4 := fun hc => hD ⟨2,le_rfl,hc⟩
  obtain ⟨u,hua,huk,hhu,hun⟩ := third_neighbor hdh hah.symm hhk hak.ne
  obtain ⟨v,hva,hvh,hkv,hvn⟩ := third_neighbor hdk hak.symm hhk.symm hah.ne
  have huv : u ≠ v := fun e => hua (Erdos64.HighEvenGirth.common_neighbor_unique_of_no_four hf
    hhk.ne hhu (e.symm ▸ hkv) hah.symm hak.symm)
  have hnew : ¬ D.Adj u v := fun huv' => huk (Erdos64.HighEvenGirth.common_neighbor_unique_of_no_four hf
    hvh.symm hhu huv'.symm hhk hkv.symm)
  let S : Set W := {a,h,k}
  have hu : u ∉ S := by simp [S,hua,hhu.ne.symm,huk]
  have hv : v ∉ S := by simp [S,hva,hvh,hkv.ne.symm]
  have hboundary (x y : W) (hx : x ∉ S) (hy : y ∈ S) (hxy : D.Adj x y) :
      (x = u ∧ y = h) ∨ (x = v ∧ y = k) := by
    have hx' : x ≠ a ∧ x ≠ h ∧ x ≠ k := by simpa [S] using hx
    have hy' : y = a ∨ y = h ∨ y = k := by simpa [S] using hy
    rcases hy' with rfl | rfl | rfl
    · exact ((neighbors_two ha hah hak hhk.ne x).mp hxy.symm |>.elim hx'.2.1 hx'.2.2).elim
    · exact Or.inl ⟨((hun x).mp hxy.symm |>.resolve_left hx'.1).resolve_left hx'.2.2,rfl⟩
    · exact Or.inr ⟨((hvn x).mp hxy.symm |>.resolve_left hx'.1).resolve_left hx'.2.1,rfl⟩
  let r : D.Walk u v := .cons hhu.symm (.cons hah.symm (.cons hak (.cons hkv .nil)))
  have hr : r.IsPath := by
    rw [Walk.isPath_def]
    simp [r, hua, huk, hhu.ne.symm, huv, hah.ne.symm, hhk.ne,hvh.symm,hak.ne,hva.symm,hkv.ne]
  obtain ⟨j,hj,hbound,hlift⟩ := near_dyadic_of_path_replacement hG D hD S ⟨a,by simp [S]⟩
    hsize hu hv huv hnew
    (fun {x y} hx hy hxy => (hboundary x y hx hy hxy).elim (fun h => Or.inl h.1) (fun h => Or.inr h.1))
    (fun {x y z} hx hy hz hxy hxz => by
      rcases hboundary x y hx hy hxy with ⟨he,rfl⟩ | ⟨he,rfl⟩ <;>
        rcases hboundary x z hx hz hxz with ⟨he',rfl⟩ | ⟨he',rfl⟩
      · rfl
      · exact (huv (he.symm.trans he')).elim
      · exact (huv (he'.symm.trans he)).elim
      · rfl)
    (fun x _ => hmin x) (possible_low_outside D (show a ∈ S by simp [S]) hu hlow)
  have hc := hlift r hr (fun z hz hn => by simpa [r, S, hn, or_left_comm] using hz)
  have hp : 1 ≤ (2 : ℕ)^j := Nat.one_le_pow _ _ (by decide)
  let q : D.Walk u v := .cons hhu.symm (.cons hhk (.cons hkv .nil))
  have hq : q.IsPath := by
    rw [Walk.isPath_def]
    simp [q,huk,hhu.ne.symm,huv,hhk.ne,hvh.symm,hkv.ne]
  have h2 := hlift q hq (fun z hz hn => by
    have hzone : z = h ∨ z = k := by simpa [q,hn] using hz
    rcases hzone with rfl | rfl <;> simp [S])
  refine ⟨j,hj,hbound,?_,?_⟩
  · convert hc using 1
    change 2^j + 3 = 2^j - 1 + 4
    omega
  · convert h2 using 1
    change 2^j + 2 = 2^j - 1 + 3
    omega

private theorem no_small_deletion [Finite V] [Fintype W]
    {G : SimpleGraph V} (hG : IsOrderMinimalCounterexample G)
    (D : SimpleGraph W) (hD : ¬ HasPowerCycle D) (S : Set W) (hS : S.Nonempty)
    (hsize : 2 * Nat.card W - 3 < Nat.card V) {d : W} (hd : d ∉ S)
    (hmin : 2 ≤ Nat.card ((D.induce Sᶜ).neighborSet ⟨d,hd⟩))
    (hothers : ∀ x ∉ S, x ≠ d → 3 ≤ Nat.card (D.neighborSet x))
    (hboundary : ∀ ⦃x y⦄, x ∉ S → y ∈ S → D.Adj x y → x = d) : False := by
  classical
  have hsm : Nat.card (Sᶜ : Set W) < Nat.card W := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    obtain ⟨z,hz⟩ := hS
    exact Fintype.card_lt_of_injective_of_notMem (b := z) Subtype.val Subtype.val_injective
      (by rintro ⟨⟨y,hy⟩,rfl⟩; exact hy hz)
  let J := D.induce Sᶜ
  have hdeg (x : (Sᶜ : Set W)) (hx : x ≠ ⟨d,hd⟩) :
      3 ≤ Nat.card (J.neighborSet x) := by
    have hn : x.val ≠ d := fun e => hx (Subtype.ext e)
    have hsubset : D.neighborSet x.val ⊆ Sᶜ := fun y hy hyS =>
      hn (hboundary x.property hyS hy)
    simpa only [Nat.card_eq_fintype_card,card_neighborSet_eq_degree,J,
      degree_induce_of_neighborSet_subset hsubset] using hothers x.val x.property hn
  obtain ⟨j,hj,x,c,hc,hl⟩ := powerCycle_of_small_graph_with_one_degree_two G hG
    J ⟨d,hd⟩ hmin hdeg (by omega)
  let f : J →g D := ⟨Subtype.val,fun h => h⟩
  exact hD ⟨j,hj,x.val,c.map f,hc.map Subtype.val_injective,by simpa using hl⟩

private theorem degree_after_deleting [Fintype W] (D : SimpleGraph W)
    (S : Set W) {x : W} (hx : x ∉ S) (B : Finset W)
    (hB : ∀ y ∈ S, D.Adj x y → y ∈ B) :
    Nat.card (D.neighborSet x) ≤ Nat.card ((D.induce Sᶜ).neighborSet ⟨x,hx⟩) + B.card := by
  classical
  let x' : (Sᶜ : Set W) := ⟨x,hx⟩
  change _ ≤ Nat.card ((D.induce Sᶜ).neighborSet x') + _
  have hsub : D.neighborFinset x \ B ⊆ D.neighborFinset x ∩ Sᶜ.toFinset := by
    intro y hy
    obtain ⟨hadj,hnb⟩ := Finset.mem_sdiff.mp hy
    exact Finset.mem_inter.mpr ⟨hadj,Set.mem_toFinset.mpr
      (fun hs => hnb (hB y hs (D.mem_neighborFinset x y |>.mp hadj)))⟩
  rw [← D.map_neighborFinset_induce x'] at hsub
  simp only [Nat.card_eq_fintype_card, card_neighborSet_eq_degree, ← card_neighborFinset_eq_degree]
  have hc := Finset.card_le_card hsub
  rw [Finset.card_map] at hc
  exact Finset.card_le_card_sdiff_add_card.trans (Nat.add_le_add_right hc _)

/-- The triangle through a degree-two vertex in a small shore cannot contain
another degree-two vertex. -/
theorem triangle_degree_two_unique [Finite V] [Fintype W]
    {G : SimpleGraph V} (hG : IsOrderMinimalCounterexample G)
    (D : SimpleGraph W) (hD : ¬ HasPowerCycle D)
    (hsize : 2 * Nat.card W - 3 < Nat.card V) {a b c : W}
    (ha : Nat.card (D.neighborSet a) = 2) (hb : Nat.card (D.neighborSet b) = 2)
    (hlow : ∀ x, x ≠ a → x ≠ b → 3 ≤ Nat.card (D.neighborSet x))
    (hab : D.Adj a b) (hac : D.Adj a c) (hbc : D.Adj b c) : False := by
  classical
  have han := neighbors_two ha hab hac hbc.ne
  have hbn := neighbors_two hb hab.symm hbc hac.ne
  have hdc := hlow c hac.ne.symm hbc.ne.symm
  by_cases hhigh : 4 ≤ Nat.card (D.neighborSet c)
  · let S : Set W := {a,b}
    have hcs : c ∉ S := by simp [S,hac.ne.symm,hbc.ne.symm]
    have hl := degree_after_deleting D S hcs {a,b} (by simp [S])
    have hcard : ({a,b} : Finset W).card = 2 := by simp [hab.ne]
    apply no_small_deletion hG D hD S ⟨a,by simp [S]⟩ hsize hcs (by omega)
    · intro x hx _
      have hx' : x ≠ a ∧ x ≠ b := by simpa [S] using hx
      exact hlow x hx'.1 hx'.2
    · intro x y hx hy hxy
      have hx' : x ≠ a ∧ x ≠ b := by simpa [S] using hx
      rcases (show y = a ∨ y = b by simpa [S] using hy) with rfl | rfl
      · exact (han x |>.mp hxy.symm).resolve_left hx'.2
      · exact (hbn x |>.mp hxy.symm).resolve_left hx'.1
  · obtain ⟨d,hda,hdb,hcd,hcn⟩ := third_neighbor (show Nat.card (D.neighborSet c) = 3 by omega)
      hac.symm hbc.symm hab.ne
    let S : Set W := {a,b,c}
    have hds : d ∉ S := by simp [S,hda,hdb,hcd.ne.symm]
    have hbound {x y : W} (hx : x ∉ S) (hy : y ∈ S) (hxy : D.Adj x y) :
        x = d ∧ y = c := by
      have hx' : x ≠ a ∧ x ≠ b ∧ x ≠ c := by simpa [S] using hx
      rcases (show y = a ∨ y = b ∨ y = c by simpa [S] using hy) with rfl | rfl | rfl
      · exact ((han x |>.mp hxy.symm).elim hx'.2.1 hx'.2.2).elim
      · exact ((hbn x |>.mp hxy.symm).elim hx'.1 hx'.2.2).elim
      · exact ⟨((hcn x |>.mp hxy.symm).resolve_left hx'.1).resolve_left hx'.2.1,rfl⟩
    have hl := degree_after_deleting D S hds {c} (fun y hy hadj => by simp [(hbound hds hy hadj).2])
    simp only [Finset.card_singleton] at hl
    have hdd := hlow d hda hdb
    apply no_small_deletion hG D hD S ⟨a,by simp [S]⟩ hsize hds (by omega)
    · intro x hx _
      have hx' : x ≠ a ∧ x ≠ b ∧ x ≠ c := by simpa [S] using hx
      exact hlow x hx'.1 hx'.2.1
    · exact fun {_ _} hx hy hxy => (hbound hx hy hxy).1

private def cornerContract (D : SimpleGraph W) (a h k : W) : SimpleGraph W where
  Adj x y := (x ≠ a ∧ x ≠ k) ∧ (y ≠ a ∧ y ≠ k) ∧ x ≠ y ∧
    (D.Adj x y ∨ (x = h ∧ D.Adj k y) ∨ (y = h ∧ D.Adj x k))
  symm := by
    rintro x y ⟨hx,hy,hne,hd | hd | hd⟩
    · exact ⟨hy,hx,hne.symm,Or.inl hd.symm⟩
    · exact ⟨hy,hx,hne.symm,Or.inr (Or.inr ⟨hd.1, hd.2.symm⟩)⟩
    · exact ⟨hy,hx,hne.symm,Or.inr (Or.inl ⟨hd.1, hd.2.symm⟩)⟩
  loopless := fun _ ha => ha.2.2.1 rfl

private theorem cycle_lift_cornerContract {D : SimpleGraph W} {a h k : W}
    (hhk : D.Adj h k) {n : ℕ} (hn : 4 ≤ n)
    (hc : HasCycleLength (cornerContract D a h k) n) (hD : ¬ HasCycleLength D n) :
    HasCycleLength D (n + 1) := by
  classical
  let H := cornerContract D a h k
  obtain ⟨v,p,hp,hlen⟩ := hc
  have transfer (x y : W) (q : H.Walk x y) (hh : h ∉ q.support) :
      ∀ e ∈ q.edges, e ∈ D.edgeSet := by
    intro e he
    induction e using Sym2.ind with
    | h u w =>
      have hu := q.fst_mem_support_of_mem_edges he
      have hw := q.snd_mem_support_of_mem_edges he
      have ha : H.Adj u w := q.edges_subset_edgeSet he
      exact ha.2.2.2 |>.resolve_right (fun h' => h'.elim
        (fun e => hh (e.1 ▸ hu)) (fun e => hh (e.1 ▸ hw)))
  by_cases hh : h ∈ p.support
  swap
  · exact (hD ⟨v,p.transfer D (transfer v v p hh),hp.transfer _, by simpa using hlen⟩).elim
  let P := p.rotate hh
  have hP : P.IsCycle := hp.rotate hh
  have hPl : P.length = n := by
    rw [← hlen, ← Walk.length_edges, ← Walk.length_edges]
    exact (p.rotate_edges hh).perm.length_eq
  clear_value P
  cases P with
  | nil => simp at hPl; omega
  | @cons _ x _ hx q =>
    cases q with
    | nil => simp at hPl; omega
    | cons hy q =>
      obtain ⟨y,r,hy',he⟩ := Walk.exists_cons_eq_concat hy q
      rw [he] at hP hPl
      have hhavoid : h ∉ r.support := by
        have hnodup := hP.support_nodup
        change (r.concat hy').support.Nodup at hnodup
        rw [Walk.support_concat, List.concat_eq_append, List.nodup_append'] at hnodup
        exact fun hm => hnodup.2.2 hm (by simp)
      have hpath : r.support.Nodup := by
        have hnodup := hP.support_nodup
        change (r.concat hy').support.Nodup at hnodup
        rw [Walk.support_concat, List.concat_eq_append, List.nodup_append'] at hnodup
        exact hnodup.1
      have hkavoid : k ∉ r.support := by
        have htail := tail_avoids (H := H) (S := {k}) (fun {_ _} hadj => ⟨hadj.1.2,hadj.2.1.2⟩) r
        rw [r.support_eq_cons]
        exact fun hm => (List.mem_cons.mp hm).elim (fun e => hx.2.1.2 e.symm)
          (fun e => htail k e rfl)
      let R := r.transfer D (transfer x y r hhavoid)
      have hR : R.support = r.support := r.support_transfer _
      have hRl : R.length + 2 = n := by
        simp only [Walk.length_cons, Walk.length_concat] at hPl
        simpa [R] using hPl
      have close {u : W} (hu : u ∉ r.support) (hux : D.Adj u x) (hyu : D.Adj y u) :
          HasCycleLength D n := by
        have hcy : (Walk.cons hux (R.concat hyu)).support.tail.Nodup := by
          change (R.concat hyu).support.Nodup
          rw [Walk.support_concat, hR, List.concat_eq_append, List.nodup_append']
          exact ⟨hpath,by simp,fun z hz hz' => hu ((List.mem_singleton.mp hz').symm ▸ hz)⟩
        have hlen' : (Walk.cons hux (R.concat hyu)).length = n := by
          simp only [Walk.length_cons, Walk.length_concat]; omega
        rw [← hlen']
        exact cycleLength_of_nodup_tail _ hcy (hlen' ▸ (by omega))
      have close' {u w : W} (huw : D.Adj u w) (hu : u ∉ r.support) (hw : w ∉ r.support)
          (hux : D.Adj u x) (hyw : D.Adj y w) : HasCycleLength D (n + 1) := by
        let C := Walk.cons hux ((R.concat hyw).concat huw.symm)
        have hcy : C.support.tail.Nodup := by
          change ((R.concat hyw).concat huw.symm).support.Nodup
          rw [Walk.support_concat, Walk.support_concat, hR, List.concat_eq_append, List.concat_eq_append, List.append_assoc, List.nodup_append']
          refine ⟨hpath,by simp [huw.ne.symm],?_⟩
          intro z hz hz'
          rcases (show z = w ∨ z = u by simpa using hz') with rfl | rfl
          · exact hw hz
          · exact hu hz
        have hlen' : C.length = n + 1 := by
          simp only [C, Walk.length_cons, Walk.length_concat]; omega
        rw [← hlen']
        exact cycleLength_of_nodup_tail _ hcy (hlen' ▸ (by omega))
      have hux : D.Adj h x ∨ D.Adj k x := hx.2.2.2.elim Or.inl
        (fun e => e.elim (fun h' => Or.inr h'.2) (fun h' => (hx.2.2.1 h'.1.symm).elim))
      have hyu : D.Adj y h ∨ D.Adj y k := hy'.2.2.2.elim Or.inl
        (fun e => e.elim (fun h' => (hy'.2.2.1 h'.1).elim) (fun h' => Or.inr h'.2))
      rcases hux with hhx | hkx <;> rcases hyu with hyh | hyk
      · exact (hD (close hhavoid hhx hyh)).elim
      · exact close' hhk hhavoid hkavoid hhx hyk
      · exact close' hhk.symm hkavoid hhavoid hkx hyh
      · exact (hD (close hkavoid hkx hyk)).elim

/-- Contracting the two other corners of a degree-two triangle yields a
near-dyadic cycle if either of those corners has degree at least four. -/
theorem near_dyadic_of_high_triangle [Finite V] [Fintype W]
    {G : SimpleGraph V} (hG : IsOrderMinimalCounterexample G)
    (D : SimpleGraph W) (hD : ¬ HasPowerCycle D)
    (hsize : 2 * Nat.card W - 3 < Nat.card V) {a b h k : W}
    (ha : Nat.card (D.neighborSet a) = 2)
    (hmin : ∀ x, 2 ≤ Nat.card (D.neighborSet x))
    (hlow : ∀ x, x ≠ a → x ≠ b → 3 ≤ Nat.card (D.neighborSet x))
    (hah : D.Adj a h) (hak : D.Adj a k) (hhk : D.Adj h k)
    (hdh : 4 ≤ Nat.card (D.neighborSet h)) (hdk : 3 ≤ Nat.card (D.neighborSet k)) :
    ∃ j ≥ 2, 2^j ≤ Nat.card W - 1 ∧ HasCycleLength D (2^j + 1) := by
  classical
  let S : Set W := {a,k}
  let T := (Sᶜ : Set W)
  let H := cornerContract D a h k
  let J := H.induce T
  have hh : h ∉ S := by simp [S,hah.ne.symm,hhk.ne]
  let h' : T := ⟨h,hh⟩
  have hn (x : T) : x.val ≠ a ∧ x.val ≠ k := by simpa [S] using (show x.val ∉ S from x.property)
  have hf : ¬ HasCycleLength D 4 := fun hc => hD ⟨2,le_rfl,hc⟩
  have hcommon {x : W} (hxh : D.Adj x h) (hxk : D.Adj x k) : x = a :=
    Erdos64.HighEvenGirth.common_neighbor_unique_of_no_four hf hhk.ne hxh.symm hxk.symm hah.symm hak.symm
  have hother (x : T) (hx : x.val ≠ h) : Nat.card (D.neighborSet x.val) ≤ Nat.card (J.neighborSet x) := by
    let f (y : D.neighborSet x.val) : J.neighborSet x :=
      if he : y.val = k then
        ⟨h',hn x,hn h',hx,Or.inr (Or.inr ⟨rfl,he ▸ y.property⟩)⟩
      else
        have hya : y.val ≠ a := fun e => by
          have hy : D.Adj a x.val := (e ▸ y.property).symm
          exact ((neighbors_two ha hah hak hhk.ne x.val).mp hy).elim hx (hn x).2
        ⟨⟨y.val,by simp [T,S,hya,he]⟩,hn x,⟨hya,he⟩,y.property.ne,Or.inl y.property⟩
    apply Nat.card_le_card_of_injective f
    intro y z he
    have he' := congrArg (fun u : J.neighborSet x => u.val.val) he
    by_cases hy : y.val = k <;> by_cases hz : z.val = k
    · exact Subtype.ext (hy.trans hz.symm)
    · have hz' : h = z.val := by simpa [f,hy,hz,h'] using he'
      exact ((hn x).1 (hcommon (hz'.symm ▸ z.property) (hy ▸ y.property))).elim
    · have hy' : y.val = h := by simpa [f,hy,hz,h'] using he'
      exact ((hn x).1 (hcommon (hy' ▸ y.property) (hz ▸ z.property))).elim
    · exact Subtype.ext (by simpa [f,hy,hz] using he')
  have hhd : 3 ≤ Nat.card (J.neighborSet h') := by
    have hcardh : 4 ≤ D.degree h := by simpa only [Nat.card_eq_fintype_card, card_neighborSet_eq_degree] using hdh
    have hcardk : 3 ≤ D.degree k := by simpa only [Nat.card_eq_fintype_card, card_neighborSet_eq_degree] using hdk
    obtain ⟨x,hx,hxn⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := {a,k}) (t := D.neighborFinset h) (by simp [hak.ne]; omega)
    have hxD := (D.mem_neighborFinset h x).mp hx
    obtain ⟨hxa,hxk⟩ : x ≠ a ∧ x ≠ k := by simpa using hxn
    obtain ⟨y,hy,hyn⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := {a,k,x}) (t := D.neighborFinset h) (by
        rw [card_neighborFinset_eq_degree, Finset.card_eq_three.mpr ⟨a,k,x,hak.ne,hxa.symm,hxk.symm,rfl⟩]
        omega)
    have hyD := (D.mem_neighborFinset h y).mp hy
    obtain ⟨hya,hyk,hyx⟩ : y ≠ a ∧ y ≠ k ∧ y ≠ x := by simpa using hyn
    obtain ⟨z,hz,hzn⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := {a,h}) (t := D.neighborFinset k) (by simp [hah.ne]; omega)
    have hzD := (D.mem_neighborFinset k z).mp hz
    obtain ⟨hza,hzh⟩ : z ≠ a ∧ z ≠ h := by simpa using hzn
    have hzx : z ≠ x := fun e => hza (hcommon (e.symm ▸ hxD.symm) hzD.symm)
    have hzy : z ≠ y := fun e => hza (hcommon (e.symm ▸ hyD.symm) hzD.symm)
    let X : J.neighborSet h' := ⟨⟨x,by simp [T,S,hxa,hxk]⟩,hn h',⟨hxa,hxk⟩,hxD.ne,Or.inl hxD⟩
    let Y : J.neighborSet h' := ⟨⟨y,by simp [T,S,hya,hyk]⟩,hn h',⟨hya,hyk⟩,hyD.ne,Or.inl hyD⟩
    let Z : J.neighborSet h' := ⟨⟨z,by simp [T,S,hza,hzD.ne.symm]⟩,hn h',⟨hza,hzD.ne.symm⟩,
      hzh.symm,Or.inr (Or.inl ⟨rfl,hzD⟩)⟩
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    have hc : ({X,Y,Z} : Finset (J.neighborSet h')).card = 3 :=
      Finset.card_eq_three.mpr ⟨X,Y,Z,
        fun e => hyx (congrArg (fun u : J.neighborSet h' => u.val.val) e).symm,
        fun e => hzx (congrArg (fun u : J.neighborSet h' => u.val.val) e).symm,
        fun e => hzy (congrArg (fun u : J.neighborSet h' => u.val.val) e).symm,rfl⟩
    exact hc ▸ Finset.card_le_card (Finset.subset_univ _)
  obtain ⟨d,hd⟩ := possible_low_outside D (show a ∈ S by simp [S]) hh hlow
  have hmind (x : T) : 2 ≤ Nat.card (J.neighborSet x) := by
    by_cases hx : x.val = h
    · have hxe : x = h' := Subtype.ext hx
      simpa only [hxe] using (by decide : 2 ≤ 3).trans hhd
    · exact (hmin x.val).trans (hother x hx)
  have hrest (x : T) (hx : x ≠ d) : 3 ≤ Nat.card (J.neighborSet x) := by
    by_cases he : x.val = h
    · exact (Subtype.ext he : x = h') ▸ hhd
    · exact (hd x hx).trans (hother x he)
  have hsm : Nat.card T < Nat.card W := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_lt_of_injective_of_notMem (b := a) Subtype.val Subtype.val_injective
      (by rintro ⟨y,hy⟩; exact (hn y).1 hy)
  obtain ⟨j,hj,hc⟩ := powerCycle_of_small_graph_with_one_degree_two G hG J d (hmind d) hrest (by omega)
  refine ⟨j,hj,(cycle_length_le_order hc).trans (by omega),?_⟩
  obtain ⟨v,p,hp,hpl⟩ := hc
  let f : J →g H := ⟨Subtype.val,fun h => h⟩
  exact cycle_lift_cornerContract hhk (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hj)
    ⟨v.val,p.map f,hp.map Subtype.val_injective,by simpa using hpl⟩ (fun hc => hD ⟨j,hj,hc⟩)

/-- The small-shore lemma of §6.11. A nonempty shore of minimum degree two
with at most two degree-two vertices contains a near-dyadic odd cycle. -/
theorem small_shore_near_dyadic_cycle [Finite V] [Fintype W]
    {G : SimpleGraph V} (hG : IsOrderMinimalCounterexample G)
    (D : SimpleGraph W) (f : D →g G) (hf : Function.Injective f) (hne : Nonempty W)
    (hsize : 2 * Nat.card W - 3 < Nat.card V) (hstrict : Nat.card W < Nat.card V)
    (hmin : ∀ x, 2 ≤ Nat.card (D.neighborSet x))
    (hlow : Nat.card {x : W // Nat.card (D.neighborSet x) = 2} ≤ 2) :
    ∃ j ≥ 2, 2^j ≤ Nat.card W - 1 ∧
      (HasCycleLength D (2^j + 1) ∨ HasCycleLength D (2^j + 3)) := by
  classical
  have hD : ¬ HasPowerCycle D := by
    rintro ⟨j,hj,v,p,hp,hl⟩
    exact hG.2.1 ⟨j,hj,f v,p.map f,hp.map hf,by simpa using hl⟩
  obtain ⟨a,ha⟩ : ∃ a, Nat.card (D.neighborSet a) = 2 := by
    by_contra! hn
    exact hD (hG.2.2.2 W D hne (fun x => by have := hmin x; have := hn x; omega) hstrict)
  let L := Finset.univ.filter (fun x => Nat.card (D.neighborSet x) = 2)
  have hL : L.card ≤ 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype L (fun x => by
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and])] at hlow
    exact hlow
  have haL : a ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩
  have hE : (L.erase a).card ≤ 1 := by rw [Finset.card_erase_of_mem haL]; omega
  letI := hne
  obtain ⟨b,hb⟩ := Finset.card_le_one_iff_subset_singleton.mp hE
  have hrest (x : W) (hxa : x ≠ a) (hxb : x ≠ b) : 3 ≤ Nat.card (D.neighborSet x) := by
    have hneq : Nat.card (D.neighborSet x) ≠ 2 := fun he => hxb
      (Finset.mem_singleton.mp (hb (Finset.mem_erase.mpr ⟨hxa,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩⟩)))
    have := hmin x
    omega
  have ha' : (D.neighborFinset a).card = 2 := by
    rwa [Nat.card_eq_fintype_card,card_neighborSet_eq_degree,← card_neighborFinset_eq_degree] at ha
  obtain ⟨h,k,hhk,hneigh⟩ := Finset.card_eq_two.mp ha'
  have hah : D.Adj a h := (D.mem_neighborFinset a h).mp (by simp [hneigh])
  have hak : D.Adj a k := (D.mem_neighborFinset a k).mp (by simp [hneigh])
  by_cases hc : D.Adj h k
  swap
  · obtain ⟨j,hj,hs,hl⟩ := near_dyadic_of_nontriangle_degree_two hG D hD hsize ha hmin hrest hah hak hhk hc
    exact ⟨j,hj,hs,Or.inl hl⟩
  have hh : 3 ≤ Nat.card (D.neighborSet h) := by
    by_contra! hn
    have hh' : Nat.card (D.neighborSet h) = 2 := by have := hmin h; omega
    have he : h = b := by by_contra hb'; have := hrest h hah.ne.symm hb'; omega
    subst b
    exact triangle_degree_two_unique hG D hD hsize ha hh' hrest hah hak hc
  have hk : 3 ≤ Nat.card (D.neighborSet k) := by
    by_contra! hn
    have hk' : Nat.card (D.neighborSet k) = 2 := by have := hmin k; omega
    have he : k = b := by by_contra hb'; have := hrest k hak.ne.symm hb'; omega
    subst b
    exact triangle_degree_two_unique hG D hD hsize ha hk' hrest hak hah hc.symm
  by_cases hd : 4 ≤ Nat.card (D.neighborSet h)
  · obtain ⟨j,hj,hs,hl⟩ := near_dyadic_of_high_triangle hG D hD hsize ha hmin hrest hah hak hc hd hk
    exact ⟨j,hj,hs,Or.inl hl⟩
  by_cases he : 4 ≤ Nat.card (D.neighborSet k)
  · obtain ⟨j,hj,hs,hl⟩ := near_dyadic_of_high_triangle hG D hD hsize ha hmin hrest hak hah hc.symm he hh
    exact ⟨j,hj,hs,Or.inl hl⟩
  obtain ⟨j,hj,hs,hl,_⟩ := near_dyadic_of_cubic_triangle hG D hD hsize ha hmin hrest hah hak hc (by omega) (by omega)
  exact ⟨j,hj,hs,Or.inr hl⟩


private theorem order_minimal_no_power_induce {G : SimpleGraph V}
    (hG : IsOrderMinimalCounterexample G) (S : Set V) : ¬ HasPowerCycle (G.induce S) := by
  rintro ⟨j,hj,x,p,hp,hl⟩
  let f : G.induce S →g G := ⟨Subtype.val, fun h => h⟩
  exact hG.2.1 ⟨j,hj,x.val,p.map f,hp.map Subtype.val_injective,by simpa using hl⟩

private theorem degree_induce_le_one_loss [Fintype V] (G : SimpleGraph V)
    {v : V} {S : Set V} (x : S) (hsep : ∀ y, G.Adj x.val y → y ∈ S ∨ y = v) :
    Nat.card (G.neighborSet x.val) ≤ Nat.card ((G.induce S).neighborSet x) + 1 := by
  classical
  have hs : G.neighborFinset x.val \ {v} ⊆ G.neighborFinset x.val ∩ S.toFinset := by
    intro y hy
    obtain ⟨hym,hyv⟩ := Finset.mem_sdiff.mp hy
    exact Finset.mem_inter.mpr ⟨hym,Set.mem_toFinset.mpr ((hsep y ((G.mem_neighborFinset _ _).mp hym)).resolve_right
      (fun e => hyv (Finset.mem_singleton.mpr e)))⟩
  rw [← G.map_neighborFinset_induce x] at hs
  have hc := Finset.card_le_card hs
  rw [Finset.card_map] at hc
  simp only [Nat.card_eq_fintype_card,card_neighborSet_eq_degree,← card_neighborFinset_eq_degree]
  exact Finset.card_le_card_sdiff_add_card.trans (by simpa only [Finset.card_singleton] using Nat.add_le_add_right hc 1)

private theorem two_port_shore [Fintype V] {G : SimpleGraph V}
    (hG : IsOrderMinimalCounterexample G) {v : V} {S : Set V} (hS : S.Nonempty) (hv : v ∉ S)
    (hsep : ∀ x ∈ S, ∀ y, G.Adj x y → y ∈ S ∨ y = v)
    (hsize : 2 * S.ncard + 1 ≤ Nat.card V) :
    2 * S.ncard + 1 = Nat.card V ∧
      (∃ j ≥ 2, 2^j ≤ S.ncard - 1 ∧
        (HasCycleLength (G.induce S) (2^j + 1) ∨ HasCycleLength (G.induce S) (2^j + 3))) := by
  classical
  let A : Set V := insert v S
  let D := G.induce S
  let J := G.induce A
  let r : A := ⟨v,by simp [A]⟩
  let m := S.ncard
  have hA : Nat.card A = m + 1 := Set.ncard_insert_of_notMem hv
  have hpos : 0 < m := hS.ncard_pos
  have hnonroot (x : A) (hx : x ≠ r) : 3 ≤ Nat.card (J.neighborSet x) := by
    have hxv : x.val ≠ v := fun e => hx (Subtype.ext e)
    have hxS : x.val ∈ S := (Set.mem_insert_iff.mp x.property).resolve_left hxv
    have hs : G.neighborSet x.val ⊆ A := by
      intro y hy
      exact Set.mem_insert_iff.mpr ((hsep x.val hxS y hy).elim Or.inr Or.inl)
    let f (y : G.neighborSet x.val) : J.neighborSet x :=
      ⟨⟨y.val,hs y.property⟩,y.property⟩
    exact (hG.2.2.1 x.val).trans (Nat.card_le_card_of_injective f (by
      intro y z he
      exact Subtype.ext (congrArg (fun w : J.neighborSet x => w.val.val) he)))
  have hdegree (x : S) : 2 ≤ Nat.card (D.neighborSet x) := by
    have h₁ := degree_induce_le_one_loss G x (hsep x.val x.property)
    have h₂ := hG.2.2.1 x.val
    change 2 ≤ Nat.card ((G.induce S).neighborSet x)
    omega
  have hincident (x : S) (hx : Nat.card (D.neighborSet x) < 3) : G.Adj v x.val := by
    by_contra ha
    have hs : G.neighborSet x.val ⊆ S := fun y hy => (hsep x.val x.property y hy).resolve_right
      (fun e => ha (e ▸ hy).symm)
    have hh := hG.2.2.1 x.val
    simp only [D,Nat.card_eq_fintype_card, card_neighborSet_eq_degree,
      degree_induce_of_neighborSet_subset hs] at hx
    rw [Nat.card_eq_fintype_card, card_neighborSet_eq_degree] at hh
    omega
  have hcount : Nat.card {x : S // Nat.card (D.neighborSet x) < 3} ≤ Nat.card (J.neighborSet r) := by
    let f (x : {x : S // Nat.card (D.neighborSet x) < 3}) : J.neighborSet r :=
      ⟨⟨x.val.val,Set.mem_insert_of_mem _ x.val.property⟩,hincident x.val x.property⟩
    exact Nat.card_le_card_of_injective f (by
      intro x y he
      exact Subtype.ext (Subtype.ext (congrArg (fun w : J.neighborSet r => w.val.val) he)))
  have hroot : Nat.card (J.neighborSet r) = 2 := by
    apply le_antisymm
    · by_contra! h
      exact order_minimal_no_power_induce hG A
        (hG.2.2.2 _ J ⟨r⟩ (fun x => by
          by_cases hx : x = r
          · subst x; omega
          · exact hnonroot x hx) (by omega))
    · by_contra! h
      have hx : Nat.card {x : S // Nat.card (D.neighborSet x) < 3} ≤ 1 := by omega
      letI : Nonempty S := hS.coe_sort
      have hex : ∃ a : S, ∀ x : S, x ≠ a → 3 ≤ Nat.card (D.neighborSet x) := by
        let L := Finset.univ.filter (fun x : S => Nat.card (D.neighborSet x) < 3)
        have hcard : L.card ≤ 1 := by
          rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype L (by
            simp only [L, Finset.mem_filter,Finset.mem_univ,true_and,implies_true])] at hx
          exact hx
        obtain ⟨a,ha⟩ := Finset.card_le_one_iff_subset_singleton.mp hcard
        exact ⟨a,fun x hxa => Nat.le_of_not_gt (fun hl =>
          hxa (Finset.mem_singleton.mp (ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl⟩))))⟩
      obtain ⟨a,ha⟩ := hex
      exact order_minimal_no_power_induce hG S
        (powerCycle_of_small_graph_with_one_degree_two G hG D a (hdegree a) ha (by change 2*m-1 < _; omega))
  have heq : 2 * m + 1 = Nat.card V := by
    by_contra! h
    exact order_minimal_no_power_induce hG A
      (powerCycle_of_small_graph_with_one_degree_two G hG J r hroot.ge hnonroot (by omega))
  have hbnd : Nat.card {x : S // Nat.card (D.neighborSet x) = 2} ≤ 2 := by
    have hb := Nat.card_le_card_of_injective
      (fun x : {x : S // Nat.card (D.neighborSet x) = 2} =>
        (⟨x.val,by rw [x.property]; decide⟩ : {x : S // Nat.card (D.neighborSet x) < 3}))
      (fun x y he => Subtype.ext (congrArg (fun z : {x : S // Nat.card (D.neighborSet x) < 3} => z.val) he))
    omega
  let f : D →g G := ⟨Subtype.val,fun h => h⟩
  exact ⟨heq,small_shore_near_dyadic_cycle hG D f Subtype.val_injective hS.coe_sort
    (by change 2*m-3 < _; omega) (by change m < _; omega) hdegree hbnd⟩

/-- The vertices of one component of the graph obtained by deleting a vertex. -/
def componentShore (G : SimpleGraph V) (v : V)
    (C : (G.induce ({v} : Set V)ᶜ).ConnectedComponent) : Set V :=
  Subtype.val '' C.supp

/-- If deleting a vertex of an order-minimal counterexample disconnects it,
there are exactly two equal-order components, each having a near-dyadic cycle. -/
theorem near_dyadic_cycles_of_cut_vertex [Fintype V] {G : SimpleGraph V}
    (hG : IsOrderMinimalCounterexample G) (v : V)
    (hasCut : ∃ C D : (G.induce ({v} : Set V)ᶜ).ConnectedComponent, C ≠ D) :
    ∃ C D : (G.induce ({v} : Set V)ᶜ).ConnectedComponent,
      C ≠ D ∧ (∀ E, E = C ∨ E = D) ∧
      ∀ E, 2 * (componentShore G v E).ncard + 1 = Nat.card V ∧
        ∃ j ≥ 2, 2^j ≤ (componentShore G v E).ncard - 1 ∧
          (HasCycleLength (G.induce (componentShore G v E)) (2^j + 1) ∨
            HasCycleLength (G.induce (componentShore G v E)) (2^j + 3)) := by
  classical
  let U : Set V := ({v} : Set V)ᶜ
  let K := G.induce U
  let S := componentShore G v
  obtain ⟨C₀,D₀,hcut⟩ := hasCut
  letI : Nonempty K.ConnectedComponent := ⟨C₀⟩
  letI : Fintype K.ConnectedComponent := Fintype.ofFinite _
  obtain ⟨C,_,hC⟩ := Finset.exists_min_image (Finset.univ : Finset K.ConnectedComponent)
    (fun E => (S E).ncard) Finset.univ_nonempty
  have chooseD : ∃ D : K.ConnectedComponent, C ≠ D := by
    by_cases he : C = C₀
    · exact ⟨D₀,he ▸ hcut⟩
    · exact ⟨C₀,he⟩
  obtain ⟨D,hD⟩ := chooseD
  have hsub (E : K.ConnectedComponent) : S E ⊆ U := by
    rintro x ⟨y,_,rfl⟩
    exact y.property
  have hne (E : K.ConnectedComponent) : (S E).Nonempty := E.nonempty_supp.image _
  have hv (E : K.ConnectedComponent) : v ∉ S E := fun hc => hsub E hc rfl
  have hsep (E : K.ConnectedComponent) (x : V) (hx : x ∈ S E) (y : V)
      (hxy : G.Adj x y) : y ∈ S E ∨ y = v := by
    by_cases hy : y = v
    · exact Or.inr hy
    · obtain ⟨x',hx',rfl⟩ := hx
      let y' : U := ⟨y,hy⟩
      exact Or.inl ⟨y', (E.mem_supp_congr_adj (show K.Adj x' y' from hxy)).mp hx',rfl⟩
  have hdisj {E F : K.ConnectedComponent} (hEF : E ≠ F) : Disjoint (S E) (S F) := by
    apply Set.disjoint_left.mpr
    rintro x ⟨a,ha,rfl⟩ ⟨b,hb,hab⟩
    have eq : b = a := Subtype.ext hab
    subst b
    exact hEF (((E.mem_supp_iff a).mp ha).symm.trans ((F.mem_supp_iff a).mp hb))
  have hu : U.ncard + 1 = Nat.card V := by
    rw [Nat.add_comm, ← Set.ncard_singleton v]
    exact Set.ncard_add_ncard_compl _
  have hsum {E F : K.ConnectedComponent} (hEF : E ≠ F) :
      (S E).ncard + (S F).ncard + 1 ≤ Nat.card V := by
    rw [← Set.ncard_union_eq (hdisj hEF),← hu]
    exact Nat.add_le_add_right (Set.ncard_le_ncard (Set.union_subset (hsub E) (hsub F))) _
  have hCD := hsum hD
  have hmin (E : K.ConnectedComponent) := hC E (Finset.mem_univ E)
  obtain ⟨heq,hcy⟩ := two_port_shore hG (hne C) (hv C) (hsep C) (by have := hmin D; omega)
  have hsize (E : K.ConnectedComponent) (hCE : C ≠ E) :
      (S E).ncard = (S C).ncard := by
    have hmin' := hmin E
    have hsum' := hsum hCE
    omega
  have hcover (E : K.ConnectedComponent) : E = C ∨ E = D := by
    by_contra! hn
    have hDE : Disjoint (S C ∪ S D) (S E) :=
      (hdisj hn.1.symm).union_left (hdisj hn.2.symm)
    have hc : (((S C ∪ S D) ∪ S E).ncard) ≤ U.ncard :=
      Set.ncard_le_ncard (Set.union_subset (Set.union_subset (hsub C) (hsub D)) (hsub E))
    rw [Set.ncard_union_eq hDE, Set.ncard_union_eq (hdisj hD), hsize D hD] at hc
    have hp := (hne E).ncard_pos
    omega
  refine ⟨C,D,hD,hcover,?_⟩
  intro E
  rcases hcover E with he | he
  · exact he.symm ▸ ⟨heq,hcy⟩
  · have hsizeD : 2 * (S D).ncard + 1 ≤ Nat.card V := by rw [hsize D hD,heq]
    exact he.symm ▸ two_port_shore hG (hne D) (hv D) (hsep D) hsizeD

/-- A block with only two external attachment vertices and at most one
external neighbour at each satisfies the shore lemma at half order. -/
theorem near_dyadic_cycle_of_two_port_block [Fintype V] {G : SimpleGraph V}
    (hG : IsOrderMinimalCounterexample G) (S : Set V) (hne : S.Nonempty)
    (hsize : 2 * S.ncard ≤ Nat.card V) (u v : V)
    (hports : ∀ ⦃x y⦄, x ∈ S → y ∉ S → G.Adj x y → x = u ∨ x = v)
    (hunique : ∀ ⦃x y z⦄, x ∈ S → y ∉ S → z ∉ S → G.Adj x y → G.Adj x z → y = z) :
    ∃ j ≥ 2, 2^j ≤ S.ncard - 1 ∧
      (HasCycleLength (G.induce S) (2^j + 1) ∨ HasCycleLength (G.induce S) (2^j + 3)) := by
  classical
  let D := G.induce S
  have hmono (x : S) (hx : ∀ y, G.Adj x.val y → y ∈ S) :
      Nat.card (G.neighborSet x.val) ≤ Nat.card (D.neighborSet x) := by
    let f (y : G.neighborSet x.val) : D.neighborSet x := ⟨⟨y.val,hx _ y.property⟩,y.property⟩
    exact Nat.card_le_card_of_injective f (fun y z h =>
      Subtype.ext (congrArg (fun w : D.neighborSet x => w.val.val) h))
  have hm (x : S) : 2 ≤ Nat.card (D.neighborSet x) := by
    have hd := hG.2.2.1 x.val
    by_cases hx : ∃ y ∉ S, G.Adj x.val y
    · obtain ⟨y,hy,hxy⟩ := hx
      have hdeg := degree_induce_le_one_loss G x (v := y) (fun z hadj => by
        by_cases hz : z ∈ S
        · exact Or.inl hz
        · exact Or.inr (hunique x.property hz hy hadj hxy))
      change 2 ≤ Nat.card ((G.induce S).neighborSet x)
      omega
    · have hdeg := hmono x (fun y hy => by by_contra hyn; exact hx ⟨y,hyn,hy⟩)
      omega
  have hb : Nat.card {x : S // Nat.card (D.neighborSet x) = 2} ≤ 2 := by
    let f (x : {x : S // Nat.card (D.neighborSet x) = 2}) : ({u,v} : Set V) :=
      ⟨x.val.val,by
        by_contra hx
        have hdeg := hmono x.val (fun y hy => by
          by_contra hyn
          exact hx (hports x.val.property hyn hy))
        have hh := hG.2.2.1 x.val.val
        have hxx := x.property
        omega⟩
    have hc := Nat.card_le_card_of_injective f (by
      intro x y h
      exact Subtype.ext (Subtype.ext (congrArg (fun z : ({u,v} : Set V) => z.val) h)))
    have hbound : Nat.card ({u,v} : Set V) ≤ 2 :=
      (Set.ncard_insert_le u {v}).trans (by simp)
    exact hc.trans hbound
  let f : D →g G := ⟨Subtype.val,fun h => h⟩
  have hp := hne.ncard_pos
  exact small_shore_near_dyadic_cycle hG D f Subtype.val_injective hne.coe_sort
    (by change 2 * S.ncard - 3 < _; omega) (by change S.ncard < _; omega) hm hb

/-- Pairwise disjoint blocks have at most one block above half order. The
cycles furnished in the other blocks live in their disjoint vertex sets. -/
theorem near_dyadic_cycles_of_disjoint_two_port_blocks [Fintype V] {G : SimpleGraph V}
    (hG : IsOrderMinimalCounterexample G) {I : Type*} (S : I → Set V)
    (hne : ∀ i, (S i).Nonempty) (hdisj : Pairwise (fun i j => Disjoint (S i) (S j)))
    (port : I → Bool → V)
    (hports : ∀ i, ∀ ⦃x y⦄, x ∈ S i → y ∉ S i → G.Adj x y → x = port i false ∨ x = port i true)
    (hunique : ∀ i, ∀ ⦃x y z⦄, x ∈ S i → y ∉ S i → z ∉ S i → G.Adj x y → G.Adj x z → y = z) :
    (∀ i, 2 * (S i).ncard ≤ Nat.card V →
      ∃ j ≥ 2, 2^j ≤ (S i).ncard - 1 ∧
        (HasCycleLength (G.induce (S i)) (2^j + 1) ∨ HasCycleLength (G.induce (S i)) (2^j + 3))) ∧
    (∀ i j, Nat.card V < 2 * (S i).ncard → Nat.card V < 2 * (S j).ncard → i = j) := by
  refine ⟨fun i hs => near_dyadic_cycle_of_two_port_block hG (S i) (hne i) hs
    (port i false) (port i true) (hports i) (hunique i),?_⟩
  intro i j hi hj
  by_contra hn
  have h := Set.ncard_le_ncard (Set.subset_univ (S i ∪ S j))
  rw [Set.ncard_union_eq (hdisj hn),Set.ncard_univ] at h
  omega

end Erdos64.ShortCycleReductions
