import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Finite.Basic

/-!
# Finite components detected by a list of colours

No local finiteness assumption is needed. Starting from one vertex, grow
a finite connected set one boundary edge at a time. The same argument
bounds the length of the paths needed to traverse a small component.
-/

namespace Pseudo

variable {X : Type*} {G H : X → X → Prop} {x y z : X} {n m : ℕ}

def Walk (G : X → X → Prop) : ℕ → X → X → Prop
  | 0, x, y => x = y
  | k + 1, x, y => ∃ z, G x z ∧ Walk G k z y

def Conn (G : X → X → Prop) (x y : X) : Prop := ∃ k, Walk G k x y

def Sym (G : X → X → Prop) : Prop := ∀ ⦃x y⦄, G x y → G y x

theorem Walk.single (h : G x y) : Walk G 1 x y := ⟨y, h, rfl⟩

theorem Walk.add (h : Walk G n x y) (g : Walk G m y z) : Walk G (n + m) x z := by
  induction n generalizing x with
  | zero =>
    rw [Nat.zero_add]
    change x = y at h
    rwa [h]
  | succ n ih =>
    rw [Nat.succ_add]
    obtain ⟨v, hv, h'⟩ := h
    exact ⟨v, hv, ih h'⟩

theorem Walk.rev (hs : Sym G) (h : Walk G n x y) : Walk G n y x := by
  induction n generalizing x with
  | zero => exact Eq.symm (show x = y from h)
  | succ n ih =>
    obtain ⟨v, hv, h'⟩ := h
    exact (ih h').add (Walk.single (hs hv))

theorem Walk.mono (sub : ∀ ⦃x y⦄, G x y → H x y) (h : Walk G n x y) :
    Walk H n x y := by
  induction n generalizing x with
  | zero => exact (show x = y from h)
  | succ n ih =>
    obtain ⟨v, hv, h'⟩ := h
    exact ⟨v, sub hv, ih h'⟩

theorem Walk.collapse {R : X → X → Prop} (he : Equivalence R)
    (hR : ∀ ⦃x y⦄, G x y → R x y) (h : Walk G n x y) : R x y := by
  induction n generalizing x with
  | zero =>
    change x = y at h
    rw [h]
    exact he.refl _
  | succ n ih =>
    obtain ⟨v, hv, h'⟩ := h
    exact he.trans (hR hv) (ih h')

theorem Conn.refl (G : X → X → Prop) (x : X) : Conn G x x := ⟨0, rfl⟩

theorem Conn.edge (h : G x y) : Conn G x y := ⟨1, Walk.single h⟩

theorem Conn.trans (u : Conn G x y) (v : Conn G y z) : Conn G x z := by
  obtain ⟨i, hi⟩ := u
  obtain ⟨j, hj⟩ := v
  exact ⟨i + j, hi.add hj⟩

theorem Conn.symm (hs : Sym G) (u : Conn G x y) : Conn G y x := by
  obtain ⟨i, hi⟩ := u
  exact ⟨i, hi.rev hs⟩

theorem Conn.equiv (hs : Sym G) : Equivalence (Conn G) :=
  ⟨Conn.refl G, Conn.symm hs, Conn.trans⟩

theorem Conn.mono (sub : ∀ ⦃x y⦄, G x y → H x y) (h : Conn G x y) : Conn H x y := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i, hi.mono sub⟩

theorem Conn.collapse {R : X → X → Prop} (he : Equivalence R)
    (hR : ∀ ⦃x y⦄, G x y → R x y) (h : Conn G x y) : R x y := by
  obtain ⟨i, hi⟩ := h
  exact hi.collapse he hR

theorem Walk.boundary {s : Finset X} (h : Walk G n x y) (hx : x ∈ s) (hy : y ∉ s) :
    ∃ v ∈ s, ∃ w ∉ s, G v w := by
  induction n generalizing x with
  | zero =>
    change x = y at h
    exact (hy (h ▸ hx)).elim
  | succ n ih =>
    obtain ⟨v, hv, h'⟩ := h
    by_cases hvs : v ∈ s
    · exact ih h' hvs
    · exact ⟨x, hx, v, hvs, hv⟩

/-- A growing set rooted at x, with a diameter bound that tracks size. -/
structure Patch (G : X → X → Prop) (x : X) (s : Finset X) : Prop where
  root : x ∈ s
  inside : ∀ v ∈ s, Conn G x v
  diam : ∀ a ∈ s, ∀ b ∈ s, ∃ k < s.card, Walk G k a b

theorem Patch.grow {s : Finset X} (hs : Sym G) (p : Patch G x s)
    (out : ∃ y, Conn G x y ∧ y ∉ s) :
    ∃ t : Finset X, t.card = s.card + 1 ∧ Patch G x t := by
  classical
  obtain ⟨y, ⟨n, h⟩, hy⟩ := out
  obtain ⟨v, hv, w, hw, hvw⟩ := h.boundary p.root hy
  have size := Finset.card_insert_of_not_mem hw
  refine ⟨insert w s, size, Finset.mem_insert_of_mem p.root, ?_, ?_⟩
  · intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact (p.inside v hv).trans (Conn.edge hvw)
    · exact p.inside u hu
  · intro a ha b hb
    rw [size]
    rcases Finset.mem_insert.mp ha with rfl | ha' <;>
      rcases Finset.mem_insert.mp hb with rfl | hb'
    · exact ⟨0, Nat.zero_lt_succ _, rfl⟩
    · obtain ⟨k, hk, path⟩ := p.diam v hv b hb'
      exact ⟨k + 1, Nat.succ_lt_succ hk, v, hs hvw, path⟩
    · obtain ⟨k, hk, path⟩ := p.diam a ha' v hv
      exact ⟨k + 1, Nat.succ_lt_succ hk, path.add (Walk.single hvw)⟩
    · obtain ⟨k, hk, path⟩ := p.diam a ha' b hb'
      exact ⟨k, Nat.lt_succ_of_lt hk, path⟩

theorem bounded_component (hs : Sym G) (x : X) (m : ℕ)
    (exclude : ∀ s : Finset X, Patch G x s → s.card = m + 1 → False) :
    ∃ s : Finset X, s.card ≤ m ∧ Patch G x s ∧ ∀ y, Conn G x y → y ∈ s := by
  classical
  by_contra h
  have step (k : ℕ) (hk : k ≤ m) : ∃ s : Finset X, s.card = k + 1 ∧ Patch G x s := by
    induction k with
    | zero =>
      refine ⟨{x}, Finset.card_singleton _, Finset.mem_singleton_self _, ?_, ?_⟩
      · intro v hv
        rw [Finset.mem_singleton.mp hv]
        exact Conn.refl _ _
      · intro a ha b hb
        rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]
        exact ⟨0, by simp, rfl⟩
    | succ k ih =>
      obtain ⟨s, hcard, hp⟩ := ih (Nat.le_of_succ_le hk)
      have out : ∃ y, Conn G x y ∧ y ∉ s := by
        by_contra! hh
        exact h ⟨s, hcard.le.trans hk, hp, hh⟩
      obtain ⟨t, ht, hpt⟩ := hp.grow hs out
      exact ⟨t, ht.trans (congrArg Nat.succ hcard), hpt⟩
  obtain ⟨s, hcard, hp⟩ := step m (le_refl m)
  exact exclude s hp hcard

/-- A proper colouring of a graph power, including length zero harmlessly. -/
def Separates (G : X → X → Prop) (m : ℕ) (c : X → ℕ) : Prop :=
  ∀ ⦃a b k⦄, k ≤ m → Walk G k a b → c a = c b → a = b

theorem component_list_bound (hs : Sym G) (x : X) (sub : ∀ ⦃a b⦄, G a b → H a b)
    {c : X → ℕ} (sep : Separates H m c) {s : Finset ℕ} (size : s.card ≤ m)
    (inList : ∀ y, Conn G x y → c y ∈ s) :
    ∃ t : Finset X, t.card ≤ s.card ∧ ∀ y, y ∈ t ↔ Conn G x y := by
  obtain ⟨t, hsize, hp, hfull⟩ := bounded_component hs x s.card (by
    intro t p ht
    have hle : t.card ≤ s.card := by
      refine Finset.card_le_card_of_injOn c (fun a ha => inList a (p.inside a ha)) ?_
      intro a ha b hb heq
      obtain ⟨k, hk, path⟩ := p.diam a ha b hb
      have hkm : k ≤ m := by omega
      exact sep hkm (path.mono sub) heq
    omega)
  exact ⟨t, hsize, fun y => ⟨hp.inside y, hfull y⟩⟩

end Pseudo

#print axioms Pseudo.Walk.single
#print axioms Pseudo.Walk.add
#print axioms Pseudo.Walk.rev
#print axioms Pseudo.Walk.mono
#print axioms Pseudo.Walk.collapse
#print axioms Pseudo.Conn.refl
#print axioms Pseudo.Conn.edge
#print axioms Pseudo.Conn.trans
#print axioms Pseudo.Conn.symm
#print axioms Pseudo.Conn.equiv
#print axioms Pseudo.Conn.mono
#print axioms Pseudo.Conn.collapse
#print axioms Pseudo.Walk.boundary
#print axioms Pseudo.Patch.grow
#print axioms Pseudo.bounded_component
#print axioms Pseudo.component_list_bound
