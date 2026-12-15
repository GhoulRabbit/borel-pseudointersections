import PWalk
import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Pairing
import Mathlib.Logic.Encodable.Pi
import Mathlib.Data.Finset.Max

/-!
# Countable measurable relations

The input of the formalization is a relation with an explicit measurable
enumeration of each section. This is the output of Lusin–Novikov used
here. No invariance of the enumeration is assumed. The measurable space
need only have countably many measurable sets separating its points.
-/

namespace Pseudo

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

def BRel (R : X → X → Prop) : Prop := Measurable (fun p : X × X => R p.1 p.2)

theorem BRel.pull {R : X → X → Prop} (h : BRel R) {f g : Y → X}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun y => R (f y) (g y) :=
  Measurable.comp h (hf.prodMk hg)

theorem ms_equiv {f g : Y → Prop} (hf : Measurable f) (h : ∀ y, f y ↔ g y) :
    Measurable g := (funext (fun y => propext (h y)) : f = g) ▸ hf

theorem ms_eq [MeasurableSpace.CountablySeparated X] {f g : Y → X}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun y => f y = g y := by
  obtain ⟨a, ha, ia⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated X
  have h : Measurable fun y => ∀ i : ℕ, a (f y) i = a (g y) i := by
    apply Measurable.forall
    intro i
    have hbit : Measurable fun x => a x i := (measurable_pi_apply i).comp ha
    exact (measurable_of_countable (fun p : Bool × Bool => p.1 = p.2)).comp
      ((hbit.comp hf).prodMk (hbit.comp hg))
  exact ms_equiv h fun y => ⟨fun e => ia (funext e), fun e i => by rw [e]⟩

theorem ms_rel_nat {f g : Y → ℕ} (r : ℕ → ℕ → Prop) (hf : Measurable f)
    (hg : Measurable g) : Measurable fun y => r (f y) (g y) :=
  (measurable_of_countable (fun u : ℕ × ℕ => r u.1 u.2)).comp (hf.prodMk hg)

/-- An exhaustion by finite-class measurable equivalence relations. -/
structure Exhausts (E : X → X → Prop) (R : ℕ → X → X → Prop) : Prop where
  equiv : ∀ n, Equivalence (R n)
  measurable : ∀ n, BRel (R n)
  finite : ∀ n x, {y | R n x y}.Finite
  inc : ∀ ⦃n m x y⦄, n ≤ m → R n x y → R m x y
  cover : ∀ x y, E x y ↔ ∃ n, R n x y

def Hyperfinite (E : X → X → Prop) : Prop := ∃ R, Exhausts E R

/-- Agreement modulo a finite symmetric difference. -/
def AlmostEq (P Q : Set ℕ) : Prop := (P \ Q).Finite ∧ (Q \ P).Finite

/-- Centeredness includes the one-element case, hence each row is infinite. -/
def Centered (A : ℕ → X → Set ℕ) : Prop :=
  ∀ x (s : Finset ℕ), {k | ∀ i ∈ s, k ∈ A i x}.Infinite

/-- Property p, with zero-based row numbers. The input is invariant as a family,
with no coherent ordering requirement. -/
def PropertyP (E : X → X → Prop) : Prop :=
  ∀ A : ℕ → X → Set ℕ, (∀ i, Measurable (A i)) → Centered A →
    (∀ ⦃x y⦄, E x y → Set.range (fun i => A i x) = Set.range (fun i => A i y)) →
    ∃ P : X → Set ℕ, Measurable P ∧ (∀ x, (P x).Infinite) ∧
      (∀ x i, (P x \ A i x).Finite) ∧ (∀ ⦃x y⦄, E x y → AlmostEq (P x) (P y))

/-- Lusin–Novikov enumeration, with repeated values allowed. -/
structure Listing (E : X → X → Prop) where
  enum : ℕ → X → X
  meas : ∀ i, Measurable (enum i)
  all : ∀ x y, E x y ↔ ∃ i, enum i x = y

variable {E F : X → X → Prop}

namespace Listing

variable (e : Listing E)

/-- Use reciprocal occurrences. Then the first m entries of each row
give at most m neighbours, without requiring partial injections. -/
def link (m : ℕ) (x y : X) : Prop :=
  (∃ i < m, e.enum i x = y) ∧ (∃ j < m, e.enum j y = x)

theorem linkSym (m : ℕ) : Sym (e.link m) := fun _ _ h => h.symm

theorem linkInc {n m : ℕ} (hn : n ≤ m) {x y : X} (h : e.link n x y) :
    e.link m x y := by
  obtain ⟨⟨i, hi, hx⟩, ⟨j, hj, hy⟩⟩ := h
  exact ⟨⟨i, lt_of_lt_of_le hi hn, hx⟩, ⟨j, lt_of_lt_of_le hj hn, hy⟩⟩

theorem linkSub {n : ℕ} {x y : X} (h : e.link n x y) : E x y := by
  obtain ⟨i, _, hi⟩ := h.1
  exact (e.all x y).mpr ⟨i, hi⟩

theorem eventuallyLink (he : Equivalence E) {x y : X} (h : E x y) :
    ∃ n, ∀ m ≥ n, e.link m x y := by
  obtain ⟨i, hi⟩ := (e.all x y).mp h
  obtain ⟨j, hj⟩ := (e.all y x).mp (he.symm h)
  exact ⟨max i j + 1, fun _ hmn =>
    ⟨⟨i, by omega, hi⟩, ⟨j, by omega, hj⟩⟩⟩

variable [MeasurableSpace.CountablySeparated X]

theorem linkMeas (m : ℕ) : BRel (e.link m) := by
  unfold BRel link
  apply Measurable.and
  · apply Measurable.exists
    intro i
    exact measurable_const.and (ms_eq ((e.meas i).comp measurable_fst) measurable_snd)
  · apply Measurable.exists
    intro i
    exact measurable_const.and (ms_eq ((e.meas i).comp measurable_snd) measurable_fst)

include e

theorem walkMeas {G : X → X → Prop} (hG : BRel G)
    (sub : ∀ ⦃x y⦄, G x y → E x y) (k : ℕ) : BRel (Walk G k) := by
  induction k with
  | zero => exact ms_eq measurable_fst measurable_snd
  | succ k ih =>
    have h : Measurable fun p : X × X =>
        ∃ i, G p.1 (e.enum i p.1) ∧ Walk G k (e.enum i p.1) p.2 := by
      apply Measurable.exists
      intro i
      exact (hG.pull measurable_fst ((e.meas i).comp measurable_fst)).and
        (ih.pull ((e.meas i).comp measurable_fst) measurable_snd)
    apply ms_equiv h
    intro p
    constructor
    · rintro ⟨i, hi, hj⟩
      exact ⟨_, hi, hj⟩
    · rintro ⟨z, hz, hw⟩
      obtain ⟨i, hi⟩ := (e.all _ _).mp (sub hz)
      exact ⟨i, by rw [hi]; exact hz, by rw [hi]; exact hw⟩

theorem connMeas {G : X → X → Prop} (hG : BRel G)
    (sub : ∀ ⦃x y⦄, G x y → E x y) : BRel (Conn G) :=
  Measurable.exists fun k => e.walkMeas hG sub k

end Listing

end Pseudo

#print axioms Pseudo.BRel.pull
#print axioms Pseudo.ms_equiv
#print axioms Pseudo.ms_eq
#print axioms Pseudo.ms_rel_nat
#print axioms Pseudo.Listing.linkSym
#print axioms Pseudo.Listing.linkInc
#print axioms Pseudo.Listing.linkSub
#print axioms Pseudo.Listing.eventuallyLink
#print axioms Pseudo.Listing.linkMeas
#print axioms Pseudo.Listing.walkMeas
#print axioms Pseudo.Listing.connMeas
