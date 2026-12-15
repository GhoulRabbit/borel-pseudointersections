import PForward

/-!
# The converse and the equivalence

Intersect the first n rows over an entire finite class. Invariance is
as sets of rows, so repetitions and the ordering may depend on x.
The least acceptable integer is measurable and constant on that class.
-/

namespace Pseudo
noncomputable section
open scoped Classical

variable {X : Type*} [MeasurableSpace X] {E : X → X → Prop}

theorem ms_range {a : ℕ → X → ℕ} (ha : ∀ n, Measurable (a n)) :
    Measurable fun x => Set.range fun n => a n x := by
  apply measurable_set_iff.mpr
  intro k
  exact Measurable.exists fun n => ms_rel_nat Eq (ha n) measurable_const

theorem range_infinite {a : ℕ → ℕ} (h : ∀ n, n ≤ a n) : (Set.range a).Infinite :=
  infinite_of_large fun n => ⟨a (n+1), ⟨n+1,rfl⟩, h (n+1)⟩

theorem range_almost {a : ℕ → ℕ} {S : Set ℕ} {k : ℕ}
    (h : ∀ n ≥ k, a n ∈ S) : (Set.range a \ S).Finite := by
  apply ((Set.finite_lt_nat k).image a).subset
  rintro t ⟨⟨n,rfl⟩, ht⟩
  exact ⟨n, lt_of_not_ge fun hn => ht (h n hn), rfl⟩

theorem range_agree {a b : ℕ → ℕ} {k : ℕ} (h : ∀ n ≥ k, a n = b n) :
    AlmostEq (Set.range a) (Set.range b) :=
  ⟨range_almost (k := k) fun n hn => ⟨n, (h n hn).symm⟩,
    range_almost (k := k) fun n hn => ⟨n, h n hn⟩⟩

namespace Exhausts

variable {R : ℕ → X → X → Prop} (r : Exhausts E R)
    {A : ℕ → X → Set ℕ}

include r in
theorem sub {n : ℕ} {x y : X} (h : R n x y) : E x y :=
  (r.cover x y).mpr ⟨n,h⟩

def accept (R : ℕ → X → X → Prop) (A : ℕ → X → Set ℕ)
    (n : ℕ) (x : X) (k : ℕ) : Prop :=
  n ≤ k ∧ ∀ y, R n x y → ∀ i < n, k ∈ A i y

include r

theorem accept_exists (hc : Centered A)
    (ha : ∀ ⦃x y⦄, E x y → Set.range (fun i => A i x) = Set.range (fun i => A i y))
    (n : ℕ) (x : X) : ∃ k, accept R A n x k := by
  let D := {y // R n x y} × Fin n
  letI : Fintype {y // R n x y} := (r.finite n x).fintype
  have findIndex (d : D) : ∃ j, A j x = A d.2.val d.1.val := by
    change A d.2.val d.1.val ∈ Set.range (fun i => A i x)
    rw [ha (r.sub d.1.property)]
    exact ⟨_,rfl⟩
  let index := fun d => (findIndex d).choose
  let s := (Finset.univ : Finset D).image index
  obtain ⟨k,hk,hgt⟩ := (hc x s).exists_gt n
  refine ⟨k,hgt.le,?_⟩
  intro y hy i hi
  let d : D := (⟨y,hy⟩,⟨i,hi⟩)
  have hx : k ∈ A (index d) x := hk _ (Finset.mem_image.mpr ⟨d, Finset.mem_univ _, rfl⟩)
  have hrow : A (index d) x = A i y := (findIndex d).choose_spec
  rwa [hrow] at hx

theorem accept_meas (e : Listing E) (hm : ∀ i, Measurable (A i)) (n k : ℕ) :
    Measurable fun x => accept R A n x k := by
  have test : Measurable fun x =>
      n ≤ k ∧ ∀ j, R n x (e.enum j x) → ∀ i < n, k ∈ A i (e.enum j x) := by
    apply Measurable.and measurable_const
    apply Measurable.forall
    intro j
    apply Measurable.imp ((r.measurable n).pull measurable_id (e.meas j))
    apply Measurable.forall
    intro i
    exact measurable_const.imp ((measurable_set_iff.mp (hm i) k).comp (e.meas j))
  apply ms_equiv test
  intro x
  constructor
  · rintro ⟨hkn, ht⟩
    refine ⟨hkn, ?_⟩
    intro y hxy
    obtain ⟨j, rfl⟩ := (e.all x y).mp (r.sub hxy)
    exact ht j hxy
  · rintro ⟨hkn, ht⟩
    exact ⟨hkn, fun _ => ht _⟩

theorem property (e : Listing E) : PropertyP E := by
  intro A hm hc ha
  have ex := r.accept_exists hc ha
  let a := fun n x => Nat.find (ex n x)
  have good (n : ℕ) (x : X) : accept R A n x (a n x) := Nat.find_spec (ex n x)
  have ms (n : ℕ) : Measurable (a n) :=
    measurable_find (ex n) fun k => (r.accept_meas e hm n k).setOf
  have le (n : ℕ) (x y : X) (h : R n x y) : a n x ≤ a n y := by
    apply Nat.find_min' (ex n x)
    exact ⟨(good n y).1, fun z hz =>
      (good n y).2 z ((r.equiv n).trans ((r.equiv n).symm h) hz)⟩
  refine ⟨fun x => Set.range fun n => a n x, ms_range ms,
    fun x => range_infinite fun n => (good n x).1, ?_, ?_⟩
  · intro x i
    exact range_almost (k := i+1) fun n hn =>
      (good n x).2 x ((r.equiv n).refl x) i hn
  · intro x y hxy
    obtain ⟨k,hk⟩ := (r.cover x y).mp hxy
    exact range_agree (k := k) fun n hn =>
      Nat.le_antisymm (le n x y (r.inc hn hk)) (le n y x ((r.equiv n).symm (r.inc hn hk)))

end Exhausts

/-- Theorem 1.1 for an explicitly listed relation. Countable separation
suffices. The measurable listing is the only descriptive-set-theoretic input. -/
theorem propertyP_iff_hyperfinite [MeasurableSpace.CountablySeparated X]
    (he : Equivalence E) (e : Listing E) : PropertyP E ↔ Hyperfinite E :=
  ⟨e.property_to_hyperfinite he, fun ⟨_, r⟩ => r.property e⟩

end
end Pseudo

#print axioms Pseudo.ms_range
#print axioms Pseudo.range_infinite
#print axioms Pseudo.range_almost
#print axioms Pseudo.range_agree
#print axioms Pseudo.Exhausts.sub
#print axioms Pseudo.Exhausts.accept_exists
#print axioms Pseudo.Exhausts.accept_meas
#print axioms Pseudo.Exhausts.property
#print axioms Pseudo.propertyP_iff_hyperfinite
