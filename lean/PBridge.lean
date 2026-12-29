import PFamily

/-!
# The statement in the original measurable spaces

The Lusin–Novikov input consists of partial measurable maps, with their
domains, whose graphs cover the given equivalence relation. Totalizing
them by the identity produces a listing. The original formulation uses
a measurable map into a sequence of infinite subsets of the naturals.
-/

namespace Pseudo
noncomputable section
open scoped Classical

variable {X : Type*} [MeasurableSpace X] {E : X → X → Prop}

structure PartialListing (E : X → X → Prop) where
  dom : ℕ → Set X
  dom_meas : ∀ i, MeasurableSet (dom i)
  map : ∀ i, dom i → X
  map_meas : ∀ i, Measurable (map i)
  graph : ∀ x y, E x y ↔ ∃ i, ∃ h : x ∈ dom i, map i ⟨x,h⟩ = y

def PartialListing.total (d : PartialListing E) (he : Equivalence E) : Listing E where
  enum i x := if h : x ∈ d.dom i then d.map i ⟨x,h⟩ else x
  meas i := (d.map_meas i).dite measurable_subtypeVal (d.dom_meas i)
  all x y := by
    constructor
    · intro h
      obtain ⟨i,hi,e⟩ := (d.graph x y).mp h
      exact ⟨i,by rw [dite_eq_left hi]; exact e⟩
    · rintro ⟨i, rfl⟩
      by_cases hi : x ∈ d.dom i
      · rw [dite_eq_left hi]
        exact (d.graph _ _).mpr ⟨i, hi, rfl⟩
      · rw [dite_eq_right hi]
        exact he.refl _

abbrev InfSet := {s : Set ℕ // s.Infinite}

def CSProperty (E : X → X → Prop) : Prop :=
  ∀ φ : X → ℕ → InfSet, Measurable φ →
    (∀ ⦃x y⦄, E x y → Set.range (φ x) = Set.range (φ y)) →
    (∀ x (s : Finset ℕ), {k | ∀ i ∈ s, k ∈ (φ x i).val}.Infinite) →
    ∃ ψ : X → InfSet, Measurable ψ ∧
      (∀ ⦃x y⦄, E x y → AlmostEq (ψ x).val (ψ y).val) ∧
      (∀ x i, ((ψ x).val \ (φ x i).val).Finite)

theorem lift_range (f g : ℕ → InfSet) :
    Set.range f = Set.range g ↔
      Set.range (fun i => (f i).val) = Set.range (fun i => (g i).val) := by
  constructor
  · intro h
    have e := congrArg (fun s : Set InfSet => Subtype.val '' s) h
    simpa only [← Set.range_comp, Function.comp_def] using e
  · intro h
    ext t
    have e : t.val ∈ Set.range (fun i => (f i).val) ↔
        t.val ∈ Set.range (fun i => (g i).val) := by rw [h]
    simpa only [Set.mem_range, Subtype.ext_iff] using e

theorem cs_equiv : CSProperty E ↔ PropertyP E := by
  constructor
  · intro h A hm hc ha
    have inf (x : X) (i : ℕ) : (A i x).Infinite := by
      intro hf
      exact hc x {i} (hf.subset fun _ h' => h' i (Finset.mem_singleton_self _))
    let φ := fun x i => (⟨A i x,inf x i⟩ : InfSet)
    have mp : Measurable φ := measurable_pi_iff.mpr fun i => (hm i).subtype_mk
    obtain ⟨ψ,mψ,hψ,hrow⟩ := h φ mp
      (fun x y hxy => (lift_range (φ x) (φ y)).mpr (ha hxy)) hc
    exact ⟨fun x => (ψ x).val,measurable_subtypeVal.comp mψ,
      fun x => (ψ x).property,hrow,hψ⟩
  · intro h φ mp ha hc
    let A := fun i x => (φ x i).val
    have hm (i : ℕ) : Measurable (A i) :=
      measurable_subtypeVal.comp ((measurable_pi_apply i).comp mp)
    obtain ⟨P,hP,hi,hrow,hψ⟩ := h A hm hc
      (fun x y hxy => (lift_range (φ x) (φ y)).mp (ha hxy))
    exact ⟨fun x => ⟨P x,hi x⟩,hP.subtype_mk,hψ,hrow⟩

/-- Theorem 1.1 with the partial measurable maps supplied by Lusin–Novikov. -/
theorem pseudointersections_iff_hyperfinite [MeasurableSpace.CountablySeparated X]
    (he : Equivalence E) (d : PartialListing E) : CSProperty E ↔ Hyperfinite E :=
  cs_equiv.trans (propertyP_iff_hyperfinite he (d.total he))

end
end Pseudo

#print axioms Pseudo.lift_range
#print axioms Pseudo.cs_equiv
#print axioms Pseudo.pseudointersections_iff_hyperfinite
