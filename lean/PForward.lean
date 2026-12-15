import PRecover

/-!
# The implication from p to hyperfiniteness

Each row is a member of one fixed family on streams. Even though the
enumerations can differ arbitrarily within a class, they enumerate the
same family as sets. Apply p and retain only the pseudointersection
condition for the row attached to the point itself.
-/

namespace Pseudo

theorem infinite_of_large {s : Set ℕ} (h : ∀ n, ∃ k ∈ s, n < k) : s.Infinite := by
  intro hf
  obtain ⟨n, hn⟩ := hf.bddAbove
  obtain ⟨k, hk, hlt⟩ := h n
  exact Nat.not_le_of_gt hlt (hn hk)

theorem rows_centered (v : ℕ → Stream) (s : Finset ℕ) :
    {k | ∀ i ∈ s, k ∈ row (v i)}.Infinite := by
  apply infinite_of_large
  intro n
  let m := n + s.card + 1
  let t := s.image fun i => code (v i) m
  refine ⟨pack m t, ?_, lt_of_lt_of_le (show n < m by unfold m; omega) (Nat.left_le_pair _ _)⟩
  intro i hi
  apply pack_mem.mpr
  refine ⟨?_, Finset.card_image_le.trans (by unfold m; omega),
    Finset.mem_image.mpr ⟨i, hi, rfl⟩⟩
  intro u hu
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu
  exact code_mem _ _

variable {X : Type*} [MeasurableSpace X] {E : X → X → Prop}

theorem Listing.relation_meas [MeasurableSpace.CountablySeparated X] (e : Listing E) :
    BRel E := by
  have h : Measurable fun p : X × X => ∃ i, e.enum i p.1 = p.2 :=
    Measurable.exists fun i => ms_eq ((e.meas i).comp measurable_fst) measurable_snd
  exact ms_equiv h fun p => (e.all _ _).symm

theorem Listing.property_to_coherent (e : Listing E) (he : Equivalence E)
    (h : PropertyP E) (v : X → Stream) (hv : Measurable v) :
    Coherent E fun x => row (v x) := by
  let A := fun i x => row (v (e.enum i x))
  have mono (x y : X) (hxy : E x y) :
      Set.range (fun i => A i x) ⊆ Set.range (fun i => A i y) := by
    rintro _ ⟨i, rfl⟩
    have hx : E x (e.enum i x) := (e.all _ _).mpr ⟨i,rfl⟩
    obtain ⟨j, hj⟩ := (e.all y _).mp (he.trans (he.symm hxy) hx)
    exact ⟨j, congrArg (fun z => row (v z)) hj⟩
  obtain ⟨P,hp,hi,hrow,ha⟩ := h A (fun i => row_meas (hv.comp (e.meas i)))
    (fun x s => rows_centered (fun i => v (e.enum i x)) s)
    (fun x y hxy => Set.Subset.antisymm (mono x y hxy) (mono y x (he.symm hxy)))
  refine ⟨P,hp,hi,?_,ha⟩
  intro x
  obtain ⟨i, hi⟩ := (e.all x x).mp (he.refl x)
  have hr := hrow x i
  unfold A at hr
  rwa [hi] at hr

theorem Listing.property_to_hyperfinite [MeasurableSpace.CountablySeparated X]
    (e : Listing E) (he : Equivalence E) (h : PropertyP E) : Hyperfinite E := by
  obtain ⟨t⟩ := e.test_exists
  exact t.recovers he he e.relation_meas (fun _ _ h' => h')
    (e.property_to_coherent he h t.v t.meas)

end Pseudo

#print axioms Pseudo.infinite_of_large
#print axioms Pseudo.rows_centered
#print axioms Pseudo.Listing.relation_meas
#print axioms Pseudo.Listing.property_to_coherent
#print axioms Pseudo.Listing.property_to_hyperfinite
