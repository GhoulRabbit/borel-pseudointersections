import PBlocks

/-!
# One assignment for all subrelations

The assignment is fixed before F is quantified. The choices use one
label at each positive level. Related points agree eventually, whereas a
point in a different F-class inside the ambient class eventually rejects
every chosen label. This is the three-way criterion in Theorem 2.2.
-/

namespace Pseudo
noncomputable section
open scoped Classical

theorem row_injective : Function.Injective row := by
  intro z w e
  funext i
  let m := i+1
  have h : pack m {code z m} ∈ row z :=
    pack_mem.mpr ⟨Finset.singleton_subset_iff.mpr (code_mem z m),
      by rw [Finset.card_singleton]; exact Nat.succ_pos i, Finset.mem_singleton_self _⟩
  rw [e] at h
  exact code_agree (Finset.mem_singleton.mp (pack_mem.mp h).2.2).symm (Nat.lt_succ_self i)

variable {X : Type*} [MeasurableSpace X] {E F : X → X → Prop} {e : Listing E}

/-- Positive level n+1 uses index n. Each pair may have its own
threshold for agreement or exclusion. -/
def Choices (E F : X → X → Prop) (A : X → Set ℕ) : Prop :=
  ∃ a : ℕ → X → ℕ, (∀ n, Measurable (a n)) ∧
    (∀ n x, level (a n x) = n+1 ∧ a n x ∈ A x) ∧
    (∀ ⦃x y⦄, F x y → ∃ m, ∀ n ≥ m, a n x = a n y) ∧
    (∀ ⦃x y⦄, E x y → ¬F x y → ∃ m, ∀ n ≥ m, a n x ∉ A y)

theorem Choices.coherent {A : X → Set ℕ} (h : Choices E F A) : Coherent F A := by
  obtain ⟨a, hm, good, ha, _⟩ := h
  refine ⟨fun x => Set.range fun n => a n x, ms_range hm, ?_, ?_, ?_⟩
  · intro x
    apply Set.infinite_range_of_injective
    intro i j e
    have hl := congrArg level e
    rw [(good i x).1, (good j x).1] at hl
    exact Nat.succ.inj hl
  · intro x
    exact range_almost (k := 0) fun n _ => (good n x).2
  · intro x y hxy
    obtain ⟨m,h⟩ := ha hxy
    exact range_agree h

namespace Blocks

variable (b : Blocks e F) (t : Test e)

def listed (n : ℕ) (x : X) := (b.cls n x).image fun z => code (t.v z) (n+1)

def label (n : ℕ) (x : X) := pack (n+1) (b.listed t n x)

theorem listed_meas (sub : ∀ ⦃x y⦄, F x y → E x y) (n j : ℕ) :
    Measurable fun x => j ∈ b.listed t n x := by
  have h : Measurable fun x =>
      ∃ i, e.enum i x ∈ b.cls n x ∧ code (t.v (e.enum i x)) (n+1) = j := by
    apply Measurable.exists
    intro i
    exact ((b.scan n).pull measurable_id (e.meas i)).and
      (ms_rel_nat Eq ((code_meas t.meas (n+1)).comp (e.meas i)) measurable_const)
  refine ms_equiv h ?_
  intro x
  constructor
  · rintro ⟨i,hi,hj⟩
    exact Finset.mem_image.mpr ⟨_, hi, hj⟩
  · intro hj
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨i, rfl⟩ := (e.all x z).mp (sub (b.inside hz))
    exact ⟨i, hz, rfl⟩

theorem label_meas (sub : ∀ ⦃x y⦄, F x y → E x y) (n : ℕ) :
    Measurable (b.label t n) := by
  apply measurable_to_countable
  intro x
  have h : Measurable fun y =>
      ∀ j : ℕ, j ∈ b.listed t n y ↔ j ∈ b.listed t n x :=
    Measurable.forall fun j => (b.listed_meas t sub n j).iff measurable_const
  change MeasurableSet {y | b.label t n y = b.label t n x}
  apply Measurable.setOf
  refine ms_equiv h fun y => ?_
  exact ⟨fun he => congrArg (pack (n+1)) (Finset.ext he),
    fun he j => by rw [pack_eq he]⟩

theorem label_mem (n : ℕ) (x : X) : b.label t n x ∈ row (t.v x) := by
  apply pack_mem.mpr
  refine ⟨?_, Finset.card_image_le.trans (b.size n x),
    Finset.mem_image.mpr ⟨x,b.root n x,rfl⟩⟩
  intro k hk
  obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hk
  exact code_mem _ _

theorem exclude {n : ℕ} {x y : X} (edge : e.link (n+1) x y) (notF : ¬F x y) :
    b.label t n x ∉ row (t.v y) := by
  intro h
  obtain ⟨z,hz,hcode⟩ := Finset.mem_image.mp (pack_mem.mp h).2.2
  obtain ⟨k,hk,path⟩ := b.close hz
  have eq : z = y := t.proper (n+1) hk
    ((path.rev (e.linkSym _)).add (Walk.single edge)) hcode
  exact notF (eq ▸ b.inside hz)

include b in
theorem choices (he : Equivalence E) (sub : ∀ ⦃x y⦄, F x y → E x y) :
    Choices E F fun x => row (t.v x) := by
  refine ⟨b.label t,b.label_meas t sub,fun n x => ⟨level_pack _ _, b.label_mem t n x⟩, ?_, ?_⟩
  · intro x y h
    obtain ⟨m,hm⟩ := b.agree h
    refine ⟨m, ?_⟩
    intro n hn
    unfold label listed
    rw [hm n hn]
  · intro x y hxy notF
    obtain ⟨m,hm⟩ := e.eventuallyLink he hxy
    exact ⟨m,fun n hn => b.exclude t (hm (n+1) (Nat.le_succ_of_le hn)) notF⟩

end Blocks

/-- Theorem 2.2. There is one injection with the two tests simultaneously
for every measurable subequivalence relation F, even of infinite index. -/
theorem relative [MeasurableSpace.CountablySeparated X] (e : Listing E) (he : Equivalence E) :
    ∃ A : X → Set ℕ, Measurable A ∧ Function.Injective A ∧
      (∀ x, A x ∈ Set.range row) ∧
      ∀ F : X → X → Prop, Equivalence F → BRel F → (∀ ⦃x y⦄, F x y → E x y) →
        (Hyperfinite F ↔ Coherent F A) ∧ (Hyperfinite F ↔ Choices E F A) := by
  obtain ⟨t⟩ := e.test_exists
  refine ⟨fun x => row (t.v x),row_meas t.meas,row_injective.comp t.inj,
    fun x => ⟨t.v x, rfl⟩, ?_⟩
  intro F hf hm sub
  have build : Hyperfinite F → Choices E F fun x => row (t.v x) := by
    rintro ⟨R,r⟩
    obtain ⟨b⟩ := r.blocks e he sub
    exact b.choices t he sub
  have recover := t.recovers he hf hm sub
  exact ⟨⟨fun h => (build h).coherent, recover⟩,
    ⟨build, fun h => recover h.coherent⟩⟩

end
end Pseudo

#print axioms Pseudo.row_injective
#print axioms Pseudo.Choices.coherent
#print axioms Pseudo.Blocks.listed_meas
#print axioms Pseudo.Blocks.label_meas
#print axioms Pseudo.Blocks.label_mem
#print axioms Pseudo.Blocks.exclude
#print axioms Pseudo.Blocks.choices
#print axioms Pseudo.relative
