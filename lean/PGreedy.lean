import PRank

/-!
# From countable ranks to a finite palette

Each vertex is recoloured once, at the stage given by its rank. The value
chosen avoids every current colour in its list, in particular those of all
earlier neighbours. Reciprocation handles either order of the ranks.
-/

namespace Pseudo
noncomputable section
open scoped Classical
variable {X : Type*}

namespace Greedy

variable (s : Finset (X → X))

theorem unused (c : X → ℕ) (x : X) :
    ∃ j ≤ s.card, ∀ f : ↥s, j ≠ c (f.val x) := by
  by_contra! h
  have sub : Finset.range (s.card+1) ⊆ s.image (fun f => c (f x)) := by
    intro i hi
    obtain ⟨f, hf⟩ := h i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    exact Finset.mem_image.mpr ⟨f, f.property, hf.symm⟩
  have hle := (Finset.card_le_card sub).trans Finset.card_image_le
  rw [Finset.card_range] at hle
  exact Nat.not_succ_le_self _ hle

def fresh (c : X → ℕ) (x : X) : ℕ := Nat.find (unused s c x)

def stage (r : X → ℕ) : ℕ → X → ℕ
  | 0, _ => 0
  | n + 1, x => if r x = n then fresh s (stage r n) x else stage r n x

variable (r : X → ℕ)

def paint (x : X) := stage s r (r x + 1) x

theorem painted (x : X) : paint s r x = fresh s (stage s r (r x)) x := by
  unfold paint
  rw [stage, ite_eq_left rfl]

theorem bound (x : X) : paint s r x ≤ s.card := by
  rw [painted]
  exact (Nat.find_spec (unused s _ x)).1

theorem stable (x : X) {n : ℕ} (h : r x < n) : stage s r n x = paint s r x := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : r x = n
    · subst n
      rfl
    rw [stage, ite_eq_right he]
    exact ih (by omega)

theorem avoids {x y : X} (lt : r y < r x) (neighbor : ∃ f ∈ s, f x = y) :
    paint s r x ≠ paint s r y := by
  obtain ⟨f, hf, rfl⟩ := neighbor
  rw [painted, ← stable s r _ lt]
  exact (Nat.find_spec (unused s (stage s r (r x)) x)).2 ⟨f, hf⟩

variable [MeasurableSpace X]

theorem ms_fresh (hs : ∀ f ∈ s, Measurable f) {c : X → ℕ} (hc : Measurable c) :
    Measurable (fresh s c) := by
  apply measurable_find
  intro n
  apply Measurable.setOf
  apply Measurable.and measurable_const
  apply Measurable.forall
  intro f
  exact (ms_rel_nat Eq measurable_const (hc.comp (hs f.val f.property))).not

theorem ms_stage (hs : ∀ f ∈ s, Measurable f) (hr : Measurable r) (n : ℕ) :
    Measurable (stage s r n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact Measurable.ite (ms_rel_nat Eq hr (measurable_const (a := n))).setOf
      (ms_fresh s hs ih) ih

theorem ms_paint (hs : ∀ f ∈ s, Measurable f) (hr : Measurable r) :
    Measurable (paint s r) :=
  ms_select (ms_stage s r hs hr) ((measurable_of_countable Nat.succ).comp hr)

end Greedy

end
end Pseudo

#print axioms Pseudo.Greedy.unused
#print axioms Pseudo.Greedy.painted
#print axioms Pseudo.Greedy.bound
#print axioms Pseudo.Greedy.stable
#print axioms Pseudo.Greedy.avoids
#print axioms Pseudo.Greedy.ms_fresh
#print axioms Pseudo.Greedy.ms_stage
#print axioms Pseudo.Greedy.ms_paint
