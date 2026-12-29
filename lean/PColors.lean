import PGreedy

/-!
# Graph powers from the measurable enumeration

A walk of length at most k from x stays among at most (m+1)^k explicit
candidate values at x. The palette fits the (2m+1)^m colours of the paper.
-/

namespace Pseudo
noncomputable section
open scoped Classical

variable {X : Type*} [MeasurableSpace X] {E : X → X → Prop}

structure Colors (e : Listing E) where
  color : ℕ → X → ℕ
  meas : ∀ m, Measurable (color m)
  bound : ∀ m x, color m x < (2*m+1)^m
  proper : ∀ m, Separates (e.link m) m (color m)

namespace Listing

variable (e : Listing E)

theorem candidates (m k : ℕ) :
    ∃ s : Finset (X → X), (∀ f ∈ s, Measurable f) ∧ s.card ≤ (m+1)^k ∧
      ∀ ⦃x y i⦄, i ≤ k → Walk (e.link m) i x y → ∃ f ∈ s, f x = y := by
  induction k with
  | zero =>
    refine ⟨{id}, ?_, by simp, ?_⟩
    · intro f hf
      rw [Finset.mem_singleton.mp hf]
      exact measurable_id
    · intro x y i hi path
      obtain rfl : i = 0 := by omega
      exact ⟨id, Finset.mem_singleton_self _, path⟩
  | succ k ih =>
    obtain ⟨s, hs, hc, he⟩ := ih
    let p := (Finset.range m).product s
    let step := fun a : ℕ × (X → X) => a.2 ∘ e.enum a.1
    refine ⟨insert id (p.image step), ?_, ?_, ?_⟩
    · intro f hf
      rcases Finset.mem_insert.mp hf with rfl | hf'
      · exact measurable_id
      obtain ⟨⟨i,g⟩, h, rfl⟩ := Finset.mem_image.mp hf'
      exact (hs g (Finset.mem_product.mp h).2).comp (e.meas i)
    · have card : p.card = m * s.card := by
        unfold p
        simpa only [Finset.card_range] using! Finset.card_product (Finset.range m) s
      have hk : 0 < (m+1)^k := Nat.pow_pos (Nat.succ_pos _)
      refine (Finset.card_insert_le _ _).trans ?_
      refine (Nat.add_le_add_right (Finset.card_image_le.trans card.le) 1).trans ?_
      rw [Nat.pow_succ, Nat.mul_comm ((m+1)^k), Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ hc) hk
    · intro x y i hi path
      cases i with
      | zero => exact ⟨id, Finset.mem_insert_self _ _, path⟩
      | succ i =>
        obtain ⟨z, hxz, hzy⟩ := path
        obtain ⟨j, hj, h⟩ := hxz.1
        obtain ⟨f, hf, hfy⟩ := he (Nat.le_of_succ_le_succ hi) hzy
        refine ⟨step (j,f), Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨(j,f), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hj, hf⟩, rfl⟩), ?_⟩
        exact (congrArg f h).trans hfy

variable [MeasurableSpace.CountablySeparated X]

theorem color_level (m : ℕ) : ∃ c : X → ℕ, Measurable c ∧
    (∀ x, c x < (2*m+1)^m) ∧ Separates (e.link m) m c := by
  by_cases hzero : m = 0
  · subst m
    refine ⟨fun _ => 0, measurable_const, fun _ => by simp, ?_⟩
    intro x y k hk path _
    obtain rfl : k = 0 := by omega
    exact path
  obtain ⟨s, hs, hc, hpath⟩ := e.candidates m m
  obtain ⟨r, hr, sep⟩ := rank_exists s hs
  refine ⟨Greedy.paint s r, Greedy.ms_paint s r hs hr, ?_, ?_⟩
  · intro x
    have hl : (m+1)^m < (2*m+1)^m := Nat.pow_lt_pow_left (by omega) (by omega)
    exact lt_of_le_of_lt ((Greedy.bound s r x).trans hc) hl
  · intro x y k hk path heq
    rcases lt_trichotomy (r x) (r y) with h | h | h
    · exact (Greedy.avoids s r h (hpath hk (path.rev (e.linkSym m))) heq.symm).elim
    · obtain ⟨f,hf,rfl⟩ := hpath hk path
      exact sep x f hf h
    · exact (Greedy.avoids s r h (hpath hk path) heq).elim

def colors : Colors e where
  color m := (e.color_level m).choose
  meas m := (e.color_level m).choose_spec.1
  bound m := (e.color_level m).choose_spec.2.1
  proper m := (e.color_level m).choose_spec.2.2

end Listing
end
end Pseudo

#print axioms Pseudo.Listing.candidates
#print axioms Pseudo.Listing.color_level
