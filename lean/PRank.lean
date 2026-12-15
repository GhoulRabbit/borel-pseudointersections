import PBase
import Mathlib.Data.Finset.Prod

/-!
# A finite measurable colouring of every graph power

For the reciprocal graph on a listing, a finite family of measurable maps
covers every ball of the given radius. Separate each point from the other
values in its finite list by a finite binary prefix. The prefix, with its
length, gives a countable colouring. Greedily recolour one countable
colour class at a time, avoiding the colours already used by neighbours.
-/

namespace Pseudo

noncomputable section
open scoped Classical
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem ms_select {f : ℕ → Y → ℕ} {k : Y → ℕ}
    (hf : ∀ i, Measurable (f i)) (hk : Measurable k) :
    Measurable fun x => f (k x) x := by
  apply measurable_to_countable'
  intro x
  have h : Measurable fun y => ∃ i, k y = i ∧ f i y = x := by
    apply Measurable.exists
    intro i
    exact (ms_rel_nat Eq hk measurable_const).and (ms_rel_nat Eq (hf i) measurable_const)
  change MeasurableSet {y | f (k y) y = x}
  exact (ms_equiv h (fun y => by simp)).setOf

section Bits

variable (b : X → ℕ → Bool)

def bits : ℕ → X → ℕ
  | 0, _ => 0
  | k+1, x => Nat.pair (bits k x) (if b x k then 1 else 0)

theorem ms_bits (hb : Measurable b) (k : ℕ) : Measurable (bits b k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    exact (measurable_of_countable (fun p : ℕ × Bool =>
      Nat.pair p.1 (if p.2 then 1 else 0))).comp
        (ih.prodMk ((measurable_pi_apply k).comp hb))

omit [MeasurableSpace X]

theorem bits_agree {x y : X} {i k : ℕ} (hik : i < k) (h : bits b k x = bits b k y) :
    b x i = b y i := by
  induction k with
  | zero => omega
  | succ k ih =>
    have e := congrArg Nat.unpair h
    simp only [bits, Nat.unpair_pair, Prod.mk.injEq] at e
    by_cases hi : i = k
    · subst i
      have he := e.2
      cases hx : b x k <;> cases hy : b y k <;> simp_all
    · exact ih (by omega) e.1

theorem some_bit {x y : X} (hi : Function.Injective b) (hne : x ≠ y) :
    ∃ k, ∀ m ≥ k, bits b m x ≠ bits b m y := by
  have h : ∃ i, b x i ≠ b y i := by
    by_contra! e
    exact hne (hi (funext e))
  obtain ⟨i, hdiff⟩ := h
  exact ⟨i+1, fun m hm e => hdiff (bits_agree b hm e)⟩

end Bits

/-- A uniform tail for finitely many choices. -/
theorem finite_tail {A : Type*} [Finite A] {R : A → ℕ → Prop}
    (h : ∀ a, ∃ n, ∀ m ≥ n, R a m) : ∃ n, ∀ m ≥ n, ∀ a, R a m := by
  let k := fun a => (h a).choose
  obtain ⟨n, hn⟩ := (Set.finite_range k).bddAbove
  exact ⟨n, fun m hm a => (h a).choose_spec m
    ((show k a ≤ n from hn ⟨a, rfl⟩).trans hm)⟩

/-- The rank need only separate values in the given finite family of maps. -/
theorem rank_exists [MeasurableSpace.CountablySeparated X]
    (s : Finset (X → X)) (hs : ∀ f ∈ s, Measurable f) :
    ∃ r : X → ℕ, Measurable r ∧ ∀ x, ∀ f ∈ s, r x = r (f x) → x = f x := by
  obtain ⟨b, hb, hi⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated X
  let ok := fun x n => ∀ f : ↥s, x = f.val x ∨ bits b n x ≠ bits b n (f.val x)
  have existsN (x : X) : ∃ n, ok x n := by
    have tail : ∀ f : ↥s, ∃ n, ∀ m ≥ n, x = f.val x ∨ bits b m x ≠ bits b m (f.val x) := by
      intro f
      by_cases e : x = f.val x
      · exact ⟨0, fun _ _ => Or.inl e⟩
      obtain ⟨n, hn⟩ := some_bit b hi e
      exact ⟨n, fun m hm => Or.inr (hn m hm)⟩
    obtain ⟨n, hn⟩ := finite_tail (R := fun (f : ↥s) m =>
      x = f.val x ∨ bits b m x ≠ bits b m (f.val x)) tail
    exact ⟨n, hn n le_rfl⟩
  let len := fun x => Nat.find (existsN x)
  have ml : Measurable len := by
    apply measurable_find
    intro n
    apply Measurable.setOf
    unfold ok
    apply Measurable.forall
    intro f
    have mf := hs f.val f.property
    have mb := ms_bits b hb n
    exact (ms_eq measurable_id mf).or (ms_rel_nat Eq mb (mb.comp mf)).not
  refine ⟨fun x => Nat.pair (len x) (bits b (len x) x), ?_, ?_⟩
  · exact (measurable_of_countable (fun p : ℕ × ℕ => Nat.pair p.1 p.2)).comp
      (ml.prodMk (ms_select (ms_bits b hb) ml))
  · intro x f hf h
    have e := congrArg Nat.unpair h
    simp only [Nat.unpair_pair, Prod.mk.injEq] at e
    have eb : bits b (len x) x = bits b (len x) (f x) :=
      e.2.trans (by rw [e.1])
    exact ((Nat.find_spec (existsN x)) ⟨f, hf⟩).resolve_right (fun hn => hn eb)

end
end Pseudo

#print axioms Pseudo.ms_select
#print axioms Pseudo.ms_bits
#print axioms Pseudo.bits_agree
#print axioms Pseudo.some_bit
#print axioms Pseudo.finite_tail
#print axioms Pseudo.rank_exists
