import PColors
import Mathlib.Data.Fintype.Pi

/-!
# The prefix family

The i-th coordinate (zero-based) records the colour at level i+1 and
one bit of a separating code. A label is coded as a natural number by
pairing the level with an encoding of a finite set of prefix codes.
Numbers outside the range of legal labels are never selected.
-/

namespace Pseudo
noncomputable section
open scoped Classical

abbrev Letter (i : ℕ) := Fin ((2*(i+1)+1)^(i+1)) × Bool
abbrev Stream := ∀ i, Letter i
abbrev Word (m : ℕ) := ∀ i : Fin m, Letter i.val

def cut (z : Stream) (m : ℕ) : Word m := fun i => z i.val
def code (z : Stream) (m : ℕ) : ℕ := Encodable.encode (cut z m)
def palette (m : ℕ) : Finset ℕ :=
  (Finset.univ : Finset (Word m)).image Encodable.encode

theorem code_mem (z : Stream) (m : ℕ) : code z m ∈ palette m :=
  Finset.mem_image.mpr ⟨cut z m, Finset.mem_univ _, rfl⟩

theorem code_agree {z w : Stream} {m i : ℕ} (h : code z m = code w m) (hi : i < m) :
    z i = w i := congrFun (show cut z m = cut w m from Encodable.encode_injective h) ⟨i, hi⟩

theorem code_separate {z w : Stream} (h : z ≠ w) :
    ∃ n, ∀ m ≥ n, code z m ≠ code w m := by
  have hex : ∃ i, z i ≠ w i := by
    by_contra! hn
    exact h (funext hn)
  obtain ⟨i, hi⟩ := hex
  exact ⟨i+1, fun _ hm e => hi (code_agree e hm)⟩

def pack (m : ℕ) (s : Finset ℕ) := Nat.pair m (Encodable.encode s)
def level (k : ℕ) := (Nat.unpair k).1

theorem level_pack (m : ℕ) (s : Finset ℕ) : level (pack m s) = m := by
  simp [level, pack]

theorem pack_eq {m : ℕ} {s t : Finset ℕ} (h : pack m s = pack m t) : s = t := by
  have e := congrArg Nat.unpair h
  simp only [pack, Nat.unpair_pair, Prod.mk.injEq] at e
  exact Encodable.encode_injective e.2

def row (z : Stream) : Set ℕ :=
  {k | ∃ s : Finset ℕ, k = pack (level k) s ∧ s ⊆ palette (level k) ∧
    s.card ≤ level k ∧ code z (level k) ∈ s}

theorem pack_mem {z : Stream} {m : ℕ} {s : Finset ℕ} :
    pack m s ∈ row z ↔ s ⊆ palette m ∧ s.card ≤ m ∧ code z m ∈ s := by
  simp only [row, Set.mem_ofPred_eq, level_pack]
  constructor
  · rintro ⟨t, h, ht⟩
    rwa [pack_eq h]
  · exact fun h => ⟨s, rfl, h⟩

theorem low_finite (z : Stream) (m : ℕ) :
    {k | k ∈ row z ∧ level k < m}.Finite := by
  let choices := fun i => (palette i).powerset.image (pack i)
  have h : (⋃ i ∈ {i | i < m}, (choices i : Set ℕ)).Finite :=
    (Set.finite_lt_nat m).biUnion fun i _ => (choices i).finite_toSet
  apply h.subset
  rintro k ⟨⟨s, hk, hs, _⟩, hlt⟩
  exact Set.mem_biUnion hlt (Finset.mem_image.mpr ⟨s, Finset.mem_powerset.mpr hs, hk.symm⟩)

variable {X : Type*} [MeasurableSpace X] {E : X → X → Prop}

theorem code_meas {v : X → Stream} (hv : Measurable v) (m : ℕ) :
    Measurable fun x => code (v x) m := by
  have hc : Measurable (fun x => cut (v x) m) :=
    measurable_pi_iff.mpr fun i => (measurable_pi_apply i.val).comp hv
  exact (measurable_of_countable (fun u : Word m => Encodable.encode u)).comp hc

theorem row_meas {v : X → Stream} (hv : Measurable v) :
    Measurable fun x => row (v x) := by
  apply measurable_set_iff.mpr
  intro k
  unfold row
  simp only [Set.mem_ofPred_eq]
  apply Measurable.exists
  intro s
  exact measurable_const.and (measurable_const.and (measurable_const.and
    ((measurable_of_countable (fun n : ℕ => n ∈ s)).comp (code_meas hv (level k)))))

/-- This assignment is made before the subrelation is specified. -/
structure Test (e : Listing E) where
  v : X → Stream
  meas : Measurable v
  inj : Function.Injective v
  proper : ∀ m, Separates (e.link m) m (fun x => code (v x) m)

theorem Listing.test_exists [MeasurableSpace.CountablySeparated X] (e : Listing E) :
    Nonempty (Test e) := by
  obtain ⟨b, hb, hi⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated X
  let c := e.colors
  let a := fun i x => (⟨c.color (i+1) x, c.bound (i+1) x⟩ : Fin ((2*(i+1)+1)^(i+1)))
  have ha (i : ℕ) : Measurable (a i) := by
    apply measurable_to_countable
    intro x
    have h : Measurable fun y => c.color (i+1) y = c.color (i+1) x :=
      ms_rel_nat Eq (c.meas _) measurable_const
    exact (ms_equiv h (g := fun y => a i y = a i x)
      (fun _ => ⟨fun h' => Fin.ext h', fun h' => congrArg Fin.val h'⟩)).setOf
  let v := fun x i => (a i x, b x i)
  refine ⟨⟨v, ?_, ?_, ?_⟩⟩
  · exact measurable_pi_iff.mpr fun i => (ha i).prodMk ((measurable_pi_apply i).comp hb)
  · intro x y h
    exact hi (funext fun i => congrArg Prod.snd (congrFun h i))
  · intro m x y k hk path hcode
    cases m with
    | zero =>
      obtain rfl : k = 0 := by omega
      exact path
    | succ i =>
      have h := code_agree (z := v x) (w := v y) hcode (Nat.lt_succ_self i)
      exact c.proper _ hk path (congrArg (fun p : Letter i => p.1.val) h)

end
end Pseudo

#print axioms Pseudo.code_mem
#print axioms Pseudo.code_agree
#print axioms Pseudo.code_separate
#print axioms Pseudo.level_pack
#print axioms Pseudo.pack_eq
#print axioms Pseudo.pack_mem
#print axioms Pseudo.low_finite
#print axioms Pseudo.code_meas
#print axioms Pseudo.row_meas
#print axioms Pseudo.Listing.test_exists
