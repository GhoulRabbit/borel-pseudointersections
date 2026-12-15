import PRelative
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Discrete

/-!
# Compactness and independence of the ambient test family

The rows form a compact family in the product of copies of the discrete
two-point space. Independence includes the all-negative pattern. In
particular each row and its complement are both infinite.
-/

namespace Pseudo
noncomputable section
open scoped Classical

def indicator (z : Stream) (k : ℕ) : Bool := decide (k ∈ row z)

theorem indicator_continuous : Continuous indicator := by
  apply continuous_pi
  intro k
  let p := fun w : Word (level k) => decide (∃ s : Finset ℕ,
    k = pack (level k) s ∧ s ⊆ palette (level k) ∧ s.card ≤ level k ∧
      Encodable.encode w ∈ s)
  have hc : Continuous fun z : Stream => cut z (level k) :=
    continuous_pi fun i => continuous_apply i.val
  exact (continuous_of_discreteTopology (f := p)).comp hc

theorem compact_family : IsCompact (Set.range indicator) :=
  isCompact_range indicator_continuous

theorem marker_outside (t : Finset Stream) : ∃ v : Stream, v ∉ t := by
  let mark := fun (i j : ℕ) =>
    ((⟨0, Nat.pow_pos (Nat.succ_pos _)⟩, decide (i = j)) : Letter j)
  have inj : Function.Injective mark := by
    intro i j h
    have e := congrArg Prod.snd (congrFun h j)
    simpa [mark] using e
  by_contra! h
  apply Set.infinite_range_of_injective inj
  apply t.finite_toSet.subset
  intro z _
  exact h z

theorem independent (s t : Finset Stream) (dis : Disjoint s t) :
    {k | (∀ z ∈ s, k ∈ row z) ∧ (∀ w ∈ t, k ∉ row w)}.Infinite := by
  obtain ⟨v,hv⟩ := marker_outside t
  let u := insert v s
  have ne (d : ↥u × ↥t) : d.1.val ≠ d.2.val := by
    intro e
    have h := d.1.property
    rw [e] at h
    rcases Finset.mem_insert.mp h with he | hs
    · exact hv (he ▸ d.2.property)
    · exact Finset.disjoint_left.mp dis hs d.2.property
  obtain ⟨i, hi⟩ := finite_tail
    (R := fun (d : ↥u × ↥t) m => code d.1.val m ≠ code d.2.val m)
    (fun d => code_separate (ne d))
  apply infinite_of_large
  intro n
  let m := n + i + u.card + 1
  let a := u.image fun z => code z m
  refine ⟨pack m a, ?_, lt_of_lt_of_le (show n < m by unfold m; omega) (Nat.left_le_pair _ _)⟩
  constructor
  · intro z hz
    apply pack_mem.mpr
    refine ⟨?_, Finset.card_image_le.trans (by unfold m; omega),
      Finset.mem_image.mpr ⟨z,Finset.mem_insert_of_mem hz,rfl⟩⟩
    intro k hk
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hk
    exact code_mem _ _
  · intro w hw h
    obtain ⟨z,hz,eq⟩ := Finset.mem_image.mp (pack_mem.mp h).2.2
    exact hi m (by unfold m; omega) (⟨z,hz⟩,⟨w,hw⟩) eq

theorem row_infinite (z : Stream) : (row z).Infinite := by
  have h := independent {z} ∅ (by simp)
  intro hf
  exact h (hf.subset fun _ hk => hk.1 z (Finset.mem_singleton_self _))

theorem outside_infinite (z : Stream) : ((row z)ᶜ).Infinite := by
  have h := independent ∅ {z} (by simp)
  intro hf
  exact h (hf.subset fun _ hk => hk.2 z (Finset.mem_singleton_self _))

end
end Pseudo

#print axioms Pseudo.indicator_continuous
#print axioms Pseudo.compact_family
#print axioms Pseudo.marker_outside
#print axioms Pseudo.independent
#print axioms Pseudo.row_infinite
#print axioms Pseudo.outside_infinite
