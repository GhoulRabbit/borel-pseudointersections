import PMain

/-!
# Capping the classes of an exhaustion

At threshold n keep the diagonal and every class that has appeared by
stage n and has at most n members. Classes from different stages are
nested or disjoint. The resulting relation equals the largest eligible
class at each point. We test its size by quantifying over finite sets of
enumeration indices, avoiding a projection over an uncountable space.
-/

namespace Pseudo

variable {X : Type*} {R : ℕ → X → X → Prop} {E F : X → X → Prop}
    {x y z : X} {k n m : ℕ}

def Small (G : X → X → Prop) (n : ℕ) (x : X) : Prop :=
  ∃ s : Finset X, s.card ≤ n ∧ ∀ y, G x y → y ∈ s

def Tight (R : ℕ → X → X → Prop) (n : ℕ) (x y : X) : Prop :=
  x = y ∨ ∃ k ≤ n, R k x y ∧ Small (R k) n x

theorem Small.transfer {G : X → X → Prop} (hg : Equivalence G) (h : G x y)
    (hs : Small G n x) : Small G n y := by
  obtain ⟨s, hc, hsub⟩ := hs
  exact ⟨s, hc, fun z hz => hsub z (hg.trans h hz)⟩

theorem tight_mono (hnm : n ≤ m) (h : Tight R n x y) : Tight R m x y := by
  rcases h with h | ⟨j,hj,hxy,s,hc,hs⟩
  · exact Or.inl h
  · exact Or.inr ⟨j,hj.trans hnm,hxy,s,hc.trans hnm,hs⟩

variable [MeasurableSpace X]

namespace Exhausts

variable (r : Exhausts F R)
include r

theorem tight_equiv (n : ℕ) : Equivalence (Tight R n) := by
  refine ⟨fun _ => Or.inl rfl, ?_, ?_⟩
  · intro x y h
    rcases h with h | ⟨j,hj,hxy,hs⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨j,hj,(r.equiv j).symm hxy,hs.transfer (r.equiv j) hxy⟩
  · intro x y z h g
    rcases h with rfl | ⟨j,hj,hxy,hs⟩
    · exact g
    rcases g with rfl | ⟨i,hi,hyz,ht⟩
    · exact Or.inr ⟨j,hj,hxy,hs⟩
    rcases le_total i j with hij | hji
    · exact Or.inr ⟨j,hj,(r.equiv j).trans hxy (r.inc hij hyz),hs⟩
    · have h' := r.inc hji hxy
      exact Or.inr ⟨i,hi,(r.equiv i).trans h' hyz,
        ht.transfer (r.equiv i) ((r.equiv i).symm h')⟩

theorem tight_sub (h : Tight R n x y) : F x y := by
  rcases h with rfl | ⟨j,_,hxy,_⟩
  · exact r.sub ((r.equiv 0).refl _)
  · exact r.sub hxy

theorem tight_small (hn : 0 < n) (x : X) : Small (Tight R n) n x := by
  classical
  let ok := fun j => Small (R j) n x
  by_cases ex : ∃ j ≤ n, ok j
  · obtain ⟨j,hj,h⟩ := ex
    let k := Nat.findGreatest ok n
    have hk : Small (R k) n x := Nat.findGreatest_spec hj h
    obtain ⟨s, hc, hs⟩ := hk
    refine ⟨s,hc,?_⟩
    intro y hxy
    apply hs
    rcases hxy with rfl | ⟨i,hi,hri,hsi⟩
    · exact (r.equiv k).refl _
    · exact r.inc (Nat.le_findGreatest (P := ok) hi hsi) hri
  · refine ⟨{x}, by simpa using (Nat.succ_le_of_lt hn), ?_⟩
    intro y hxy
    rcases hxy with rfl | ⟨i,hi,_,hsi⟩
    · exact Finset.mem_singleton_self _
    · exact (ex ⟨i,hi,hsi⟩).elim

theorem tight_eventual (h : F x y) : ∃ n, ∀ m ≥ n, Tight R m x y := by
  obtain ⟨i, hi⟩ := (r.cover x y).mp h
  let s := (r.finite i x).toFinset
  refine ⟨max i s.card, ?_⟩
  intro m hm
  exact Or.inr ⟨i, (le_max_left _ _).trans hm, hi, s, (le_max_right _ _).trans hm,
    fun _ h' => (r.finite i x).mem_toFinset.mpr h'⟩

variable (e : Listing E) (sub : ∀ ⦃x y⦄, F x y → E x y)
include e sub

theorem small_by_indices (k n : ℕ) (x : X) :
    Small (R k) n x ↔
      ∃ w : Finset ℕ, w.card ≤ n ∧ ∀ i, R k x (e.enum i x) →
        ∃ j ∈ w, e.enum j x = e.enum i x := by
  classical
  constructor
  · rintro ⟨s,hc,hs⟩
    let t := (r.finite k x).toFinset
    have ht : t ⊆ s := fun y hy => hs y ((r.finite k x).mem_toFinset.mp hy)
    have ex (y : ↥t) : ∃ j, e.enum j x = y.val :=
      (e.all _ _).mp (sub (r.sub ((r.finite k x).mem_toFinset.mp y.property)))
    let idx := fun y => (ex y).choose
    refine ⟨t.attach.image idx, Finset.card_image_le.trans ?_, ?_⟩
    · rw [Finset.card_attach]
      exact (Finset.card_le_card ht).trans hc
    · intro i hi
      let y : ↥t := ⟨e.enum i x, (r.finite k x).mem_toFinset.mpr hi⟩
      exact ⟨idx y, Finset.mem_image.mpr ⟨y, Finset.mem_attach _ _, rfl⟩, (ex y).choose_spec⟩
  · rintro ⟨w, hw, h⟩
    refine ⟨w.image (fun i => e.enum i x), Finset.card_image_le.trans hw, ?_⟩
    intro y hy
    obtain ⟨i,rfl⟩ := (e.all _ _).mp (sub (r.sub hy))
    exact Finset.mem_image.mpr (h i hy)

variable [MeasurableSpace.CountablySeparated X]

theorem small_meas (k n : ℕ) : Measurable (Small (R k) n) := by
  refine ms_equiv ?_ fun x => (r.small_by_indices e sub k n x).symm
  apply Measurable.exists
  intro w
  apply Measurable.and measurable_const
  apply Measurable.forall
  intro i
  apply Measurable.imp ((r.measurable k).pull measurable_id (e.meas i))
  apply Measurable.exists
  intro j
  exact measurable_const.and (ms_eq (e.meas j) (e.meas i))

theorem tight_meas (n : ℕ) : BRel (Tight R n) := by
  unfold BRel Tight
  apply Measurable.or (ms_eq measurable_fst measurable_snd)
  apply Measurable.exists
  intro k
  exact measurable_const.and (Measurable.and (r.measurable k)
    ((r.small_meas e sub k n).comp measurable_fst))

end Exhausts
end Pseudo

#print axioms Pseudo.Small.transfer
#print axioms Pseudo.tight_mono
#print axioms Pseudo.Exhausts.tight_equiv
#print axioms Pseudo.Exhausts.tight_sub
#print axioms Pseudo.Exhausts.tight_small
#print axioms Pseudo.Exhausts.tight_eventual
#print axioms Pseudo.Exhausts.small_by_indices
#print axioms Pseudo.Exhausts.small_meas
#print axioms Pseudo.Exhausts.tight_meas
