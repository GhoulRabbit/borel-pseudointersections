import PWords

/-!
# A pseudointersection recovers a finite exhaustion

Each vertex discards the finitely many labels of its pseudointersection
that are absent from its own row. Once two adjacent vertices agree on
all remaining levels at and above n, that edge stays. At any stage,
every component shares an actual label, so the list bound applies.
-/

namespace Pseudo

variable {X : Type*} {E F : X → X → Prop}

theorem AlmostEq.refl (s : Set ℕ) : AlmostEq s s :=
  ⟨by simp, by simp⟩

theorem AlmostEq.symm {s t : Set ℕ} (h : AlmostEq s t) : AlmostEq t s := ⟨h.2, h.1⟩

theorem AlmostEq.trans {s t u : Set ℕ} (h : AlmostEq s t) (g : AlmostEq t u) :
    AlmostEq s u := by
  have step {a b c : Set ℕ} (p : (a \ b).Finite) (q : (b \ c).Finite) :
      (a \ c).Finite := by
    apply (p.union q).subset
    rintro k ⟨ha, hc⟩
    by_cases hb : k ∈ b
    · exact Or.inr ⟨hb, hc⟩
    · exact Or.inl ⟨ha, hb⟩
  exact ⟨step h.1 g.1, step g.2 h.2⟩

def Tail (P : X → Set ℕ) (n : ℕ) (x y : X) : Prop :=
  ∀ k, n ≤ level k → (k ∈ P x ↔ k ∈ P y)

theorem tail_equiv (P : X → Set ℕ) (n : ℕ) : Equivalence (Tail P n) :=
  ⟨fun _ _ _ => Iff.rfl, fun h k hk => (h k hk).symm,
    fun h g k hk => (h k hk).trans (g k hk)⟩

theorem tail_eventual {P : X → Set ℕ} {x y : X} (h : AlmostEq (P x) (P y)) :
    ∃ n, ∀ m ≥ n, Tail P m x y := by
  obtain ⟨n, hn⟩ := ((h.1.union h.2).image level).bddAbove
  refine ⟨n+1, ?_⟩
  intro m hm k hk
  have small : k ∉ ((P x \ P y) ∪ (P y \ P x)) := by
    intro hdiff
    have hle : level k ≤ n := hn ⟨k, hdiff, rfl⟩
    omega
  exact ⟨fun hx => Classical.byContradiction fun hy => small (Or.inl ⟨hx, hy⟩),
    fun hy => Classical.byContradiction fun hx => small (Or.inr ⟨hy, hx⟩)⟩

variable [MeasurableSpace X]

def Coherent (F : X → X → Prop) (A : X → Set ℕ) : Prop :=
  ∃ P : X → Set ℕ, Measurable P ∧ (∀ x, (P x).Infinite) ∧
    (∀ x, (P x \ A x).Finite) ∧ (∀ ⦃x y⦄, F x y → AlmostEq (P x) (P y))

theorem trim {A : X → Set ℕ} (hA : Measurable A) (h : Coherent F A) :
    ∃ P : X → Set ℕ, Measurable P ∧ (∀ x, (P x).Infinite) ∧
      (∀ x, P x ⊆ A x) ∧ (∀ ⦃x y⦄, F x y → AlmostEq (P x) (P y)) := by
  obtain ⟨Q, hQ, hi, hf, heq⟩ := h
  have agree (x : X) : AlmostEq (Q x) (Q x ∩ A x) :=
    ⟨(hf x).subset (by
      rintro k ⟨hq, hn⟩
      exact ⟨hq, fun ha => hn ⟨hq,ha⟩⟩),
      Set.finite_empty.subset (by rintro k ⟨⟨hq, _⟩, hn⟩; exact (hn hq).elim)⟩
  refine ⟨fun x => Q x ∩ A x, ?_, ?_, fun _ => Set.inter_subset_right, ?_⟩
  · exact measurable_set_iff.mpr fun k =>
      ((measurable_set_iff.mp hQ) k).and ((measurable_set_iff.mp hA) k)
  · intro x hfin
    apply hi x
    apply (hfin.union (hf x)).subset
    intro k hk
    by_cases ha : k ∈ A x
    · exact Or.inl ⟨hk,ha⟩
    · exact Or.inr ⟨hk,ha⟩
  · intro x y hxy
    exact (agree x).symm.trans ((heq hxy).trans (agree y))

namespace Listing

variable (e : Listing E) (F : X → X → Prop) (P : X → Set ℕ)

def keep (n : ℕ) (x y : X) := e.link n x y ∧ F x y ∧ Tail P n x y

variable {F P}

theorem keepSym (hf : Equivalence F) (n : ℕ) : Sym (e.keep F P n) :=
  fun _ _ h => ⟨e.linkSym n h.1, hf.symm h.2.1, (tail_equiv P n).symm h.2.2⟩

theorem keepInc {n m : ℕ} (hn : n ≤ m) {x y : X} (h : e.keep F P n x y) :
    e.keep F P m x y :=
  ⟨e.linkInc hn h.1, h.2.1, fun k hk => h.2.2 k (hn.trans hk)⟩

theorem keepMeas [MeasurableSpace.CountablySeparated X] (hf : BRel F) (hp : Measurable P)
    (n : ℕ) : BRel (e.keep F P n) := by
  apply Measurable.and (e.linkMeas n)
  apply Measurable.and hf
  unfold Tail
  apply Measurable.forall
  intro k
  have hk := measurable_set_iff.mp hp k
  exact measurable_const.imp ((hk.comp measurable_fst).iff (hk.comp measurable_snd))

end Listing

namespace Test

variable {e : Listing E} (t : Test e) {P : X → Set ℕ}

theorem component (hf : Equivalence F) (hi : ∀ x, (P x).Infinite)
    (hrow : ∀ x, P x ⊆ row (t.v x)) (n : ℕ) (x : X) :
    {y | Conn (e.keep F P n) x y}.Finite := by
  have hex : ∃ k ∈ P x, n ≤ level k := by
    by_contra! h
    exact hi x ((low_finite (t.v x) n).subset fun k hk => ⟨hrow x hk, h k hk⟩)
  obtain ⟨k, hk, hl⟩ := hex
  obtain ⟨s, heq, _, hs, _⟩ := hrow x hk
  have inList (y : X) (h : Conn (e.keep F P n) x y) : code (t.v y) (level k) ∈ s := by
    have ht : Tail P n x y := h.collapse (tail_equiv P n) fun _ _ h' => h'.2.2
    have hy := hrow y ((ht k hl).mp hk)
    have hp : pack (level k) s ∈ row (t.v y) := heq ▸ hy
    exact (pack_mem.mp hp).2.2
  obtain ⟨u, _, hu⟩ := component_list_bound (e.keepSym hf n) x
    (fun _ _ h => e.linkInc hl h.1) (t.proper (level k)) hs inList
  exact u.finite_toSet.subset fun y h => (hu y).mpr h

theorem recovers [MeasurableSpace.CountablySeparated X] (he : Equivalence E)
    (hf : Equivalence F) (hm : BRel F) (sub : ∀ ⦃x y⦄, F x y → E x y)
    (h : Coherent F fun x => row (t.v x)) : Hyperfinite F := by
  obtain ⟨P,hp,hi,hrow,ha⟩ := trim (row_meas t.meas) h
  refine ⟨fun n => Conn (e.keep F P n), fun n => Conn.equiv (e.keepSym hf n),
    fun n => e.connMeas (e.keepMeas hm hp n) (fun _ _ h' => e.linkSub h'.1),
    t.component hf hi hrow, ?_, ?_⟩
  · intro n m x y hnm hxy
    exact hxy.mono fun _ _ h' => e.keepInc hnm h'
  · intro x y
    constructor
    · intro hxy
      obtain ⟨i,hi⟩ := e.eventuallyLink he (sub hxy)
      obtain ⟨j,hj⟩ := tail_eventual (P := P) (ha hxy)
      exact ⟨max i j, Conn.edge ⟨hi _ (le_max_left _ _), hxy, hj _ (le_max_right _ _)⟩⟩
    · rintro ⟨n,hxy⟩
      exact hxy.collapse hf fun _ _ h' => h'.2.1

end Test
end Pseudo

#print axioms Pseudo.AlmostEq.refl
#print axioms Pseudo.AlmostEq.symm
#print axioms Pseudo.AlmostEq.trans
#print axioms Pseudo.tail_equiv
#print axioms Pseudo.tail_eventual
#print axioms Pseudo.trim
#print axioms Pseudo.Listing.keepSym
#print axioms Pseudo.Listing.keepInc
#print axioms Pseudo.Listing.keepMeas
#print axioms Pseudo.Test.component
#print axioms Pseudo.Test.recovers
