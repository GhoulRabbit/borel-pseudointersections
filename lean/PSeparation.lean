import PBridge

/-!
# A fixed test can also separate different classes

For the choices constructed in Theorem 2.2, one can read off F from
infinite intersections of chosen sets with rows. The final example
shows why a proper colouring of the underlying graph alone does not
give the list bound, even on the three-vertex path.
-/

namespace Pseudo

variable {X : Type*} [MeasurableSpace X] {E F : X → X → Prop}

theorem Choices.distinguishes {A : X → Set ℕ} (h : Choices E F A) :
    ∃ P : X → Set ℕ, Measurable P ∧ (∀ x, (P x).Infinite) ∧
      (∀ x, P x ⊆ A x) ∧ (∀ ⦃x y⦄, F x y → AlmostEq (P x) (P y)) ∧
      (∀ ⦃x y⦄, E x y → (F x y ↔ (P x ∩ A y).Infinite)) := by
  obtain ⟨a, hm, good, agree, separate⟩ := h
  let P := fun x => Set.range fun n => a n x
  have inf (x : X) : (P x).Infinite := by
    apply Set.infinite_range_of_injective
    intro i j e
    have h' := congrArg level e
    rw [(good i x).1, (good j x).1] at h'
    exact Nat.succ.inj h'
  have inside (x : X) : P x ⊆ A x := by
    rintro _ ⟨n,rfl⟩
    exact (good n x).2
  have eq : ∀ ⦃x y⦄, F x y → AlmostEq (P x) (P y) := by
    intro x y hxy
    obtain ⟨m,hm'⟩ := agree hxy
    exact range_agree hm'
  refine ⟨P,ms_range hm,inf,inside,eq,?_⟩
  intro x y hxy
  constructor
  · intro hf hn
    apply inf x
    apply (hn.union (eq hf).1).subset
    intro k hk
    by_cases hy : k ∈ P y
    · exact Or.inl ⟨hk,inside y hy⟩
    · exact Or.inr ⟨hk,hy⟩
  · intro hi
    by_contra notF
    obtain ⟨m,hs⟩ := separate hxy notF
    apply hi
    apply ((Set.finite_lt_nat m).image fun n => a n x).subset
    rintro _ ⟨⟨n,rfl⟩,hy⟩
    exact ⟨n,lt_of_not_ge fun hn => hs n hn hy,rfl⟩

/-- The path 0–1–2 with colouring 0,1,0 violates the two-colour list
bound. The second power would require all three colours. -/
theorem first_power_fails :
    ∃ (G : Fin 3 → Fin 3 → Prop) (c : Fin 3 → ℕ) (s : Finset ℕ),
      Sym G ∧ s.card = 2 ∧ Separates G 1 c ∧ ¬Separates G 2 c ∧
      (∀ i, Conn G 0 i ∧ c i ∈ s) ∧ s.card < Fintype.card (Fin 3) := by
  let c := fun i : Fin 3 => if i = 1 then 1 else (0 : ℕ)
  let G := fun i j => c i ≠ c j
  have p : G 0 1 := by unfold G c; decide
  have q : G 1 2 := by unfold G c; decide
  refine ⟨G,c,{0,1},fun _ _ h => Ne.symm h,by decide,?_,?_,?_,by decide⟩
  · intro x y k hk path h
    cases k with
    | zero => exact path
    | succ k =>
      obtain rfl : k = 0 := by omega
      obtain ⟨z,hz,hzy⟩ := path
      change z = y at hzy
      subst z
      exact (hz h).elim
  · intro hs
    have hne : (0 : Fin 3) ≠ 2 := by decide
    exact hne (hs (le_refl 2) ((Walk.single p).add (Walk.single q)) rfl)
  · intro i
    have ht : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases ht with rfl | rfl | rfl
    · exact ⟨Conn.refl _ _,by unfold c; decide⟩
    · exact ⟨Conn.edge p,by unfold c; decide⟩
    · exact ⟨(Conn.edge p).trans (Conn.edge q),by unfold c; decide⟩

end Pseudo

#print axioms Pseudo.Choices.distinguishes
#print axioms Pseudo.first_power_fails
