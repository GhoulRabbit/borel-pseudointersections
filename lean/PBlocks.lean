import PTight

/-!
# Connected blocks at every positive level

Keeping a largest eligible class is not quite enough. Taking its connected
components in the current graph gives the path length needed to separate
it from a neighbour in a different subequivalence class.
-/

namespace Pseudo

variable {X : Type*} [MeasurableSpace X] {E F : X → X → Prop}
    {R : ℕ → X → X → Prop} {n m : ℕ} {x y : X}

namespace Listing

def gate (e : Listing E) (R : ℕ → X → X → Prop) (n : ℕ) (x y : X) :=
  e.link n x y ∧ Tight R n x y

theorem gateInc (e : Listing E) (hn : n ≤ m) (h : e.gate R n x y) :
    e.gate R m x y :=
  ⟨e.linkInc hn h.1, tight_mono hn h.2⟩

end Listing

/-- The index n denotes the positive level n+1. -/
structure Blocks (e : Listing E) (F : X → X → Prop) where
  cls : ℕ → X → Finset X
  root : ∀ n x, x ∈ cls n x
  size : ∀ n x, (cls n x).card ≤ n+1
  inside : ∀ ⦃n x y⦄, y ∈ cls n x → F x y
  close : ∀ ⦃n x y⦄, y ∈ cls n x → ∃ k < n+1, Walk (e.link (n+1)) k x y
  scan : ∀ n, BRel fun x y => y ∈ cls n x
  agree : ∀ ⦃x y⦄, F x y → ∃ m, ∀ n ≥ m, cls n x = cls n y

namespace Exhausts

variable (r : Exhausts F R) (e : Listing E)
include r

theorem gate_sym (n : ℕ) : Sym (e.gate R n) :=
  fun _ _ h => ⟨e.linkSym n h.1, (r.tight_equiv n).symm h.2⟩

theorem cell (n : ℕ) (x : X) :
    ∃ s : Finset X, s.card ≤ n+1 ∧ Patch (e.gate R (n+1)) x s ∧
      ∀ y, y ∈ s ↔ Conn (e.gate R (n+1)) x y := by
  obtain ⟨u,hu,hsub⟩ := r.tight_small (Nat.succ_pos n) x
  obtain ⟨s,hsize,hp,hfull⟩ := bounded_component (r.gate_sym e (n+1)) x (n+1) (by
    intro s p hs
    have hsu : s ⊆ u := fun y hy => hsub y <|
      (p.inside y hy).collapse (r.tight_equiv _) fun _ _ h => h.2
    have := (Finset.card_le_card hsu).trans hu
    omega)
  exact ⟨s,hsize,hp, fun y => ⟨hp.inside y, hfull y⟩⟩

theorem blocks [MeasurableSpace.CountablySeparated X] (he : Equivalence E)
    (sub : ∀ ⦃x y⦄, F x y → E x y) : Nonempty (Blocks e F) := by
  let cls := fun n x => (r.cell e n x).choose
  have hp (n : ℕ) (x : X) : Patch (e.gate R (n+1)) x (cls n x) :=
    (r.cell e n x).choose_spec.2.1
  have mem (n : ℕ) (x y : X) : y ∈ cls n x ↔ Conn (e.gate R (n+1)) x y :=
    (r.cell e n x).choose_spec.2.2 y
  have size (n : ℕ) (x : X) : (cls n x).card ≤ n+1 := (r.cell e n x).choose_spec.1
  refine ⟨⟨cls,fun n x => (hp n x).root,size,?_,?_,?_,?_⟩⟩
  · intro n x y h
    exact r.tight_sub (((mem _ _ _).mp h).collapse (r.tight_equiv _) fun _ _ h' => h'.2)
  · intro n x y h
    obtain ⟨k,hk,path⟩ := (hp n x).diam x (hp n x).root y h
    exact ⟨k,lt_of_lt_of_le hk (size n x),path.mono fun _ _ g => g.1⟩
  · intro n
    have hgate : BRel (e.gate R (n+1)) :=
      Measurable.and (e.linkMeas _) (r.tight_meas e sub _)
    exact ms_equiv (e.connMeas hgate fun _ _ g => e.linkSub g.1)
      fun p => (mem n p.1 p.2).symm
  · intro x y hxy
    obtain ⟨i,hi⟩ := e.eventuallyLink he (sub hxy)
    obtain ⟨j,hj⟩ := r.tight_eventual hxy
    refine ⟨max i j, ?_⟩
    intro n hn
    have p : Conn (e.gate R (n+1)) x y :=
      Conn.edge ⟨hi _ (by omega), hj _ (by omega)⟩
    apply Finset.ext
    intro z
    rw [mem, mem]
    exact ⟨fun hz => (p.symm (r.gate_sym e _)).trans hz, fun hz => p.trans hz⟩

end Exhausts
end Pseudo

#print axioms Pseudo.Listing.gateInc
#print axioms Pseudo.Exhausts.gate_sym
#print axioms Pseudo.Exhausts.cell
#print axioms Pseudo.Exhausts.blocks
