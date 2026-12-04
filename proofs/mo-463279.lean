import OMAStatements.S_mo_463279

-- Problem: Free-forgetful adjunctions and topoi
-- Upstream: formal-conjectures statements/mo-463279.lean:0 (declaration OMA.S_mo_463279.main)
-- Credit: @illya-naumov (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
* A map out of `Free X = Bool × X` is determined by its values on `(true, x)`, since
  `f (false, x) = p (f (true, x))`; conversely any `g : X → A.X` extends, using idempotence.
* Functions on `Bool × X` are curried functions.
* `Free Unit` is not terminal: the identity and the constant map at `(false, ())` are two
  different endomorphisms of it.
* If `Ω` classifies subobjects then `Ω.X ≃ Map (Free Unit) Ω ≃ Sub (Free Unit)`, and
  `Free Unit` has three different subobjects (`∅`, `{(false, ())}`, everything), while
  `Set Unit` only has two elements.
-/

namespace OMA.P_mo_463279

/-- Maps out of the free object. -/
def freeEquiv (X : Type) (A : OMA.S_mo_463279.Act) :
    OMA.S_mo_463279.Map (OMA.S_mo_463279.Free X) A ≃ (X → A.X) where
  toFun f := fun x => f.val (true, x)
  invFun g := ⟨fun t => if t.1 then g t.2 else A.p (g t.2), by
    intro t
    obtain ⟨b, x⟩ := t
    cases b
    · show (if (false : Bool) then g x else A.p (g x)) =
        A.p (if (false : Bool) then g x else A.p (g x))
      simp [A.idem]
    · show (if (false : Bool) then g x else A.p (g x)) =
        A.p (if (true : Bool) then g x else A.p (g x))
      simp⟩
  left_inv f := by
    apply Subtype.ext
    funext t
    obtain ⟨b, x⟩ := t
    cases b
    · show (if (false : Bool) then f.val (true, x) else A.p (f.val (true, x))) = f.val (false, x)
      have h : f.val (false, x) = A.p (f.val (true, x)) := f.property (true, x)
      simp [h]
    · show (if (true : Bool) then f.val (true, x) else A.p (f.val (true, x))) = f.val (true, x)
      simp
  right_inv g := by
    funext x
    show (if (true : Bool) then g x else A.p (g x)) = g x
    simp

/-- Functions on the free object. -/
def freeFun (X Y : Type) : ((OMA.S_mo_463279.Free X).X → Y) ≃ (X → Bool → Y) where
  toFun f := fun x b => f (b, x)
  invFun g := fun t => g t.2 t.1
  left_inv _ := rfl
  right_inv _ := rfl

theorem part3 : ¬ (∀ A : OMA.S_mo_463279.Act,
    Nonempty (Unique (OMA.S_mo_463279.Map A (OMA.S_mo_463279.Free Unit)))) := by
  intro h
  obtain ⟨u⟩ := h (OMA.S_mo_463279.Free Unit)
  have h1 := u.uniq ⟨id, fun _ => rfl⟩
  have h2 := u.uniq ⟨fun _ => (false, ()), fun _ => rfl⟩
  have h3 := congrArg Subtype.val (h1.trans h2.symm)
  have h4 := congrFun h3 (true, ())
  have h5 : true = false := congrArg Prod.fst h4
  exact Bool.noConfusion h5

theorem part4 (Ω : OMA.S_mo_463279.Act)
    (hΩ : ∀ A : OMA.S_mo_463279.Act,
      Nonempty (OMA.S_mo_463279.Map A Ω ≃ OMA.S_mo_463279.Sub A)) :
    ¬ Nonempty (Ω.X ≃ Set Unit) := by
  rintro ⟨e⟩
  obtain ⟨c⟩ := hΩ (OMA.S_mo_463279.Free Unit)
  obtain ⟨E, -⟩ : ∃ E : OMA.S_mo_463279.Sub (OMA.S_mo_463279.Free Unit) ≃ Set Unit, True :=
    ⟨c.symm.trans ((freeEquiv Unit Ω).trans ((Equiv.funUnique Unit Ω.X).trans e)), trivial⟩
  have hinj : ∀ s t : OMA.S_mo_463279.Sub (OMA.S_mo_463279.Free Unit),
      (() ∈ E s ↔ () ∈ E t) → s = t := by
    intro s t h
    apply E.injective
    ext u
    cases u
    exact h
  obtain ⟨s0, hs0⟩ : ∃ s : OMA.S_mo_463279.Sub (OMA.S_mo_463279.Free Unit), s.val = ∅ :=
    ⟨⟨∅, fun x hx => absurd hx (Set.notMem_empty x)⟩, rfl⟩
  obtain ⟨s1, hs1⟩ : ∃ s : OMA.S_mo_463279.Sub (OMA.S_mo_463279.Free Unit),
      s.val = {x | x.1 = false} := ⟨⟨{x | x.1 = false}, fun _ _ => rfl⟩, rfl⟩
  obtain ⟨s2, hs2⟩ : ∃ s : OMA.S_mo_463279.Sub (OMA.S_mo_463279.Free Unit),
      s.val = Set.univ := ⟨⟨Set.univ, fun _ _ => Set.mem_univ _⟩, rfl⟩
  have h01 : s0 ≠ s1 := by
    intro h
    have hm : ((false, ()) : Bool × Unit) ∈ s1.val := by
      rw [hs1]
      rfl
    rw [← h, hs0] at hm
    exact hm
  have h02 : s0 ≠ s2 := by
    intro h
    have hm : ((false, ()) : Bool × Unit) ∈ s2.val := by
      rw [hs2]
      exact Set.mem_univ _
    rw [← h, hs0] at hm
    exact hm
  have h12 : s1 ≠ s2 := by
    intro h
    have hm : ((true, ()) : Bool × Unit) ∈ s2.val := by
      rw [hs2]
      exact Set.mem_univ _
    rw [← h, hs1] at hm
    exact Bool.noConfusion (hm : true = false)
  have key : ∀ p q r : Prop, (p ↔ q) ∨ (p ↔ r) ∨ (q ↔ r) := by
    intro p q r
    by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;> simp [hp, hq, hr]
  rcases key (() ∈ E s0) (() ∈ E s1) (() ∈ E s2) with h | h | h
  · exact h01 (hinj _ _ h)
  · exact h02 (hinj _ _ h)
  · exact h12 (hinj _ _ h)

end OMA.P_mo_463279

theorem OMA.solution : type_of% @OMA.S_mo_463279.main := by
  exact ⟨fun X A => ⟨OMA.P_mo_463279.freeEquiv X A⟩, fun X Y => ⟨OMA.P_mo_463279.freeFun X Y⟩,
    OMA.P_mo_463279.part3, OMA.P_mo_463279.part4⟩
