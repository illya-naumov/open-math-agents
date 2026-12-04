import OMAStatements.S_mo_364032

-- Problem: Projective objects for compact po-spaces
-- Upstream: formal-conjectures statements/mo-364032.lean:0 (declaration OMA.S_mo_364032.main)
-- Credit: @illya-naumov (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
A compact space with a closed partial order is Hausdorff, and any Hausdorff space carries the
equality order, which is closed because the diagonal is.

* Let `X` be projective. Lift the identity `X → X` along the identity from `X` with the equality
  order to `X` with its own order (a monotone continuous surjection). The lift is the identity
  and is monotone into the equality order, so `x ≤ y` implies `x = y`.
  Now any continuous maps `f : X → Z`, `g : Y → Z` between compact Hausdorff spaces, `g`
  surjective, are monotone for the equality orders on `Y` and `Z`, so `f` lifts. Thus `X` is
  projective among compact Hausdorff spaces, hence extremally disconnected (Gleason).
* Conversely, an extremally disconnected compact Hausdorff space is projective among compact
  Hausdorff spaces (Gleason), and with the equality order on `X` every lift is monotone.
-/

namespace OMA.P_mo_364032

universe u

/-- The equality order. -/
abbrev eqOrder (X : Type u) : PartialOrder X where
  le := fun a b => a = b
  le_refl := fun _ => rfl
  le_trans := fun _ _ _ h1 h2 => h1.trans h2
  le_antisymm := fun _ _ h _ => h

/-- The equality order on a Hausdorff space is closed. -/
theorem eqOrder_closed (X : Type u) [TopologicalSpace X] [T2Space X] :
    @OrderClosedTopology X _ (eqOrder X).toPreorder :=
  @OrderClosedTopology.mk X _ (eqOrder X).toPreorder isClosed_diagonal

end OMA.P_mo_364032

theorem OMA.solution : type_of% @OMA.S_mo_364032.main := by
  intro X _ _ _ _
  haveI : T2Space X := OrderClosedTopology.to_t2Space
  constructor
  · intro hproj
    unfold OMA.S_mo_364032.ProjectiveForSurjections at hproj
    have hord : ∀ x y : X, x ≤ y → x = y := by
      intro x y hxy
      obtain ⟨h, -, hmono, hgh⟩ := @hproj X X _ _ (OMA.P_mo_364032.eqOrder X) _ _ _
        (OMA.P_mo_364032.eqOrder_closed X) _ id id continuous_id monotone_id continuous_id
        (fun a b (hab : a = b) => le_of_eq hab) Function.surjective_id
      have h1 : h x = h y := hmono hxy
      have hx : h x = x := congrFun hgh x
      have hy : h y = y := congrFun hgh y
      rw [← hx, ← hy]
      exact h1
    refine ⟨?_, hord⟩
    have hP : CompactT2.Projective X := by
      intro Y Z _ _ _ _ _ _ f g hf hg hsurj
      obtain ⟨h, hc, -, hgh⟩ := @hproj Y Z _ _ (OMA.P_mo_364032.eqOrder Y)
        (OMA.P_mo_364032.eqOrder Z) _ _ (OMA.P_mo_364032.eqOrder_closed Y)
        (OMA.P_mo_364032.eqOrder_closed Z) f g hf
        (fun a b hab => congrArg f (hord a b hab)) hg (fun a b (hab : a = b) => congrArg g hab)
        hsurj
      exact ⟨h, hc, hgh⟩
    exact hP.extremallyDisconnected
  · rintro ⟨hED, hord⟩
    unfold OMA.S_mo_364032.ProjectiveForSurjections
    intro Y Z _ _ _ _ _ _ _ _ f g hf _ hg _ hsurj
    haveI := hED
    haveI : T2Space Y := OrderClosedTopology.to_t2Space
    haveI : T2Space Z := OrderClosedTopology.to_t2Space
    obtain ⟨h, hc, hgh⟩ := CompactT2.ExtremallyDisconnected.projective (A := X) hf hg hsurj
    refine ⟨h, hc, fun a b hab => ?_, hgh⟩
    rw [hord a b hab]
