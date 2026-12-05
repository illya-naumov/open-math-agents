import OMAStatements.S_mo_187176

-- Problem: Breaking down the co power of a topological space
-- Upstream: formal-conjectures statements/mo-187176.lean:0 (declaration OMA.S_mo_187176.main)
-- Credit: @illya-naumov (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
The statement is false for the empty space `X = Empty`, which is compact, Hausdorff and
homeomorphic to its nontrivial power `Bool → Empty`.

If `Empty ≃ₜ (J → A)` then `J → A` is empty, so `A` is empty. But every empty space is
homeomorphic to `Bool → Empty`, a nontrivial power, so no admissible `A` exists.
-/

namespace OMA.P_mo_187176

/-- Two empty topological spaces are homeomorphic. -/
def emptyHomeo (A B : Type) [TopologicalSpace A] [TopologicalSpace B] [IsEmpty A] [IsEmpty B] :
    A ≃ₜ B where
  toEquiv := Equiv.equivOfIsEmpty A B
  continuous_toFun := continuous_iff_continuousAt.mpr fun x => isEmptyElim x
  continuous_invFun := continuous_iff_continuousAt.mpr fun x => isEmptyElim x

end OMA.P_mo_187176

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_187176.main) := by
  intro h
  haveI hBE : IsEmpty (Bool → Empty) := isEmpty_pi.mpr ⟨true, inferInstance⟩
  obtain ⟨A, tA, ⟨J, ⟨e⟩⟩, hA⟩ := h Empty
    ⟨Bool, inferInstance, ⟨OMA.P_mo_187176.emptyHomeo Empty (Bool → Empty)⟩⟩
  haveI hJA : IsEmpty (J → A) := ⟨fun g => (e.symm g).elim⟩
  obtain ⟨j, hj⟩ := isEmpty_pi.mp hJA
  haveI : IsEmpty A := hj
  exact hA ⟨Empty, inferInstance, Bool, inferInstance,
    ⟨OMA.P_mo_187176.emptyHomeo A (Bool → Empty)⟩⟩
