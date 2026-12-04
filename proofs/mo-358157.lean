import OMAStatements.S_mo_358157

-- Problem: Borel measurability
-- Upstream: formal-conjectures statements/mo-358157.lean:0 (declaration OMA.S_mo_358157.main)
-- Credit: @illya-naumov (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
A continuous injection `i` from a sigma-compact space `X` into a Hausdorff space `Y` is a
measurable embedding for the Borel sigma-algebras.

Write `X` as the union of the compact sets `K n = compactCovering X n`. The restriction of `i`
to `K n` is a continuous injection from a compact space into a Hausdorff space, so it is a
closed embedding and hence a measurable embedding. For a Borel set `s` this makes each
`i '' (s ∩ K n)` Borel, and `i '' s` is their countable union. The measurable equivalence onto
the range is then `MeasurableEmbedding.equivRange`.
-/

namespace OMA.P_mo_358157

open Set in
/-- The image of a Borel set under a continuous injection from a sigma-compact space into a
Hausdorff space is Borel. -/
theorem measurableSet_image_of_sigmaCompact {X : Type*} {Y : Type*}
    [TopologicalSpace X] [SigmaCompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    {i : X → Y} (hi : Continuous i) (hinj : Function.Injective i)
    {s : Set X} (hs : MeasurableSet s) : MeasurableSet (i '' s) := by
  have hcover : i '' s = ⋃ n : ℕ, i '' (s ∩ compactCovering X n) := by
    rw [← image_iUnion, ← inter_iUnion, iUnion_compactCovering, inter_univ]
  rw [hcover]
  refine MeasurableSet.iUnion fun n => ?_
  haveI : CompactSpace (compactCovering X n) :=
    isCompact_iff_compactSpace.mp (isCompact_compactCovering X n)
  have hg : Topology.IsClosedEmbedding (i ∘ (Subtype.val : compactCovering X n → X)) :=
    (hi.comp continuous_subtype_val).isClosedEmbedding (hinj.comp Subtype.val_injective)
  have himg : i '' (s ∩ compactCovering X n) =
      (i ∘ (Subtype.val : compactCovering X n → X)) '' (Subtype.val ⁻¹' s) := by
    ext y
    constructor
    · rintro ⟨x, ⟨hxs, hxK⟩, rfl⟩
      exact ⟨⟨x, hxK⟩, hxs, rfl⟩
    · rintro ⟨⟨x, hxK⟩, hxs, rfl⟩
      exact ⟨x, ⟨hxs, hxK⟩, rfl⟩
  rw [himg]
  exact hg.measurableEmbedding.measurableSet_image.mpr (measurable_subtype_coe hs)

end OMA.P_mo_358157

theorem OMA.solution : type_of% @OMA.S_mo_358157.main := by
  intro X Y _ _ _ _ _ _ _ _ _ _ _ i hi hinj
  have hemb : MeasurableEmbedding i :=
    ⟨hinj, hi.measurable, fun _ hs =>
      OMA.P_mo_358157.measurableSet_image_of_sigmaCompact hi hinj hs⟩
  exact ⟨hemb, hemb.equivRange, fun x => by rw [hemb.equivRange_apply]⟩
