import OMAStatements.S_mo_117540

-- Problem: Immersions of Topoi
-- Upstream: formal-conjectures statements/mo-117540.lean:0 (declaration OMA.S_mo_117540.main)
-- Credit: @illya-naumov (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
The statement is false. The cube map `x ↦ x ^ 3` is a homeomorphism of the real line, so a
predicate invariant under postcomposition with homeomorphisms takes the same value on the identity
and on the cube map. Both are smooth, the derivative of the identity never vanishes, and the
derivative of the cube map vanishes at `0`; so the second condition gives opposite values.
-/

namespace OMA.P_mo_117540

theorem cube_surjective : Function.Surjective (fun x : ℝ => x ^ 3) := by
  refine Continuous.surjective (continuous_pow 3) (Filter.tendsto_pow_atTop (by norm_num)) ?_
  have h : Filter.Tendsto (fun x : ℝ => -((-x) ^ 3)) Filter.atBot Filter.atBot :=
    Filter.tendsto_neg_atTop_atBot.comp
      ((Filter.tendsto_pow_atTop (α := ℝ) (n := 3) (by norm_num)).comp
        Filter.tendsto_neg_atBot_atTop)
  refine h.congr fun x => ?_
  ring

/-- The cube map as a homeomorphism of the real line. -/
noncomputable def cube : ℝ ≃ₜ ℝ :=
  (StrictMono.orderIsoOfSurjective (fun x : ℝ => x ^ 3) (Odd.strictMono_pow ⟨1, rfl⟩)
    cube_surjective).toHomeomorph

end OMA.P_mo_117540

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_117540.main) := by
  rintro ⟨P, hinv, hsmooth⟩
  have hid : P (ContinuousMap.id ℝ) := by
    refine (hsmooth (ContinuousMap.id ℝ) contDiff_id).mpr fun x => ?_
    show deriv (id : ℝ → ℝ) x ≠ 0
    rw [deriv_id]
    exact one_ne_zero
  obtain ⟨c, hc⟩ : ∃ c : C(ℝ, ℝ), c = (⟨OMA.P_mo_117540.cube,
      OMA.P_mo_117540.cube.continuous⟩ : C(ℝ, ℝ)).comp (ContinuousMap.id ℝ) := ⟨_, rfl⟩
  have hcfun : ⇑c = fun x : ℝ => x ^ 3 := by
    rw [hc]
    rfl
  have hPc : P c := by
    rw [hc]
    exact (hinv _ _).mpr hid
  have hsm : ContDiff ℝ ⊤ c := by
    rw [hcfun]
    exact contDiff_id.pow 3
  have h0 := (hsmooth c hsm).mp hPc 0
  rw [hcfun] at h0
  exact h0 (by simp)
