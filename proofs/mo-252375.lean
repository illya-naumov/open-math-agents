import OMAStatements.S_mo_252375

-- Problem: Decay of frequencies of solution of the heat equation with a potential
-- Upstream: formal-conjectures statements/mo-252375.lean:0 (declaration OMA.S_mo_252375.main)
-- Credit: @illya-naumov (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
The statement is false: nothing is assumed about the sign of the potential `a`. Take `a = -4`,
`k = 1`, `t = 1` and `g` the indicator of `[1, 2]`. On `[1, 2]` one has `x² - 4 ≤ 0`, so the
weight `exp (-2 (x² - 4))` is at least `1` and the left side is at least `∫_{[1,2]} 1 = 1`, while
the right side is `exp (-2) * 1 < 1`.
-/

namespace OMA.P_mo_252375

open MeasureTheory

/-- The indicator of `[1, 2]`. -/
noncomputable def g : ℝ → ℂ := Set.indicator (Set.Icc (1 : ℝ) 2) (fun _ => (1 : ℂ))

theorem g_memLp : MemLp g 2 volume := by
  unfold g
  exact memLp_indicator_const 2 measurableSet_Icc 1 (Or.inr (by simp))

theorem norm_sq_g (x : ℝ) :
    ‖g x‖ ^ 2 = Set.indicator (Set.Icc (1 : ℝ) 2) (fun _ => (1 : ℝ)) x := by
  unfold g
  by_cases hx : x ∈ Set.Icc (1 : ℝ) 2
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
    simp
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
    simp

theorem vol : (volume : Measure ℝ).real (Set.Icc (1 : ℝ) 2) = 1 := by
  rw [measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
  norm_num

theorem rhs : ∫ x, ‖g x‖ ^ 2 = 1 := by
  simp_rw [norm_sq_g]
  rw [integral_indicator_const _ measurableSet_Icc, vol]
  simp

theorem lhs :
    1 ≤ ∫ x in {x : ℝ | 1 ≤ |x|}, Real.exp (-2 * 1 * (x ^ 2 + -4)) * ‖g x‖ ^ 2 := by
  have e : ∀ x : ℝ, Real.exp (-2 * 1 * (x ^ 2 + -4)) * ‖g x‖ ^ 2 =
      Set.indicator (Set.Icc (1 : ℝ) 2) (fun x => Real.exp (-2 * 1 * (x ^ 2 + -4))) x := by
    intro x
    rw [norm_sq_g]
    by_cases hx : x ∈ Set.Icc (1 : ℝ) 2
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, mul_one]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero]
  simp_rw [e]
  rw [setIntegral_indicator measurableSet_Icc]
  have hsub : {x : ℝ | 1 ≤ |x|} ∩ Set.Icc 1 2 = Set.Icc 1 2 := by
    apply Set.inter_eq_right.mpr
    intro x hx
    exact hx.1.trans (le_abs_self x)
  rw [hsub]
  have hcont : Continuous fun x : ℝ => Real.exp (-2 * 1 * (x ^ 2 + -4)) := by fun_prop
  have hmono := setIntegral_mono_on (μ := volume)
    (continuous_const : Continuous fun _ : ℝ => (1 : ℝ)).integrableOn_Icc
    hcont.integrableOn_Icc measurableSet_Icc
    (fun x (hx : x ∈ Set.Icc (1 : ℝ) 2) => Real.one_le_exp (by
      nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (by linarith [hx.1] : (0 : ℝ) ≤ x + 2)]))
  rw [setIntegral_const, vol] at hmono
  simpa using hmono

end OMA.P_mo_252375

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_252375.main) := by
  intro h
  have key := h (-4) 1 1 one_pos zero_le_one OMA.P_mo_252375.g OMA.P_mo_252375.g_memLp
  rw [OMA.P_mo_252375.rhs] at key
  have h1 := OMA.P_mo_252375.lhs
  have h2 : Real.exp (-2 * 1 * 1 ^ 2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith
