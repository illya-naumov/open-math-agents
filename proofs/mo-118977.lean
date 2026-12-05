import OMAStatements.S_mo_118977

-- Problem: Support of functions on compact groups, and their Fourier transforms
-- Upstream: formal-conjectures statements/mo-118977.lean:0 (declaration OMA.S_mo_118977.main)
-- Credit: @illya-naumov (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
The statement is false as formalized: no regularity is asked of the class functions, and the
Fourier transform is a Bochner integral, which is `0` for a non-integrable function.

Any function of the trace is a class function. Take `f m = ψ (Re (tr m))` with
`ψ c = 1 / (2 - c)` for `c ≠ 2` and `ψ 2 = 1`, and `g = 0`. Then `logFn f x = ψ (2 cos x)` is
nonzero on `(-π, π]`, so its closed support is `[-π, π]`, a convex set. On `(0, 1]` it is at
least `1 / x` (because `2 - 2 cos x ≤ x² ≤ x`), so it is not integrable and its Fourier transform
vanishes identically, like that of `logFn 0 = 0`. But the closed support of `0` is empty.
-/

namespace OMA.P_mo_118977

open MeasureTheory

/-- `ψ c = 1 / (2 - c)` away from `2`, and `ψ 2 = 1`. -/
noncomputable def psi (c : ℝ) : ℝ := if c = 2 then 1 else (2 - c)⁻¹

theorem psi_ne_zero (c : ℝ) : psi c ≠ 0 := by
  unfold psi
  split_ifs with h
  · exact one_ne_zero
  · exact inv_ne_zero (sub_ne_zero.mpr (Ne.symm h))

/-- The class function `m ↦ ψ (Re (tr m))`. -/
noncomputable def f (m : OMA.S_mo_118977.M) : ℂ := ((psi (Matrix.trace m).re : ℝ) : ℂ)

theorem classFn_f : OMA.S_mo_118977.ClassFn f := by
  intro a _ b _
  unfold f
  rw [Matrix.trace_mul_comm]

theorem logFn_f_of_mem {x : ℝ} (hx : x ∈ Set.Ioc (-Real.pi) Real.pi) :
    OMA.S_mo_118977.logFn f x = ((psi (2 * Real.cos x) : ℝ) : ℂ) := by
  unfold OMA.S_mo_118977.logFn
  rw [if_pos hx]
  unfold f
  have htr : (Matrix.trace (!![Complex.exp (x * Complex.I), 0; 0,
      Complex.exp (-(x : ℂ) * Complex.I)] : OMA.S_mo_118977.M)).re = 2 * Real.cos x := by
    have h1 : Complex.exp (-(x : ℂ) * Complex.I) = Complex.exp (((-x : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.ofReal_neg]
    rw [Matrix.trace_fin_two_of, Complex.add_re, h1, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    ring
  rw [htr]

theorem logFn_of_notMem (h : OMA.S_mo_118977.M → ℂ) {x : ℝ}
    (hx : x ∉ Set.Ioc (-Real.pi) Real.pi) : OMA.S_mo_118977.logFn h x = 0 := by
  unfold OMA.S_mo_118977.logFn
  rw [if_neg hx]

theorem support_logFn_f :
    Function.support (OMA.S_mo_118977.logFn f) = Set.Ioc (-Real.pi) Real.pi := by
  ext x
  constructor
  · intro hx
    by_contra hn
    exact hx (logFn_of_notMem f hn)
  · intro hx
    show OMA.S_mo_118977.logFn f x ≠ 0
    rw [logFn_f_of_mem hx]
    exact_mod_cast psi_ne_zero _

theorem tsupport_logFn_f :
    tsupport (OMA.S_mo_118977.logFn f) = Set.Icc (-Real.pi) Real.pi := by
  unfold tsupport
  rw [support_logFn_f, closure_Ioc (ne_of_lt (by linarith [Real.pi_pos]))]

theorem logFn_zero : OMA.S_mo_118977.logFn (0 : OMA.S_mo_118977.M → ℂ) = 0 := by
  funext x
  unfold OMA.S_mo_118977.logFn
  split_ifs <;> rfl

theorem tsupport_zero_fun : tsupport (0 : ℝ → ℂ) = ∅ := by
  unfold tsupport
  have h : Function.support (0 : ℝ → ℂ) = ∅ := by
    ext x
    simp
  rw [h, closure_empty]

theorem inv_le_norm {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    ‖x⁻¹‖ ≤ ‖OMA.S_mo_118977.logFn f x‖ := by
  have hx0 : 0 < x := hx.1
  have hx1 : x ≤ 1 := hx.2
  have hmem : x ∈ Set.Ioc (-Real.pi) Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
  have hcos : Real.cos x < 1 := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (le_refl (0 : ℝ))
      (by linarith [Real.pi_gt_three] : x ≤ Real.pi / 2) hx0
    rwa [Real.cos_zero] at h
  have hlow : 1 - x ^ 2 / 2 ≤ Real.cos x := Real.one_sub_sq_div_two_le_cos
  have hpos : 0 < 2 - 2 * Real.cos x := by linarith
  have hsq : x ^ 2 ≤ x := by nlinarith
  have hle : 2 - 2 * Real.cos x ≤ x := by linarith
  have hpsi : psi (2 * Real.cos x) = (2 - 2 * Real.cos x)⁻¹ := by
    unfold psi
    rw [if_neg (by intro h; linarith)]
  rw [logFn_f_of_mem hmem, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hx0), hpsi, abs_of_pos (inv_pos.mpr hpos)]
  exact inv_anti₀ hpos hle

theorem not_integrable (ξ : ℝ) :
    ¬ Integrable (fun x : ℝ =>
      Complex.exp (-(ξ * x : ℝ) * Complex.I) * OMA.S_mo_118977.logFn f x) := by
  intro hint
  have h2 : (fun x : ℝ => ‖Complex.exp (-(ξ * x : ℝ) * Complex.I) *
      OMA.S_mo_118977.logFn f x‖) = fun x : ℝ => ‖OMA.S_mo_118977.logFn f x‖ := by
    funext x
    have e : -((ξ * x : ℝ) : ℂ) * Complex.I = ((-(ξ * x) : ℝ) : ℂ) * Complex.I := by
      rw [Complex.ofReal_neg]
    rw [norm_mul, e, Complex.norm_exp_ofReal_mul_I, one_mul]
  have h1 := hint.norm
  rw [h2] at h1
  have hnorm : IntegrableOn (fun x : ℝ => ‖OMA.S_mo_118977.logFn f x‖) (Set.Ioc 0 1) :=
    h1.integrableOn
  have hinv : IntegrableOn (fun x : ℝ => x⁻¹) (Set.Ioc 0 1) := by
    refine Integrable.mono' hnorm measurable_inv.aestronglyMeasurable ?_
    exact (ae_restrict_iff' measurableSet_Ioc).mpr
      (Filter.Eventually.of_forall fun x hx => inv_le_norm hx)
  have hII : IntervalIntegrable (fun x : ℝ => x⁻¹) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hinv
  rw [intervalIntegrable_inv_iff] at hII
  rcases hII with h | h
  · exact zero_ne_one h
  · exact h Set.left_mem_uIcc

end OMA.P_mo_118977

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_118977.main) := by
  intro h
  have hft : OMA.S_mo_118977.ft (OMA.S_mo_118977.logFn OMA.P_mo_118977.f) =
      OMA.S_mo_118977.ft (OMA.S_mo_118977.logFn 0) := by
    funext ξ
    unfold OMA.S_mo_118977.ft
    rw [MeasureTheory.integral_undef (OMA.P_mo_118977.not_integrable ξ),
      OMA.P_mo_118977.logFn_zero]
    simp
  have key := h OMA.P_mo_118977.f 0 OMA.P_mo_118977.classFn_f (fun a _ b _ => rfl)
    (by
      rw [OMA.P_mo_118977.tsupport_logFn_f]
      exact convex_Icc _ _)
    (by
      rw [OMA.P_mo_118977.logFn_zero, OMA.P_mo_118977.tsupport_zero_fun]
      exact convex_empty)
    hft
  rw [OMA.P_mo_118977.tsupport_logFn_f, OMA.P_mo_118977.logFn_zero,
    OMA.P_mo_118977.tsupport_zero_fun] at key
  have h0 : (0 : ℝ) ∈ Set.Icc (-Real.pi) Real.pi :=
    ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩
  rw [key] at h0
  exact h0
