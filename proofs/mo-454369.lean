import OMAStatements.S_mo_454369

-- Problem: Ratio of theta functions as roots of polynomials
-- Upstream: formal-conjectures statements/mo-454369.lean:0 (declaration OMA.S_mo_454369.main)
-- Credit: @illya-naumov (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
With `q = exp (-π)` the claim is `θ₄(q) = θ₂(q)` together with `θ₂(q) ≠ 0`, that is
`∑ (-1)^n exp (-π n²) = ∑ exp (-π (n + 1/2)²)` over the integers.

This is Jacobi's transformation at `τ = i`. It is the Poisson summation formula for a Gaussian,
`∑ exp (-π a n² + 2 π b n) = a^(-1/2) ∑ exp (-π (n + i b)² / a)`, at `a = 1` and `b = i / 2`:
the left side has the terms `exp (π i n) exp (-π n²) = (-1)^n exp (-π n²)`, the right side the
terms `exp (-π (n - 1/2)²)`, and replacing `n` by `-n` turns these into `exp (-π (n + 1/2)²)`.

The common value is positive, because the half-shifted Gaussian series is summable (its terms
are `exp (-π/4)` times the norms of the terms of the Jacobi theta series at `z = i/2`, `τ = i`)
and has positive terms. So the ratio is `1`.
-/

namespace OMA.P_mo_454369

open Real

/-- The alternating Gaussian sum equals the half-shifted Gaussian sum (Poisson summation). -/
theorem tsum_alternating_eq :
    (∑' n : ℤ, (-1 : ℝ) ^ n * Real.exp (-π * (n : ℝ) ^ 2)) =
      ∑' n : ℤ, Real.exp (-π * ((n : ℝ) + 1 / 2) ^ 2) := by
  have h := Complex.tsum_exp_neg_quadratic (a := 1) (by simp) (Complex.I / 2)
  rw [Complex.one_cpow, div_one, one_mul] at h
  have hL : ∀ n : ℤ, (((-1 : ℝ) ^ n * Real.exp (-π * (n : ℝ) ^ 2) : ℝ) : ℂ) =
      Complex.exp (-π * 1 * (n : ℂ) ^ 2 + 2 * π * (Complex.I / 2) * n) := by
    intro n
    have h1 : (-(π : ℂ) * 1 * (n : ℂ) ^ 2 + 2 * π * (Complex.I / 2) * n) =
        (n : ℂ) * (π * Complex.I) + -(π : ℂ) * (n : ℂ) ^ 2 := by ring
    rw [h1, Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I]
    push_cast
    ring
  have hR : ∀ n : ℤ, Complex.exp (-π / 1 * ((n : ℂ) + Complex.I * (Complex.I / 2)) ^ 2) =
      ((Real.exp (-π * (((-n : ℤ) : ℝ) + 1 / 2) ^ 2) : ℝ) : ℂ) := by
    intro n
    have e : Complex.I * (Complex.I / 2) = -(1 / 2) := by
      rw [← mul_div_assoc, Complex.I_mul_I]
      ring
    rw [e, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  apply Complex.ofReal_injective
  rw [Complex.ofReal_tsum, Complex.ofReal_tsum]
  calc ∑' n : ℤ, (((-1 : ℝ) ^ n * Real.exp (-π * (n : ℝ) ^ 2) : ℝ) : ℂ)
      = ∑' n : ℤ, Complex.exp (-π * 1 * (n : ℂ) ^ 2 + 2 * π * (Complex.I / 2) * n) :=
        tsum_congr hL
    _ = ∑' n : ℤ, Complex.exp (-π / 1 * ((n : ℂ) + Complex.I * (Complex.I / 2)) ^ 2) := h
    _ = ∑' n : ℤ, ((Real.exp (-π * (((-n : ℤ) : ℝ) + 1 / 2) ^ 2) : ℝ) : ℂ) := tsum_congr hR
    _ = ∑' n : ℤ, ((Real.exp (-π * ((n : ℝ) + 1 / 2) ^ 2) : ℝ) : ℂ) :=
        (Equiv.neg ℤ).tsum_eq fun n : ℤ => ((Real.exp (-π * ((n : ℝ) + 1 / 2) ^ 2) : ℝ) : ℂ)

/-- The half-shifted Gaussian series over the integers is summable. -/
theorem summable_shifted : Summable fun n : ℤ => Real.exp (-π * ((n : ℝ) + 1 / 2) ^ 2) := by
  have h1 : Summable fun n : ℤ => jacobiTheta₂_term n (Complex.I / 2) Complex.I :=
    (summable_jacobiTheta₂_term_iff _ _).mpr (by simp)
  have h2 : Summable fun n : ℤ => ‖jacobiTheta₂_term n (Complex.I / 2) Complex.I‖ :=
    summable_norm_iff.mpr h1
  have h3 : ∀ n : ℤ, ‖jacobiTheta₂_term n (Complex.I / 2) Complex.I‖ =
      Real.exp (π / 4) * Real.exp (-π * ((n : ℝ) + 1 / 2) ^ 2) := by
    intro n
    have e1 : Complex.I.im = 1 := Complex.I_im
    have e2 : (Complex.I / 2).im = 1 / 2 := by simp
    rw [norm_jacobiTheta₂_term, ← Real.exp_add, e1, e2]
    congr 1
    ring
  simp_rw [h3] at h2
  exact (summable_mul_left_iff (Real.exp_pos _).ne').mp h2

/-- `θ₄` at `exp (-π √1)` as a Gaussian series. -/
theorem theta4_eq : OMA.S_mo_454369.theta4 (Real.exp (-π * Real.sqrt 1)) =
    ∑' n : ℤ, (-1 : ℝ) ^ n * Real.exp (-π * (n : ℝ) ^ 2) := by
  unfold OMA.S_mo_454369.theta4
  refine tsum_congr fun n => ?_
  rw [Real.sqrt_one, mul_one, ← Real.exp_mul]

/-- `θ₂` at `exp (-π √1)` as a Gaussian series. -/
theorem theta2_eq : OMA.S_mo_454369.theta2 (Real.exp (-π * Real.sqrt 1)) =
    ∑' n : ℤ, Real.exp (-π * ((n : ℝ) + 1 / 2) ^ 2) := by
  unfold OMA.S_mo_454369.theta2
  refine tsum_congr fun n => ?_
  rw [Real.sqrt_one, mul_one, ← Real.exp_mul]

end OMA.P_mo_454369

theorem OMA.solution : type_of% @OMA.S_mo_454369.main := by
  have hpos : 0 < ∑' n : ℤ, Real.exp (-Real.pi * ((n : ℝ) + 1 / 2) ^ 2) :=
    OMA.P_mo_454369.summable_shifted.tsum_pos (fun n => (Real.exp_pos _).le) 0 (Real.exp_pos _)
  show OMA.S_mo_454369.theta4 (Real.exp (-Real.pi * Real.sqrt 1)) /
      OMA.S_mo_454369.theta2 (Real.exp (-Real.pi * Real.sqrt 1)) - 1 = 0
  rw [OMA.P_mo_454369.theta4_eq, OMA.P_mo_454369.theta2_eq, OMA.P_mo_454369.tsum_alternating_eq,
    div_self hpos.ne', sub_self]
