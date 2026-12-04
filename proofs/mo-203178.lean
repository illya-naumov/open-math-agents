import OMAStatements.S_mo_203178

-- Problem: Sobolev trace of $H^1(\mathcal{M} \times I)$ functions
-- Upstream: formal-conjectures statements/mo-203178.lean:0 (declaration OMA.S_mo_203178.main)
-- Credit: @illya-naumov (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
The constant `K = 5` works, frequency by frequency.

* Trace bound. For a `C¹` function `u` and `0 ≤ s ≤ 1`, the function `(t - s) * u t ^ 2` has
  derivative `u ^ 2 + (t - s) * 2 * u * u'`, so
  `(1 - s) * u 1 ^ 2 + s * u 0 ^ 2 = ∫ (u ^ 2 + (t - s) * 2 * u * u')`. Since `|t - s| ≤ 1` and
  `1 ≤ a`, the integrand times `a` is at most `2 * (u' ^ 2 + (a * u) ^ 2)`. Taking `s = 1` and
  `s = 0` gives `a * u 0 ^ 2 ≤ 2 * bulk` and `a * u 1 ^ 2 ≤ 2 * bulk`, so `ends ≤ 4 * bulk`.
* Extension. `u t = x * (1 - t) * exp (-a t) + y * t * exp (-a (1 - t))` is smooth, has
  `u 0 = x` and `u 1 = y`, and on `[0, 1]` satisfies
  `u' ^ 2 + (a * u) ^ 2 ≤ 10 * a ^ 2 * (x ^ 2 * exp (-2 a t) + y ^ 2 * exp (-2 a (1 - t)))`.
  The right side is the derivative of `5 * a * (-x ^ 2 * exp (-2 a t) + y ^ 2 * exp (-2 a (1 - t)))`,
  whose increment over `[0, 1]` is `5 * a * (x ^ 2 + y ^ 2) * (1 - exp (-2 a))`. So
  `bulk ≤ 5 * ends`.
-/

namespace OMA.P_mo_203178

open MeasureTheory OMA.S_mo_203178

/-- Weighted trace bound: `a * ((1 - s) * u 1 ^ 2 + s * u 0 ^ 2) ≤ 2 * bulk a u`. -/
theorem trace_bound {a : ℝ} (ha : 1 ≤ a) {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    a * ((1 - s) * u 1 ^ 2 + s * u 0 ^ 2) ≤ 2 * bulk a u := by
  have hd : ∀ t, HasDerivAt u (deriv u t) t := fun t =>
    (hu.differentiable one_ne_zero t).hasDerivAt
  have hcu : Continuous u := hu.continuous
  have hcd : Continuous (deriv u) := hu.continuous_deriv_one
  have hψ : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t => (t - s) * (u t * u t))
      (1 * (u t * u t) + (t - s) * (deriv u t * u t + u t * deriv u t)) t := fun t _ =>
    ((hasDerivAt_id t).sub_const s).mul ((hd t).mul (hd t))
  have hc1 : Continuous fun t =>
      1 * (u t * u t) + (t - s) * (deriv u t * u t + u t * deriv u t) := by fun_prop
  have hc2 : Continuous fun t => deriv u t ^ 2 + (a * u t) ^ 2 := by fun_prop
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hψ (hc1.intervalIntegrable 0 1)
  have hmono : (∫ t in (0 : ℝ)..1,
      a * (1 * (u t * u t) + (t - s) * (deriv u t * u t + u t * deriv u t))) ≤
      ∫ t in (0 : ℝ)..1, 2 * (deriv u t ^ 2 + (a * u t) ^ 2) := by
    apply intervalIntegral.integral_mono_on zero_le_one
    · exact (continuous_const.mul hc1).intervalIntegrable 0 1
    · exact (continuous_const.mul hc2).intervalIntegrable 0 1
    · intro t ht
      have h0 : 0 ≤ t := ht.1
      have h1 : t ≤ 1 := ht.2
      have e1 : 0 ≤ (1 - (t - s) ^ 2) * deriv u t ^ 2 :=
        mul_nonneg (by nlinarith) (sq_nonneg _)
      have e2 : 0 ≤ a * (a - 1) * u t ^ 2 :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)
      have e3 := sq_nonneg (a * u t - (t - s) * deriv u t)
      nlinarith [e1, e2, e3, sq_nonneg (deriv u t)]
  have eL : (∫ t in (0 : ℝ)..1,
      a * (1 * (u t * u t) + (t - s) * (deriv u t * u t + u t * deriv u t))) =
      a * ((1 - s) * (u 1 * u 1) - (0 - s) * (u 0 * u 0)) := by
    rw [intervalIntegral.integral_const_mul, hFTC]
  have eR : (∫ t in (0 : ℝ)..1, 2 * (deriv u t ^ 2 + (a * u t) ^ 2)) = 2 * bulk a u := by
    rw [intervalIntegral.integral_const_mul]
    rfl
  rw [eL, eR] at hmono
  have e : a * ((1 - s) * u 1 ^ 2 + s * u 0 ^ 2) =
      a * ((1 - s) * (u 1 * u 1) - (0 - s) * (u 0 * u 0)) := by ring
  rw [e]
  exact hmono

/-- The extension of the end values `x`, `y` with a boundary layer of width `1 / a`. -/
noncomputable def ext (a x y : ℝ) : ℝ → ℝ := fun t =>
  x * ((1 - t) * Real.exp (-(a * t))) + y * (t * Real.exp (-(a * (1 - t))))

theorem ext_zero (a x y : ℝ) : ext a x y 0 = x := by simp [ext]

theorem ext_one (a x y : ℝ) : ext a x y 1 = y := by simp [ext]

theorem ext_contDiff (a x y : ℝ) : ContDiff ℝ 1 (ext a x y) := by
  unfold ext
  fun_prop

theorem ext_hasDerivAt (a x y t : ℝ) : HasDerivAt (ext a x y)
    (x * (-Real.exp (-(a * t)) - a * (1 - t) * Real.exp (-(a * t))) +
      y * (Real.exp (-(a * (1 - t))) + a * t * Real.exp (-(a * (1 - t))))) t := by
  have hE : HasDerivAt (fun t : ℝ => Real.exp (-(a * t)))
      (Real.exp (-(a * t)) * -(a * 1)) t :=
    (((hasDerivAt_id t).const_mul a).neg).exp
  have hF : HasDerivAt (fun t : ℝ => Real.exp (-(a * (1 - t))))
      (Real.exp (-(a * (1 - t))) * -(a * -1)) t :=
    ((((hasDerivAt_id t).const_sub 1).const_mul a).neg).exp
  have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) t := (hasDerivAt_id t).const_sub 1
  have h2 : HasDerivAt (fun t : ℝ => t) 1 t := hasDerivAt_id t
  have h := ((h1.mul hE).const_mul x).add ((h2.mul hF).const_mul y)
  exact h.congr_deriv (by ring)

/-- Pointwise bound for the energy density of the extension on `[0, 1]`. -/
theorem ext_density_le {a : ℝ} (ha : 1 ≤ a) (x y : ℝ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    deriv (ext a x y) t ^ 2 + (a * ext a x y t) ^ 2 ≤
      10 * a ^ 2 * (x ^ 2 * Real.exp (-(2 * a * t)) + y ^ 2 * Real.exp (-(2 * a * (1 - t)))) := by
  rw [(ext_hasDerivAt a x y t).deriv]
  have hE2 : Real.exp (-(2 * a * t)) = Real.exp (-(a * t)) ^ 2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have hF2 : Real.exp (-(2 * a * (1 - t))) = Real.exp (-(a * (1 - t))) ^ 2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [hE2, hF2]
  show (x * (-Real.exp (-(a * t)) - a * (1 - t) * Real.exp (-(a * t))) +
      y * (Real.exp (-(a * (1 - t))) + a * t * Real.exp (-(a * (1 - t))))) ^ 2 +
      (a * (x * ((1 - t) * Real.exp (-(a * t))) + y * (t * Real.exp (-(a * (1 - t)))))) ^ 2 ≤
    10 * a ^ 2 * (x ^ 2 * Real.exp (-(a * t)) ^ 2 + y ^ 2 * Real.exp (-(a * (1 - t))) ^ 2)
  generalize Real.exp (-(a * t)) = E
  generalize Real.exp (-(a * (1 - t))) = F
  have hs0 : 0 ≤ 1 - t := by linarith
  have hs1 : 1 - t ≤ 1 := by linarith
  have ha0 : 0 ≤ a := by linarith
  -- with p = x * E and q = y * F
  have hA : (1 + a * (1 - t)) ^ 2 ≤ 4 * a ^ 2 := by
    have hlo : 0 ≤ 1 + a * (1 - t) := by nlinarith [mul_nonneg ha0 hs0]
    have hhi : 1 + a * (1 - t) ≤ 2 * a := by nlinarith [mul_nonneg ha0 h0]
    nlinarith [mul_le_mul hhi hhi hlo (by linarith : (0 : ℝ) ≤ 2 * a)]
  have hB : (1 + a * t) ^ 2 ≤ 4 * a ^ 2 := by
    have hlo : 0 ≤ 1 + a * t := by nlinarith [mul_nonneg ha0 h0]
    have hhi : 1 + a * t ≤ 2 * a := by nlinarith [mul_nonneg ha0 hs0]
    nlinarith [mul_le_mul hhi hhi hlo (by linarith : (0 : ℝ) ≤ 2 * a)]
  have hC : (1 - t) ^ 2 ≤ 1 := by nlinarith
  have hD : t ^ 2 ≤ 1 := by nlinarith
  have k1 : (x * E) ^ 2 * (1 + a * (1 - t)) ^ 2 ≤ (x * E) ^ 2 * (4 * a ^ 2) :=
    mul_le_mul_of_nonneg_left hA (sq_nonneg _)
  have k2 : (y * F) ^ 2 * (1 + a * t) ^ 2 ≤ (y * F) ^ 2 * (4 * a ^ 2) :=
    mul_le_mul_of_nonneg_left hB (sq_nonneg _)
  have k3 : (a * (x * E)) ^ 2 * (1 - t) ^ 2 ≤ (a * (x * E)) ^ 2 * 1 :=
    mul_le_mul_of_nonneg_left hC (sq_nonneg _)
  have k4 : (a * (y * F)) ^ 2 * t ^ 2 ≤ (a * (y * F)) ^ 2 * 1 :=
    mul_le_mul_of_nonneg_left hD (sq_nonneg _)
  have k5 := sq_nonneg (x * E * (1 + a * (1 - t)) + y * F * (1 + a * t))
  have k6 := sq_nonneg (a * (x * E) * (1 - t) - a * (y * F) * t)
  nlinarith [k1, k2, k3, k4, k5, k6]

/-- The extension has energy at most `5 * a * (x ^ 2 + y ^ 2)`. -/
theorem ext_bulk_le {a : ℝ} (ha : 1 ≤ a) (x y : ℝ) :
    bulk a (ext a x y) ≤ 5 * ends a x y := by
  have hcu : Continuous (ext a x y) := (ext_contDiff a x y).continuous
  have hcd : Continuous (deriv (ext a x y)) := (ext_contDiff a x y).continuous_deriv_one
  have hc1 : Continuous fun t => deriv (ext a x y) t ^ 2 + (a * ext a x y t) ^ 2 := by fun_prop
  have hc2 : Continuous fun t : ℝ => 10 * a ^ 2 *
      (x ^ 2 * Real.exp (-(2 * a * t)) + y ^ 2 * Real.exp (-(2 * a * (1 - t)))) := by fun_prop
  have hG : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt
      (fun t : ℝ => 5 * a * (-(x ^ 2 * Real.exp (-(2 * a * t))) +
        y ^ 2 * Real.exp (-(2 * a * (1 - t)))))
      (10 * a ^ 2 * (x ^ 2 * Real.exp (-(2 * a * t)) + y ^ 2 * Real.exp (-(2 * a * (1 - t))))) t := by
    intro t _
    have hE : HasDerivAt (fun t : ℝ => Real.exp (-(2 * a * t)))
        (Real.exp (-(2 * a * t)) * -(2 * a * 1)) t :=
      (((hasDerivAt_id t).const_mul (2 * a)).neg).exp
    have hF : HasDerivAt (fun t : ℝ => Real.exp (-(2 * a * (1 - t))))
        (Real.exp (-(2 * a * (1 - t))) * -(2 * a * -1)) t :=
      ((((hasDerivAt_id t).const_sub 1).const_mul (2 * a)).neg).exp
    have h := (((hE.const_mul (x ^ 2)).neg).add (hF.const_mul (y ^ 2))).const_mul (5 * a)
    exact h.congr_deriv (by ring)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hG (hc2.intervalIntegrable 0 1)
  have hmono : bulk a (ext a x y) ≤ ∫ t in (0 : ℝ)..1, 10 * a ^ 2 *
      (x ^ 2 * Real.exp (-(2 * a * t)) + y ^ 2 * Real.exp (-(2 * a * (1 - t)))) := by
    unfold bulk
    apply intervalIntegral.integral_mono_on zero_le_one
    · exact hc1.intervalIntegrable 0 1
    · exact hc2.intervalIntegrable 0 1
    · intro t ht
      exact ext_density_le ha x y ht.1 ht.2
  rw [hFTC] at hmono
  have hpos : 0 < Real.exp (-(2 * a)) := Real.exp_pos _
  have hx : 0 ≤ x ^ 2 := sq_nonneg x
  have hy : 0 ≤ y ^ 2 := sq_nonneg y
  have h10 : (1 : ℝ) - 1 = 0 := sub_self 1
  have h11 : (1 : ℝ) - 0 = 1 := sub_zero 1
  simp only [h10, h11, mul_zero, neg_zero, Real.exp_zero, mul_one] at hmono
  unfold ends
  have ha0 : 0 ≤ a := by linarith
  nlinarith [mul_nonneg ha0 (mul_nonneg hx hpos.le), mul_nonneg ha0 (mul_nonneg hy hpos.le)]

end OMA.P_mo_203178

open OMA.S_mo_203178 in
theorem OMA.solution : type_of% @OMA.S_mo_203178.main := by
  refine ⟨5, by norm_num, fun n a ha => ⟨fun u hu => ?_, fun x y => ?_⟩⟩
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 := OMA.P_mo_203178.trace_bound (ha j) (hu j) (s := 1) zero_le_one le_rfl
    have h0 := OMA.P_mo_203178.trace_bound (ha j) (hu j) (s := 0) le_rfl zero_le_one
    have hb : 0 ≤ bulk (a j) (u j) := by
      have : 0 ≤ a j * ((1 - 1) * u j 1 ^ 2 + 1 * u j 0 ^ 2) :=
        mul_nonneg (by linarith [ha j]) (by nlinarith [sq_nonneg (u j 0)])
      linarith
    show a j * (u j 0 ^ 2 + u j 1 ^ 2) ≤ 5 * bulk (a j) (u j)
    nlinarith
  · refine ⟨fun j => OMA.P_mo_203178.ext (a j) (x j) (y j), fun j =>
      ⟨OMA.P_mo_203178.ext_contDiff _ _ _, OMA.P_mo_203178.ext_zero _ _ _,
        OMA.P_mo_203178.ext_one _ _ _⟩, ?_⟩
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => OMA.P_mo_203178.ext_bulk_le (ha j) (x j) (y j)
