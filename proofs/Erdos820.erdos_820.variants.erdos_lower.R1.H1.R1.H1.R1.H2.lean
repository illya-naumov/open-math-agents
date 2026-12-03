import OMAReductions.R_Erdos820_erdos_820_variants_erdos_lower_R1_H1_R1_H1_R1

-- Step Erdos820.erdos_820.variants.erdos_lower.R1.H1.R1.H1.R1.H2: hypothesis H2 of reduction Erdos820.erdos_820.variants.erdos_lower.R1.H1.R1.H1.R1
-- Credit: @illya-naumov
-- H2 := ∀ᶠ y : ℕ in atTop, (y : ℝ) ≤ 2 * ∑ p ∈ Nat.primesLE y, Real.log p

theorem OMA.solution : OMA.R_Erdos820_erdos_820_variants_erdos_lower_R1_H1_R1_H1_R1.H2 := by
  rw [OMA.R_Erdos820_erdos_820_variants_erdos_lower_R1_H1_R1_H1_R1.H2]
  refine Filter.eventually_atTop.mpr ⟨6250000, fun y hy => ?_⟩
  rw [← Chebyshev.theta_eq_sum_primesLE_log y]
  have htheta := Chebyshev.theta_ge y
  have hy_ge : (6250000 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
  have hs : (2500 : ℝ) ≤ Real.sqrt (y : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2500)]
    exact Real.sqrt_le_sqrt (by linarith)
  set t : ℝ := Real.sqrt (Real.sqrt (y : ℝ))
  have ht_ge : (50 : ℝ) ≤ t := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 50)]
    exact Real.sqrt_le_sqrt (by linarith)
  have ht_pos : 0 < t := by linarith
  have ht2 : t ^ 2 = Real.sqrt (y : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have ht4 : t ^ 4 = (y : ℝ) := by
    calc
      t ^ 4 = (t ^ 2) ^ 2 := by ring
      _ = Real.sqrt (y : ℝ) ^ 2 := by rw [ht2]
      _ = (y : ℝ) := Real.sq_sqrt (Nat.cast_nonneg y)
  have hlog_y : Real.log (y : ℝ) ≤ 4 * t := by
    have hlog_t : Real.log t ≤ t := by
      linarith [Real.log_le_sub_one_of_pos ht_pos]
    calc
      Real.log (y : ℝ) = Real.log (t ^ 4) := by rw [ht4]
      _ = 4 * Real.log t := by rw [Real.log_pow]; norm_num
      _ ≤ 4 * t := by linarith
  have hlog_y1 : Real.log ((y : ℝ) + 1) ≤ 1 + 4 * t := by
    have hy1_pos : (0 : ℝ) < (y : ℝ) + 1 := by linarith
    have hy1_le : (y : ℝ) + 1 ≤ 2 * (y : ℝ) := by linarith
    have hlog2 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc
      Real.log ((y : ℝ) + 1) ≤ Real.log (2 * (y : ℝ)) := Real.log_le_log hy1_pos hy1_le
      _ = Real.log 2 + Real.log (y : ℝ) := Real.log_mul (by norm_num) (by linarith)
      _ ≤ 1 + 4 * t := by linarith
  have hlog2_gt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hsqrt_log : 2 * Real.sqrt (y : ℝ) * Real.log (y : ℝ) ≤ 8 * t ^ 3 := by
    have hsqrt_nonneg : 0 ≤ 2 * Real.sqrt (y : ℝ) := by positivity
    calc
      2 * Real.sqrt (y : ℝ) * Real.log (y : ℝ) ≤ 2 * Real.sqrt (y : ℝ) * (4 * t) :=
        mul_le_mul_of_nonneg_left hlog_y hsqrt_nonneg
      _ = 8 * t ^ 3 := by rw [← ht2]; ring
  have hpoly : 2 * (1 + 4 * t + 8 * t ^ 3) ≤ 0.38 * t ^ 4 := by
    have ht_sq : 2500 ≤ t ^ 2 := by nlinarith
    have ht_cu : 50 * t ^ 2 ≤ t ^ 3 := by nlinarith
    have ht_4 : 50 * t ^ 3 ≤ t ^ 4 := by nlinarith
    nlinarith
  nlinarith

