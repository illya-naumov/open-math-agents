import OMAStatements.S_mo_361945

-- Problem: On convergence of series of $x^{\tan(n!)-n!}$
-- Upstream: formal-conjectures statements/mo-361945.lean:0 (declaration OMA.S_mo_361945.main)
-- Credit: @illya-naumov (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Write `e n = tan (n!) - n!`.

* Key fact: if `n` is odd and `e n ≥ 1`, then `e (n + 1) < 0`. Indeed `tan (n!) ≥ n! + 1 > 0`
  forces `n! = j π + π / 2 - δ` with `0 < δ < tan δ ≤ 1 / (n! + 1)`. Multiplying by the even
  number `n + 1` turns `π / 2` into a multiple of `π`, so `(n + 1)! = J π - (n + 1) δ` with
  `0 < (n + 1) δ ≤ 1 < π / 2`, and `tan ((n + 1)!) = - tan ((n + 1) δ) < 0`.
* `0 < x ≤ 1`: a convergent series has terms tending to `0`, so eventually `x ^ e n < x`, which
  for `x < 1` means `e n > 1` for all large `n`, against the key fact (and is absurd for
  `x = 1`).
* `1 < x ≤ y`: convergence at `x` makes `x ^ e n < 1`, so `e n < 0` eventually, and then
  `y ^ e n ≤ x ^ e n`.
* If `e n ≤ -n` eventually and `x > 1`, compare with the geometric series of ratio `1 / x`.
-/

namespace OMA.P_mo_361945

open OMA.S_mo_361945 Filter

theorem key {n : ℕ} (hodd : Odd n) (h1 : 1 ≤ exponent n) : exponent (n + 1) < 0 := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have hθ0 : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hT : (n.factorial : ℝ) + 1 ≤ Real.tan (n.factorial : ℝ) := by
    unfold exponent at h1
    linarith
  -- reduce `n!` modulo `π`
  have hfl := Int.floor_le ((n.factorial : ℝ) / Real.pi)
  have hfl' := Int.lt_floor_add_one ((n.factorial : ℝ) / Real.pi)
  have hcancel : (n.factorial : ℝ) / Real.pi * Real.pi = (n.factorial : ℝ) :=
    div_mul_cancel₀ _ hpi.ne'
  have hlo : ((⌊(n.factorial : ℝ) / Real.pi⌋ : ℤ) : ℝ) * Real.pi ≤ (n.factorial : ℝ) := by
    calc ((⌊(n.factorial : ℝ) / Real.pi⌋ : ℤ) : ℝ) * Real.pi
        ≤ (n.factorial : ℝ) / Real.pi * Real.pi := mul_le_mul_of_nonneg_right hfl hpi.le
      _ = (n.factorial : ℝ) := hcancel
  have hhi : (n.factorial : ℝ) <
      ((⌊(n.factorial : ℝ) / Real.pi⌋ : ℤ) : ℝ) * Real.pi + Real.pi := by
    have h2 : (n.factorial : ℝ) / Real.pi * Real.pi <
        (((⌊(n.factorial : ℝ) / Real.pi⌋ : ℤ) : ℝ) + 1) * Real.pi :=
      mul_lt_mul_of_pos_right hfl' hpi
    rw [hcancel] at h2
    have h3 : (((⌊(n.factorial : ℝ) / Real.pi⌋ : ℤ) : ℝ) + 1) * Real.pi =
        ((⌊(n.factorial : ℝ) / Real.pi⌋ : ℤ) : ℝ) * Real.pi + Real.pi := by ring
    linarith
  generalize (⌊(n.factorial : ℝ) / Real.pi⌋ : ℤ) = j at hlo hhi
  -- the remainder `r` and its tangent
  have htr : Real.tan ((n.factorial : ℝ) - (j : ℝ) * Real.pi) = Real.tan (n.factorial : ℝ) :=
    Real.tan_sub_int_mul_pi _ j
  generalize hr : (n.factorial : ℝ) - (j : ℝ) * Real.pi = r at htr
  have hr0 : 0 ≤ r := by rw [← hr]; linarith
  have hrpi : r < Real.pi := by rw [← hr]; linarith
  have hr_lt : r < Real.pi / 2 := by
    by_contra hge
    have hge' : Real.pi / 2 ≤ r := not_lt.mp hge
    rcases eq_or_lt_of_le hge' with heq | hgt
    · rw [← heq, Real.tan_pi_div_two] at htr
      linarith
    · have h4 : Real.tan (r - Real.pi) = Real.tan r := by
        have h := Real.tan_sub_int_mul_pi r 1
        simpa using h
      have h5 : Real.tan (r - Real.pi) < 0 :=
        Real.tan_neg_of_neg_of_pi_div_two_lt (by linarith) (by linarith)
      linarith
  have hr_pos : 0 < r := by
    rcases eq_or_lt_of_le hr0 with heq | hgt
    · rw [← heq, Real.tan_zero] at htr
      linarith
    · exact hgt
  -- `δ = π / 2 - r`
  have hδ0 : 0 < Real.pi / 2 - r := by linarith
  have hδ1 : Real.pi / 2 - r < Real.pi / 2 := by linarith
  have htδ : Real.tan (n.factorial : ℝ) = (Real.tan (Real.pi / 2 - r))⁻¹ := by
    rw [← htr, ← Real.tan_pi_div_two_sub (Real.pi / 2 - r)]
    congr 1
    ring
  have htδpos : 0 < Real.tan (Real.pi / 2 - r) := Real.tan_pos_of_pos_of_lt_pi_div_two hδ0 hδ1
  have hδlt : Real.pi / 2 - r < Real.tan (Real.pi / 2 - r) := Real.lt_tan hδ0 hδ1
  have h6 : (0 : ℝ) < (n.factorial : ℝ) + 1 := by linarith
  have htδle : Real.tan (Real.pi / 2 - r) ≤ ((n.factorial : ℝ) + 1)⁻¹ := by
    rw [htδ] at hT
    have h7 := inv_anti₀ h6 hT
    rwa [inv_inv] at h7
  -- the next factorial
  obtain ⟨m, hm⟩ := hodd
  have hn : (n : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast hm
  have hfact : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hangle : ((n : ℝ) + 1) * (n.factorial : ℝ) =
      ((((n : ℤ) + 1) * j + ((m : ℤ) + 1) : ℤ) : ℝ) * Real.pi -
        ((n : ℝ) + 1) * (Real.pi / 2 - r) := by
    push_cast
    rw [← hr, hn]
    ring
  have hn1 : (n : ℝ) + 1 ≤ (n.factorial : ℝ) + 1 := by
    have h := Nat.self_le_factorial n
    have h' : (n : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast h
    linarith
  have hnpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hsmall : ((n : ℝ) + 1) * (Real.pi / 2 - r) ≤ 1 := by
    calc ((n : ℝ) + 1) * (Real.pi / 2 - r)
        ≤ ((n : ℝ) + 1) * ((n.factorial : ℝ) + 1)⁻¹ :=
          mul_le_mul_of_nonneg_left (hδlt.le.trans htδle) hnpos.le
      _ ≤ ((n.factorial : ℝ) + 1) * ((n.factorial : ℝ) + 1)⁻¹ :=
          mul_le_mul_of_nonneg_right hn1 (inv_nonneg.mpr h6.le)
      _ = 1 := mul_inv_cancel₀ h6.ne'
  have hpos : 0 < Real.tan (((n : ℝ) + 1) * (Real.pi / 2 - r)) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (mul_pos hnpos hδ0) (by linarith)
  have htan : Real.tan ((n + 1).factorial : ℝ) =
      -Real.tan (((n : ℝ) + 1) * (Real.pi / 2 - r)) := by
    rw [hfact, hangle, Real.tan_int_mul_pi_sub]
  have hfpos : (0 : ℝ) < ((n + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (n + 1)
  unfold exponent
  rw [htan]
  linarith

/-- Divergence on `(0, 1]`. -/
theorem not_conv {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) : ¬ conv x := by
  intro hconv
  have htend : Tendsto (fun n : ℕ => x ^ exponent n) atTop (nhds 0) := hconv.tendsto_atTop_zero
  have hev : ∀ᶠ n : ℕ in atTop, x ^ exponent n < x := (tendsto_order.1 htend).2 x hx0
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  rcases eq_or_lt_of_le hx1 with h1 | h1
  · have h := hN N le_rfl
    rw [h1, Real.one_rpow] at h
    exact lt_irrefl _ h
  · have hgt : ∀ n, N ≤ n → 1 < exponent n := by
      intro n hn
      have h := hN n hn
      have h' : x ^ exponent n < x ^ (1 : ℝ) := by rwa [Real.rpow_one]
      exact (Real.rpow_lt_rpow_left_iff_of_base_lt_one hx0 h1).1 h'
    have hoddn : Odd (2 * N + 1) := ⟨N, rfl⟩
    have ha := hgt (2 * N + 1) (by omega)
    have hb := hgt (2 * N + 1 + 1) (by omega)
    have hc := key hoddn ha.le
    linarith

/-- The convergence set is upward closed above `1`. -/
theorem conv_mono {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) (hconv : conv x) : conv y := by
  have htend : Tendsto (fun n : ℕ => x ^ exponent n) atTop (nhds 0) := hconv.tendsto_atTop_zero
  have hev : ∀ᶠ n : ℕ in atTop, x ^ exponent n < 1 := (tendsto_order.1 htend).2 1 one_pos
  refine Summable.of_norm_bounded_eventually_nat hconv ?_
  filter_upwards [hev] with n hn
  have hneg : exponent n < 0 := by
    have h' : x ^ exponent n < x ^ (0 : ℝ) := by rwa [Real.rpow_zero]
    exact (Real.rpow_lt_rpow_left_iff hx).1 h'
  have hy0 : 0 < y := by linarith
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hy0.le _)]
  exact Real.rpow_le_rpow_of_nonpos (by linarith) hxy hneg.le

/-- Convergence above `1` when the exponents are eventually at most `-n`. -/
theorem conv_of_exponent_le (h : ∀ᶠ n : ℕ in atTop, exponent n ≤ -(n : ℝ)) {x : ℝ} (hx : 1 < x) :
    conv x := by
  have hx0 : 0 < x := by linarith
  have hgeo : Summable fun n : ℕ => (x⁻¹) ^ n :=
    summable_geometric_of_lt_one (inv_nonneg.mpr hx0.le) (inv_lt_one_of_one_lt₀ hx)
  refine Summable.of_norm_bounded_eventually_nat hgeo ?_
  filter_upwards [h] with n hn
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)]
  calc x ^ exponent n ≤ x ^ (-(n : ℝ)) := Real.rpow_le_rpow_of_exponent_le hx.le hn
    _ = (x⁻¹) ^ n := by rw [Real.rpow_neg hx0.le, Real.rpow_natCast, inv_pow]

end OMA.P_mo_361945

theorem OMA.solution : type_of% @OMA.S_mo_361945.main := by
  exact ⟨fun x hx0 hx1 => OMA.P_mo_361945.not_conv hx0 hx1,
    fun x y hx hxy hc => OMA.P_mo_361945.conv_mono hx hxy hc,
    fun h x hx => OMA.P_mo_361945.conv_of_exponent_le h hx⟩
