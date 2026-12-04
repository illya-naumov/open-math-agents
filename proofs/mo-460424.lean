import OMAStatements.S_mo_460424

-- Problem: Simultaneous computation of the three Weber modular functions
-- Upstream: formal-conjectures statements/mo-460424.lean:0 (declaration OMA.S_mo_460424.main)
-- Credit: @illya-naumov (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Write `Q = exp (π i τ)` and `P x = ∏ (1 - x ^ (n + 1))` for `‖x‖ < 1`. Then
`η(τ) = q₂₄(τ) P(Q²)`, `η(τ/2) = q₂₄(τ/2) P(Q)`, `η(2τ) = q₂₄(2τ) P(Q⁴)` and
`η((τ+1)/2) = q₂₄((τ+1)/2) P(-Q)`, where `q₂₄(z) = exp (2 π i z / 24)`.

* The exponential prefactors multiply to `q₂₄(τ) ^ 3` (the factor `exp (-π i / 24)` cancels the
  shift by `1/2`).
* Splitting a product into even and odd indices gives `P x = O x * P (x²)` with
  `O x = ∏ (1 - x ^ (2 k + 1))`, and `P (-x) = E x * P (x²)` with `E x = ∏ (1 + x ^ (2 k + 1))`.
  Since `E x * O x = O (x²)` and `P (x²) = O (x²) * P (x⁴)`,
  `P (-x) * P x * P (x⁴) = P (x²) ^ 3`.

So `f f₁ f₂ = √2 * η((τ+1)/2) η(τ/2) η(2τ) exp (-π i / 24) / η(τ) ^ 3 = √2`.
-/

namespace OMA.P_mo_460424

/-- `P x = ∏ (1 - x ^ (n + 1))`. -/
noncomputable def P (x : ℂ) : ℂ := ∏' n : ℕ, (1 - x ^ (n + 1))

theorem eta_eq (z : ℂ) : ModularForm.eta z =
    Function.Periodic.qParam 24 z * P (Complex.exp (2 * Real.pi * Complex.I * z)) := by
  unfold ModularForm.eta P
  congr 1
  refine tprod_congr fun n => ?_
  rw [ModularForm.eta_q_eq_pow]

theorem summable_odd {x : ℂ} (hx : ‖x‖ < 1) : Summable fun k : ℕ => ‖x‖ ^ (2 * k + 1) := by
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    (summable_geometric_of_lt_one (norm_nonneg x) hx)
  exact pow_le_pow_of_le_one (norm_nonneg x) hx.le (by omega)

theorem multipliable_one_add_odd {x : ℂ} (hx : ‖x‖ < 1) :
    Multipliable fun k : ℕ => 1 + x ^ (2 * k + 1) :=
  multipliable_one_add_of_summable (f := fun k : ℕ => x ^ (2 * k + 1))
    (by simpa using summable_odd hx)

theorem multipliable_one_sub_odd {x : ℂ} (hx : ‖x‖ < 1) :
    Multipliable fun k : ℕ => 1 - x ^ (2 * k + 1) := by
  have h := multipliable_one_add_of_summable (f := fun k : ℕ => -x ^ (2 * k + 1))
    (by simpa using summable_odd hx)
  have e : (fun k : ℕ => 1 - x ^ (2 * k + 1)) = fun k : ℕ => 1 + -x ^ (2 * k + 1) := by
    funext k
    ring
  rw [e]
  exact h

/-- Splitting into odd and even exponents. -/
theorem P_split {x : ℂ} (hx : ‖x‖ < 1) :
    P x = (∏' k : ℕ, (1 - x ^ (2 * k + 1))) * P (x ^ 2) := by
  have hx2 : ‖x ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg x) hx two_ne_zero
  have e : (fun k : ℕ => 1 - x ^ (2 * k + 1 + 1)) = fun k : ℕ => 1 - (x ^ 2) ^ (k + 1) := by
    funext k
    rw [← pow_mul]
    congr 2 <;> ring
  have ho : Multipliable fun k : ℕ => 1 - x ^ (2 * k + 1 + 1) := by
    rw [e]
    exact ModularForm.multipliable_one_sub_pow hx2
  have h := tprod_even_mul_odd (f := fun n : ℕ => 1 - x ^ (n + 1))
    (multipliable_one_sub_odd hx) ho
  unfold P
  rw [← h, e]

/-- The same splitting for `-x`. -/
theorem P_neg_split {x : ℂ} (hx : ‖x‖ < 1) :
    P (-x) = (∏' k : ℕ, (1 + x ^ (2 * k + 1))) * P (x ^ 2) := by
  have h := P_split (x := -x) (by rwa [norm_neg])
  rw [neg_sq] at h
  rw [h]
  congr 1
  refine tprod_congr fun k => ?_
  rw [(odd_two_mul_add_one k).neg_pow]
  ring

/-- The product identity behind `f f₁ f₂ = √2`. -/
theorem P_identity {x : ℂ} (hx : ‖x‖ < 1) :
    P (-x) * P x * P (x ^ 4) = P (x ^ 2) ^ 3 := by
  have hx2 : ‖x ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg x) hx two_ne_zero
  have hEO : (∏' k : ℕ, (1 + x ^ (2 * k + 1))) * (∏' k : ℕ, (1 - x ^ (2 * k + 1))) =
      ∏' k : ℕ, (1 - (x ^ 2) ^ (2 * k + 1)) := by
    rw [← Multipliable.tprod_mul (multipliable_one_add_odd hx) (multipliable_one_sub_odd hx)]
    exact tprod_congr fun k => by ring
  have hP2 : P (x ^ 2) = (∏' k : ℕ, (1 - (x ^ 2) ^ (2 * k + 1))) * P (x ^ 4) := by
    have h := P_split hx2
    have e : (x ^ 2) ^ 2 = x ^ 4 := by ring
    rw [e] at h
    exact h
  rw [P_neg_split hx, P_split hx]
  calc (∏' k : ℕ, (1 + x ^ (2 * k + 1))) * P (x ^ 2) *
        ((∏' k : ℕ, (1 - x ^ (2 * k + 1))) * P (x ^ 2)) * P (x ^ 4)
      = P (x ^ 2) ^ 2 * (((∏' k : ℕ, (1 + x ^ (2 * k + 1))) *
          (∏' k : ℕ, (1 - x ^ (2 * k + 1)))) * P (x ^ 4)) := by ring
    _ = P (x ^ 2) ^ 2 * P (x ^ 2) := by rw [hEO, ← hP2]
    _ = P (x ^ 2) ^ 3 := by ring

/-- The final algebra, with all the analytic quantities abstracted. -/
theorem algebra {c0 a1 a2 a3 a Pm Pq P4 P2 s : ℂ} (hpre : c0 * a1 * a2 * a3 = a ^ 3)
    (hprod : Pm * Pq * P4 = P2 ^ 3) (ha : a ≠ 0) (hP : P2 ≠ 0) :
    c0 * (a1 * Pm) / (a * P2) * (a2 * Pq / (a * P2)) * (s * (a3 * P4) / (a * P2)) = s := by
  field_simp
  linear_combination (s * Pm * Pq * P4) * hpre + (s * a ^ 3) * hprod

end OMA.P_mo_460424

theorem OMA.solution : type_of% @OMA.S_mo_460424.main := by
  intro τ hτ
  have hQ : ‖Complex.exp (Real.pi * Complex.I * τ)‖ < 1 := by
    rw [Complex.norm_exp]
    have hre : (Real.pi * Complex.I * τ).re = -(Real.pi * τ.im) := by simp
    rw [hre, Real.exp_lt_one_iff]
    have := mul_pos Real.pi_pos hτ
    linarith
  have hQ2 : Complex.exp (2 * Real.pi * Complex.I * τ) =
      Complex.exp (Real.pi * Complex.I * τ) ^ 2 := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hQ1 : Complex.exp (2 * Real.pi * Complex.I * (τ / 2)) =
      Complex.exp (Real.pi * Complex.I * τ) := by
    congr 1
    ring
  have hQ4 : Complex.exp (2 * Real.pi * Complex.I * (2 * τ)) =
      Complex.exp (Real.pi * Complex.I * τ) ^ 4 := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hQm : Complex.exp (2 * Real.pi * Complex.I * ((τ + 1) / 2)) =
      -Complex.exp (Real.pi * Complex.I * τ) := by
    have e : 2 * Real.pi * Complex.I * ((τ + 1) / 2) =
        Real.pi * Complex.I * τ + Real.pi * Complex.I := by ring
    rw [e, Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  have hpre : Complex.exp (-(Real.pi * Complex.I) / 24) *
      Function.Periodic.qParam 24 ((τ + 1) / 2) * Function.Periodic.qParam 24 (τ / 2) *
        Function.Periodic.qParam 24 (2 * τ) = Function.Periodic.qParam 24 τ ^ 3 := by
    unfold Function.Periodic.qParam
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hprod := OMA.P_mo_460424.P_identity hQ
  have hη : ModularForm.eta τ ≠ 0 := ModularForm.eta_ne_zero hτ
  have hη' := hη
  rw [OMA.P_mo_460424.eta_eq, hQ2] at hη'
  have ha : Function.Periodic.qParam 24 τ ≠ 0 := left_ne_zero_of_mul hη'
  have hP : OMA.P_mo_460424.P (Complex.exp (Real.pi * Complex.I * τ) ^ 2) ≠ 0 :=
    right_ne_zero_of_mul hη'
  unfold OMA.S_mo_460424.weberF OMA.S_mo_460424.weberF1 OMA.S_mo_460424.weberF2
  rw [OMA.P_mo_460424.eta_eq ((τ + 1) / 2), OMA.P_mo_460424.eta_eq (τ / 2),
    OMA.P_mo_460424.eta_eq (2 * τ), OMA.P_mo_460424.eta_eq τ, hQm, hQ1, hQ4, hQ2]
  exact OMA.P_mo_460424.algebra hpre hprod ha hP
