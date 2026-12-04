import OMAStatements.S_mo_150595

-- Problem: Fourier correlation bound for nested subsets of a cyclic group
-- Upstream: formal-conjectures statements/mo-150595.lean:0 (declaration OMA.S_mo_150595.main)
-- Credit: @illya-naumov (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Write `e j k = exp (-2 π i j k / N)` and `Â k = (∑ j ∈ A, e j k) / √N`.

* Orthogonality. `e j k * conj (e l k) = ω ^ k` with `ω = exp (2 π i (l - j) / N)`, an `N`-th root
  of unity that equals `1` only for `j = l`. So `∑ k, e j k * conj (e l k)` is `N` for `j = l`
  and `0` otherwise (geometric sum).
* Pairing. Hence `∑ k, Â k * conj (B̂ k) = |A ∩ B|`. For `A ⊆ B` this is `|A|`, and the triangle
  inequality gives `|A| ≤ ∑ k, ‖Â k‖ * ‖B̂ k‖ = corr`. With `B = A` it is Parseval:
  `∑ k, ‖Â k‖ ^ 2 = |A|`.
* Upper bound. `‖Â 0‖ = |A| / √N`. Split off the zero frequency and use Cauchy-Schwarz on the
  rest, where the squares sum to `a - a ^ 2 / N` and `b - b ^ 2 / N`.
* The last two claims are algebra: with `s = √(a b)` one has
  `(s - a b / N) ^ 2 - (a - a ^ 2 / N) * (b - b ^ 2 / N) = (a b / N) * (a + b - 2 s) ≥ 0`,
  with strict inequality when `0 < a < b`.
-/

namespace OMA.P_mo_150595

open OMA.S_mo_150595

/-- The exponential in the definition of `fourier`. -/
noncomputable def e (N : ℕ) (j k : Fin N) : ℂ :=
  Complex.exp (-(2 * Complex.ofReal Real.pi * Complex.I * (j.val : ℂ) * (k.val : ℂ) / (N : ℂ)))

theorem fourier_eq (N : ℕ) (A : Finset (Fin N)) (k : Fin N) :
    fourier N A k = (∑ j ∈ A, e N j k) / Complex.ofReal (Real.sqrt (N : ℝ)) := rfl

theorem e_mul_conj (N : ℕ) (j l k : Fin N) :
    e N j k * (starRingEnd ℂ) (e N l k) =
      Complex.exp (2 * Complex.ofReal Real.pi * Complex.I * ((l.val : ℂ) - (j.val : ℂ)) /
        (N : ℂ)) ^ k.val := by
  rw [← Complex.exp_nat_mul, e, e, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_neg, map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_natCast,
    map_ofNat]
  ring

/-- Orthogonality of the exponentials. -/
theorem orth (N : ℕ) (j l : Fin N) :
    ∑ k : Fin N, e N j k * (starRingEnd ℂ) (e N l k) = if j = l then (N : ℂ) else 0 := by
  simp only [e_mul_conj]
  rw [Fin.sum_univ_eq_sum_range (fun k => Complex.exp (2 * Complex.ofReal Real.pi * Complex.I *
    ((l.val : ℂ) - (j.val : ℂ)) / (N : ℂ)) ^ k) N]
  by_cases h : j = l
  · subst h
    simp
  · rw [if_neg h]
    have hNpos : 0 < N := lt_of_le_of_lt (Nat.zero_le _) j.isLt
    have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
    have hpi : 2 * Complex.ofReal Real.pi * Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hωN : Complex.exp (2 * Complex.ofReal Real.pi * Complex.I *
        ((l.val : ℂ) - (j.val : ℂ)) / (N : ℂ)) ^ N = 1 := by
      rw [← Complex.exp_nat_mul]
      have h1 : (N : ℂ) * (2 * Complex.ofReal Real.pi * Complex.I *
          ((l.val : ℂ) - (j.val : ℂ)) / (N : ℂ)) =
          (((l.val : ℤ) - (j.val : ℤ) : ℤ) : ℂ) * (2 * Complex.ofReal Real.pi * Complex.I) := by
        rw [mul_div_assoc', mul_div_cancel_left₀ _ hN0]
        push_cast
        ring
      rw [h1, Complex.exp_int_mul_two_pi_mul_I]
    have hω1 : Complex.exp (2 * Complex.ofReal Real.pi * Complex.I *
        ((l.val : ℂ) - (j.val : ℂ)) / (N : ℂ)) ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      have h1' : 2 * Complex.ofReal Real.pi * Complex.I * ((l.val : ℂ) - (j.val : ℂ)) =
          (n : ℂ) * (2 * Complex.ofReal Real.pi * Complex.I) * (N : ℂ) := by
        rw [← hn, div_mul_cancel₀ _ hN0]
      have h2 : ((l.val : ℂ) - (j.val : ℂ)) = (n : ℂ) * (N : ℂ) := by
        apply mul_left_cancel₀ hpi
        rw [h1']
        ring
      have h3 : ((l.val : ℤ) - (j.val : ℤ)) = n * (N : ℤ) := by exact_mod_cast h2
      have h4 : ((l.val : ℤ) - (j.val : ℤ)) = 0 := by
        apply Int.eq_zero_of_abs_lt_dvd (m := (N : ℤ))
        · exact ⟨n, by rw [h3]; ring⟩
        · have hj := j.isLt
          have hl := l.isLt
          rw [abs_lt]
          constructor <;> omega
      exact h (Fin.ext (by omega))
    rw [geom_sum_eq hω1, hωN, sub_self, zero_div]

/-- The pairing of two Fourier transforms counts the common points. -/
theorem pairing (N : ℕ) (A B : Finset (Fin N)) :
    ∑ k : Fin N, fourier N A k * (starRingEnd ℂ) (fourier N B k) = ((A ∩ B).card : ℂ) := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    have hA : A ∩ B = ∅ := Finset.eq_empty_of_isEmpty _
    rw [hA]
    simp
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hsq : Complex.ofReal (Real.sqrt (N : ℝ)) * Complex.ofReal (Real.sqrt (N : ℝ)) =
      (N : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg N), Complex.ofReal_natCast]
  have hterm : ∀ k : Fin N, fourier N A k * (starRingEnd ℂ) (fourier N B k) =
      (∑ j ∈ A, ∑ l ∈ B, e N j k * (starRingEnd ℂ) (e N l k)) * (N : ℂ)⁻¹ := by
    intro k
    rw [fourier_eq, fourier_eq, map_div₀, Complex.conj_ofReal, map_sum, div_mul_div_comm, hsq,
      Finset.sum_mul_sum, div_eq_mul_inv]
  calc ∑ k : Fin N, fourier N A k * (starRingEnd ℂ) (fourier N B k)
      = ∑ k : Fin N, (∑ j ∈ A, ∑ l ∈ B, e N j k * (starRingEnd ℂ) (e N l k)) * (N : ℂ)⁻¹ :=
        Finset.sum_congr rfl fun k _ => hterm k
    _ = (∑ j ∈ A, ∑ l ∈ B, ∑ k : Fin N, e N j k * (starRingEnd ℂ) (e N l k)) * (N : ℂ)⁻¹ := by
        rw [← Finset.sum_mul, Finset.sum_comm]
        congr 1
        exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = (∑ j ∈ A, ∑ l ∈ B, if j = l then (N : ℂ) else 0) * (N : ℂ)⁻¹ := by
        simp only [orth]
    _ = (∑ j ∈ A, if j ∈ B then (N : ℂ) else 0) * (N : ℂ)⁻¹ := by
        simp only [Finset.sum_ite_eq]
    _ = (∑ j ∈ A ∩ B, (N : ℂ)) * (N : ℂ)⁻¹ := by
        rw [Finset.sum_ite_mem]
    _ = ((A ∩ B).card : ℂ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_assoc, mul_inv_cancel₀ hN0, mul_one]

/-- The lower bound. -/
theorem card_le_corr (N : ℕ) (A B : Finset (Fin N)) (hAB : A ⊆ B) :
    (A.card : ℝ) ≤ corr N A B := by
  have h := pairing N A B
  rw [Finset.inter_eq_left.mpr hAB] at h
  have h1 : (A.card : ℝ) =
      ‖∑ k : Fin N, fourier N A k * (starRingEnd ℂ) (fourier N B k)‖ := by
    rw [h, Complex.norm_natCast]
  rw [h1]
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  unfold corr
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [norm_mul, norm_mul, Complex.norm_conj]

/-- Parseval. -/
theorem sum_norm_sq (N : ℕ) (A : Finset (Fin N)) :
    ∑ k : Fin N, ‖fourier N A k‖ ^ 2 = (A.card : ℝ) := by
  have h := pairing N A A
  rw [Finset.inter_self] at h
  have h2 : ((∑ k : Fin N, ‖fourier N A k‖ ^ 2 : ℝ) : ℂ) = ((A.card : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Complex.ofReal_natCast, ← h]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.mul_conj', Complex.ofReal_pow]
  exact Complex.ofReal_injective h2

/-- The zero frequency. -/
theorem norm_fourier_zero (N : ℕ) (hN : 0 < N) (A : Finset (Fin N)) :
    ‖fourier N A ⟨0, hN⟩‖ = (A.card : ℝ) / Real.sqrt (N : ℝ) := by
  have h1 : ∀ j : Fin N, e N j ⟨0, hN⟩ = 1 := by
    intro j
    simp [e]
  rw [fourier_eq, Finset.sum_congr rfl (fun j _ => h1 j), Finset.sum_const, nsmul_eq_mul, mul_one,
    norm_div, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

/-- The sum of squares away from the zero frequency. -/
theorem sum_erase_norm_sq (N : ℕ) (hN : 0 < N) (A : Finset (Fin N)) :
    ∑ k ∈ (Finset.univ : Finset (Fin N)).erase ⟨0, hN⟩, ‖fourier N A k‖ ^ 2 =
      (A.card : ℝ) - (A.card : ℝ) ^ 2 / (N : ℝ) := by
  have hNr : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have h := Finset.add_sum_erase (Finset.univ : Finset (Fin N))
    (fun k => ‖fourier N A k‖ ^ 2) (Finset.mem_univ (⟨0, hN⟩ : Fin N))
  beta_reduce at h
  rw [sum_norm_sq, norm_fourier_zero, div_pow, Real.sq_sqrt hNr] at h
  linarith

/-- The upper bound. -/
theorem corr_le_upper (N : ℕ) (hN : 0 < N) (A B : Finset (Fin N)) :
    corr N A B ≤ upper N (A.card : ℝ) (B.card : ℝ) := by
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hNr.le
  have hcorr : corr N A B = ∑ k : Fin N, ‖fourier N A k‖ * ‖fourier N B k‖ := by
    unfold corr
    exact Finset.sum_congr rfl fun k _ => norm_mul _ _
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin N))
    (fun k => ‖fourier N A k‖ * ‖fourier N B k‖) (Finset.mem_univ (⟨0, hN⟩ : Fin N))
  beta_reduce at hsplit
  have h00 : ‖fourier N A ⟨0, hN⟩‖ * ‖fourier N B ⟨0, hN⟩‖ =
      (A.card : ℝ) * (B.card : ℝ) / (N : ℝ) := by
    rw [norm_fourier_zero, norm_fourier_zero, div_mul_div_comm, hsq]
  have hCS := Real.sum_mul_le_sqrt_mul_sqrt ((Finset.univ : Finset (Fin N)).erase ⟨0, hN⟩)
    (fun k => ‖fourier N A k‖) (fun k => ‖fourier N B k‖)
  beta_reduce at hCS
  rw [sum_erase_norm_sq N hN A, sum_erase_norm_sq N hN B] at hCS
  have hnn : 0 ≤ (A.card : ℝ) - (A.card : ℝ) ^ 2 / (N : ℝ) := by
    rw [← sum_erase_norm_sq N hN A]
    exact Finset.sum_nonneg fun k _ => sq_nonneg _
  rw [hcorr, ← hsplit, h00]
  unfold upper
  rw [Real.sqrt_mul hnn]
  linarith

/-- The algebraic comparison with `√(a b)`. -/
theorem upper_le_sqrt {N a b : ℝ} (hN : 0 < N) (ha : 0 ≤ a) (hab : a ≤ b) (hbN : b ≤ N) :
    a * b / N + Real.sqrt ((a - a ^ 2 / N) * (b - b ^ 2 / N)) ≤ Real.sqrt (a * b) := by
  have hb : 0 ≤ b := ha.trans hab
  have hp2 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
  have hq2 : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb
  have hs2 : Real.sqrt (a * b) ^ 2 = a * b := Real.sq_sqrt (mul_nonneg ha hb)
  have hs0 : 0 ≤ Real.sqrt (a * b) := Real.sqrt_nonneg _
  have hspq : Real.sqrt (a * b) = Real.sqrt a * Real.sqrt b := Real.sqrt_mul ha b
  have h2s : 2 * Real.sqrt (a * b) ≤ a + b := by
    rw [hspq]
    nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt b)]
  have hc0 : 0 < N⁻¹ := inv_pos.mpr hN
  have hNc : N * N⁻¹ = 1 := mul_inv_cancel₀ hN.ne'
  have hsN : Real.sqrt (a * b) ≤ N := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨hN.le, ?_⟩
    rw [sq]
    exact mul_le_mul (hab.trans hbN) hbN hb hN.le
  have hsc : Real.sqrt (a * b) * N⁻¹ ≤ 1 := by
    rw [← hNc]
    exact mul_le_mul_of_nonneg_right hsN hc0.le
  have key : 0 ≤ N⁻¹ * (a * b) * (a + b - 2 * Real.sqrt (a * b)) :=
    mul_nonneg (mul_nonneg hc0.le (mul_nonneg ha hb)) (sub_nonneg.mpr h2s)
  have hy : 0 ≤ Real.sqrt (a * b) - a * b * N⁻¹ := by
    have h1 : a * b * N⁻¹ = Real.sqrt (a * b) * (Real.sqrt (a * b) * N⁻¹) := by
      rw [← mul_assoc, ← sq, hs2]
    rw [h1]
    nlinarith [mul_nonneg hs0 (sub_nonneg.mpr hsc)]
  have hle : Real.sqrt ((a - a ^ 2 * N⁻¹) * (b - b ^ 2 * N⁻¹)) ≤
      Real.sqrt (a * b) - a * b * N⁻¹ := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨hy, ?_⟩
    nlinarith [key, hs2]
  simp only [div_eq_mul_inv]
  linarith

/-- The strict comparison when `0 < a < b`. -/
theorem upper_lt_sqrt {N a b : ℝ} (hN : 0 < N) (ha : 0 < a) (hab : a < b) (hbN : b ≤ N) :
    a * b / N + Real.sqrt ((a - a ^ 2 / N) * (b - b ^ 2 / N)) < Real.sqrt (a * b) := by
  have hb : 0 < b := ha.trans hab
  have hp2 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  have hq2 : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb.le
  have hs2 : Real.sqrt (a * b) ^ 2 = a * b := Real.sq_sqrt (mul_nonneg ha.le hb.le)
  have hs0 : 0 < Real.sqrt (a * b) := Real.sqrt_pos.mpr (mul_pos ha hb)
  have hspq : Real.sqrt (a * b) = Real.sqrt a * Real.sqrt b := Real.sqrt_mul ha.le b
  have hpq : Real.sqrt a < Real.sqrt b := Real.sqrt_lt_sqrt ha.le hab
  have h2s : 2 * Real.sqrt (a * b) < a + b := by
    rw [hspq]
    nlinarith [pow_pos (sub_pos.mpr hpq) 2]
  have hc0 : 0 < N⁻¹ := inv_pos.mpr hN
  have hNc : N * N⁻¹ = 1 := mul_inv_cancel₀ hN.ne'
  have hsN : Real.sqrt (a * b) < N := by
    apply (Real.sqrt_lt' hN).mpr
    rw [sq]
    exact mul_lt_mul (lt_of_lt_of_le hab hbN) hbN hb hN.le
  have hsc : Real.sqrt (a * b) * N⁻¹ < 1 := by
    rw [← hNc]
    exact mul_lt_mul_of_pos_right hsN hc0
  have key : 0 < N⁻¹ * (a * b) * (a + b - 2 * Real.sqrt (a * b)) :=
    mul_pos (mul_pos hc0 (mul_pos ha hb)) (sub_pos.mpr h2s)
  have hy : 0 < Real.sqrt (a * b) - a * b * N⁻¹ := by
    have h1 : a * b * N⁻¹ = Real.sqrt (a * b) * (Real.sqrt (a * b) * N⁻¹) := by
      rw [← mul_assoc, ← sq, hs2]
    rw [h1]
    nlinarith [mul_pos hs0 (sub_pos.mpr hsc)]
  have hlt : Real.sqrt ((a - a ^ 2 * N⁻¹) * (b - b ^ 2 * N⁻¹)) <
      Real.sqrt (a * b) - a * b * N⁻¹ := by
    apply (Real.sqrt_lt' hy).mpr
    nlinarith [key, hs2]
  simp only [div_eq_mul_inv]
  linarith

end OMA.P_mo_150595

theorem OMA.solution : type_of% @OMA.S_mo_150595.main := by
  intro N A B hN hAB
  have hsub : A ⊆ B := fun j hj => hAB j hj
  have ha : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg _
  have hab : (A.card : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
  have hbN : (B.card : ℝ) ≤ (N : ℝ) := by
    have h := Finset.card_le_univ B
    rw [Fintype.card_fin] at h
    exact_mod_cast h
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  refine ⟨OMA.P_mo_150595.card_le_corr N A B hsub, OMA.P_mo_150595.corr_le_upper N hN A B,
    OMA.P_mo_150595.upper_le_sqrt hNr ha hab hbN, ?_⟩
  intro h0 hlt
  exact OMA.P_mo_150595.upper_lt_sqrt hNr (by exact_mod_cast h0) (by exact_mod_cast hlt) hbN
