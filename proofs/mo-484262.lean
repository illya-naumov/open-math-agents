import OMAStatements.S_mo_484262

-- Problem: Stability of stochastic differential equations
-- Upstream: formal-conjectures statements/mo-484262.lean:0 (declaration OMA.S_mo_484262.main)
-- Credit: @illya-naumov (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
The statement is false. Take the drift `a = 1` on `[0, ∞)` and `a = 0` on `(-∞, 0)`.

* For `x ≥ 0` a solution stays `≥ 0`, so it is `x + t`.
* For `x < 0` a solution `u` is nondecreasing, and `a (u s) ≤ (u t - x) / (-x)` for `s ≤ t`
  (if `u s ≥ 0` then `u t - x ≥ -x`). On an interval `[t₀, t₀ - x/2]` starting at a time with
  `u t₀ = x` this gives `u t - x ≤ (u t - x) / 2`, so `u t = x`; by induction `u = x` everywhere.

So the equation is well posed and the flow is `Φ x t = x` for `x < 0`, `Φ x t = x + t` for `x ≥ 0`
(for `t ≥ 0`), which jumps at `x = 0`. The Dirac masses at `-1/(n+1)` converge weakly to the Dirac
mass at `0`, their images under `Φ · 1` are themselves, but the image of the limit is the Dirac
mass at `1`. Testing with `sin` gives `sin 1 = 0`, a contradiction.
-/

namespace OMA.P_mo_484262

open MeasureTheory Filter Topology

/-- The drift. -/
noncomputable def a (x : ℝ) : ℝ := if 0 ≤ x then 1 else 0

theorem a_meas : Measurable a :=
  Measurable.ite measurableSet_Ici measurable_const measurable_const

theorem a_nonneg (x : ℝ) : 0 ≤ a x := by
  unfold a
  split_ifs <;> norm_num

theorem a_le_one (x : ℝ) : a x ≤ 1 := by
  unfold a
  split_ifs <;> norm_num

theorem a_of_nonneg {x : ℝ} (h : 0 ≤ x) : a x = 1 := if_pos h

theorem a_of_neg {x : ℝ} (h : x < 0) : a x = 0 := if_neg (not_le.mpr h)

theorem intInt (u : ℝ → ℝ) (hu : Continuous u) (s t : ℝ) :
    IntervalIntegrable (fun r => a (u r)) volume s t := by
  refine IntervalIntegrable.mono_fun' (g := fun _ => (1 : ℝ)) intervalIntegrable_const
    (a_meas.comp hu.measurable).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun r => by
    show ‖a (u r)‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (a_nonneg _)]
    exact a_le_one _

theorem split (x : ℝ) (u : ℝ → ℝ) (hc : Continuous u)
    (hp : ∀ t ≥ 0, u t = x + ∫ s in (0 : ℝ)..t, a (u s)) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) : u t = u s + ∫ r in s..t, a (u r) := by
  have h := intervalIntegral.integral_add_adjacent_intervals (intInt u hc 0 s) (intInt u hc s t)
  rw [hp t (hs.trans hst), hp s hs, ← h]
  ring

theorem mono (x : ℝ) (u : ℝ → ℝ) (hc : Continuous u)
    (hp : ∀ t ≥ 0, u t = x + ∫ s in (0 : ℝ)..t, a (u s)) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) : u s ≤ u t := by
  have h1 := split x u hc hp hs hst
  have h2 := intervalIntegral.integral_nonneg (μ := volume) hst (fun r _ => a_nonneg (u r))
  linarith

theorem step (x : ℝ) (hx : x < 0) (u : ℝ → ℝ) (hc : Continuous u)
    (hp : ∀ t ≥ 0, u t = x + ∫ s in (0 : ℝ)..t, a (u s)) {t₀ t : ℝ} (h0 : 0 ≤ t₀)
    (ht₀ : u t₀ = x) (h1 : t₀ ≤ t) (h2 : t ≤ t₀ + -x / 2) : u t = x := by
  have hsplit := split x u hc hp h0 h1
  rw [ht₀] at hsplit
  have hnx : 0 < -x := by linarith
  have hw : 0 ≤ u t - x := by
    have h := mono x u hc hp h0 h1
    rw [ht₀] at h
    linarith
  have hb : ∀ r ∈ Set.Icc t₀ t, a (u r) ≤ (u t - x) / (-x) := by
    intro r hr
    by_cases hur : 0 ≤ u r
    · rw [a_of_nonneg hur, le_div_iff₀ hnx]
      have h := mono x u hc hp (h0.trans hr.1) hr.2
      linarith
    · rw [a_of_neg (not_le.mp hur)]
      exact div_nonneg hw hnx.le
  have hint : ∫ r in t₀..t, a (u r) ≤ ∫ _ in t₀..t, (u t - x) / (-x) :=
    intervalIntegral.integral_mono_on h1 (intInt u hc t₀ t) intervalIntegrable_const hb
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint
  have hfin : (t - t₀) * ((u t - x) / (-x)) ≤ (u t - x) / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ hnx (by norm_num : (0 : ℝ) < 2)]
    nlinarith [mul_nonneg hw (by linarith : (0 : ℝ) ≤ t₀ + -x / 2 - t)]
  linarith

theorem neg_const (x : ℝ) (hx : x < 0) (u : ℝ → ℝ) (hc : Continuous u)
    (hp : ∀ t ≥ 0, u t = x + ∫ s in (0 : ℝ)..t, a (u s)) :
    ∀ k : ℕ, ∀ t, 0 ≤ t → t ≤ k * (-x / 2) → u t = x := by
  intro k
  induction k with
  | zero =>
    intro t h0 h1
    have ht : t = 0 := by
      simp at h1
      linarith
    rw [ht, hp 0 le_rfl]
    simp
  | succ k ih =>
    intro t h0 h1
    by_cases hk : t ≤ k * (-x / 2)
    · exact ih t h0 hk
    · have hpos : 0 ≤ (k : ℝ) * (-x / 2) := mul_nonneg (Nat.cast_nonneg k) (by linarith)
      refine step x hx u hc hp hpos (ih _ hpos le_rfl) (le_of_lt (not_le.mp hk)) ?_
      push_cast at h1
      linarith

theorem neg_all (x : ℝ) (hx : x < 0) (u : ℝ → ℝ) (hc : Continuous u)
    (hp : ∀ t ≥ 0, u t = x + ∫ s in (0 : ℝ)..t, a (u s)) (t : ℝ) (ht : 0 ≤ t) : u t = x := by
  have hpos : 0 < -x / 2 := by linarith
  obtain ⟨k, hk⟩ := exists_nat_ge (t / (-x / 2))
  exact neg_const x hx u hc hp k t ht ((div_le_iff₀ hpos).mp hk)

theorem nonneg_sol (x : ℝ) (hx : 0 ≤ x) (u : ℝ → ℝ)
    (hp : ∀ t ≥ 0, u t = x + ∫ s in (0 : ℝ)..t, a (u s)) (t : ℝ) (ht : 0 ≤ t) :
    u t = x + t := by
  have hge : ∀ s, 0 ≤ s → 0 ≤ u s := by
    intro s hs
    rw [hp s hs]
    have h := intervalIntegral.integral_nonneg (μ := volume) hs (fun r _ => a_nonneg (u r))
    linarith
  have hI : ∫ s in (0 : ℝ)..t, a (u s) = ∫ _ in (0 : ℝ)..t, (1 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le ht] at hs
    exact a_of_nonneg (hge s hs.1)
  rw [hp t ht, hI, intervalIntegral.integral_const]
  simp

/-- The flow. -/
noncomputable def Phi (x t : ℝ) : ℝ := if x < 0 then x else x + max t 0

theorem Phi_neg {x : ℝ} (hx : x < 0) (t : ℝ) : Phi x t = x := if_pos hx

theorem Phi_nonneg {x : ℝ} (hx : 0 ≤ x) (t : ℝ) : Phi x t = x + max t 0 :=
  if_neg (not_lt.mpr hx)

theorem Phi_sol (x : ℝ) : Continuous (Phi x) ∧ (∀ t < 0, Phi x t = x) ∧
    ∀ t ≥ 0, Phi x t = x + ∫ s in (0 : ℝ)..t, a (Phi x s) := by
  by_cases hx : x < 0
  · have e : Phi x = fun _ => x := funext fun t => Phi_neg hx t
    refine ⟨?_, fun t _ => Phi_neg hx t, fun t _ => ?_⟩
    · rw [e]
      exact continuous_const
    · rw [e]
      simp [a_of_neg hx]
  · have hx' : 0 ≤ x := not_lt.mp hx
    have e : Phi x = fun t => x + max t 0 := funext fun t => Phi_nonneg hx' t
    refine ⟨?_, fun t ht => ?_, fun t ht => ?_⟩
    · rw [e]
      exact continuous_const.add (continuous_id.max continuous_const)
    · rw [Phi_nonneg hx', max_eq_right ht.le, add_zero]
    · rw [e]
      show x + max t 0 = x + ∫ s in (0 : ℝ)..t, a (x + max s 0)
      have hI : ∫ s in (0 : ℝ)..t, a (x + max s 0) = ∫ _ in (0 : ℝ)..t, (1 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro s _
        exact a_of_nonneg (add_nonneg hx' (le_max_right _ _))
      rw [hI, intervalIntegral.integral_const, max_eq_left ht]
      simp

theorem Phi_meas (t : ℝ) : Measurable fun x => Phi x t :=
  Measurable.ite measurableSet_Iio measurable_id (measurable_id.add measurable_const)

theorem uniq (x : ℝ) (u : ℝ → ℝ) (hc : Continuous u) (hn : ∀ t < 0, u t = x)
    (hp : ∀ t ≥ 0, u t = x + ∫ s in (0 : ℝ)..t, a (u s)) : u = Phi x := by
  funext t
  by_cases ht : t < 0
  · rw [hn t ht, (Phi_sol x).2.1 t ht]
  · have ht' : 0 ≤ t := not_lt.mp ht
    by_cases hx : x < 0
    · rw [neg_all x hx u hc hp t ht', Phi_neg hx]
    · have hx' : 0 ≤ x := not_lt.mp hx
      rw [nonneg_sol x hx' u hp t ht', Phi_nonneg hx', max_eq_left ht']

/-- The sine as a bounded continuous function. -/
noncomputable def sinB : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup Real.sin Real.continuous_sin 1
    (fun x => by
      rw [Real.norm_eq_abs]
      exact Real.abs_sin_le_one x)

theorem seq_tendsto : Tendsto (fun n : ℕ => -(1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
  rwa [neg_zero] at h

end OMA.P_mo_484262

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_484262.main) := by
  intro h
  have weak : ∀ f : BoundedContinuousFunction ℝ ℝ,
      Filter.Tendsto (fun n : ℕ => ∫ x, f x ∂MeasureTheory.Measure.dirac (-(1 / ((n : ℝ) + 1))))
        Filter.atTop (nhds (∫ x, f x ∂MeasureTheory.Measure.dirac (0 : ℝ))) := by
    intro f
    simp only [MeasureTheory.integral_dirac]
    exact (f.continuous.tendsto 0).comp OMA.P_mo_484262.seq_tendsto
  have key : Filter.Tendsto (fun n : ℕ => ∫ x, OMA.P_mo_484262.sinB x
        ∂MeasureTheory.Measure.map (fun y => OMA.P_mo_484262.Phi y 1)
          (MeasureTheory.Measure.dirac (-(1 / ((n : ℝ) + 1))))) Filter.atTop
      (nhds (∫ x, OMA.P_mo_484262.sinB x
        ∂MeasureTheory.Measure.map (fun y => OMA.P_mo_484262.Phi y 1)
          (MeasureTheory.Measure.dirac (0 : ℝ)))) :=
    h OMA.P_mo_484262.a OMA.P_mo_484262.a_meas
      (fun x => ⟨OMA.P_mo_484262.a_nonneg x, OMA.P_mo_484262.a_le_one x⟩) OMA.P_mo_484262.Phi
      (fun x => ⟨OMA.P_mo_484262.Phi x, OMA.P_mo_484262.Phi_sol x,
        fun u hu => OMA.P_mo_484262.uniq x u hu.1 hu.2.1 hu.2.2⟩)
      OMA.P_mo_484262.Phi_sol OMA.P_mo_484262.Phi_meas
      (fun n : ℕ => MeasureTheory.Measure.dirac (-(1 / ((n : ℝ) + 1))))
      (MeasureTheory.Measure.dirac 0) (fun n => inferInstance) inferInstance weak 1 zero_le_one
      OMA.P_mo_484262.sinB
  have e1 : ∀ n : ℕ, ∫ x, OMA.P_mo_484262.sinB x
      ∂MeasureTheory.Measure.map (fun y => OMA.P_mo_484262.Phi y 1)
        (MeasureTheory.Measure.dirac (-(1 / ((n : ℝ) + 1)))) =
      Real.sin (-(1 / ((n : ℝ) + 1))) := by
    intro n
    have hneg : -(1 / ((n : ℝ) + 1)) < 0 := by
      have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    rw [MeasureTheory.Measure.map_dirac' (OMA.P_mo_484262.Phi_meas 1),
      MeasureTheory.integral_dirac, OMA.P_mo_484262.Phi_neg hneg]
    rfl
  have e2 : ∫ x, OMA.P_mo_484262.sinB x
      ∂MeasureTheory.Measure.map (fun y => OMA.P_mo_484262.Phi y 1)
        (MeasureTheory.Measure.dirac (0 : ℝ)) = Real.sin 1 := by
    rw [MeasureTheory.Measure.map_dirac' (OMA.P_mo_484262.Phi_meas 1),
      MeasureTheory.integral_dirac, OMA.P_mo_484262.Phi_nonneg le_rfl,
      max_eq_left zero_le_one, zero_add]
    rfl
  simp only [e1] at key
  rw [e2] at key
  have h0 : Filter.Tendsto (fun n : ℕ => Real.sin (-(1 / ((n : ℝ) + 1)))) Filter.atTop
      (nhds (Real.sin 0)) :=
    (Real.continuous_sin.tendsto 0).comp OMA.P_mo_484262.seq_tendsto
  have hs := tendsto_nhds_unique key h0
  rw [Real.sin_zero] at hs
  exact (Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])).ne' hs
