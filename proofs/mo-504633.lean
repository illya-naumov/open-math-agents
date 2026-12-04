import OMAStatements.S_mo_504633

-- Problem: Fatten $K$, how much does it grow? Bounds/Asymptotics for $V_n(K \oplus B^n_r) - V_n(K)$
-- Upstream: formal-conjectures statements/mo-504633.lean:0 (declaration OMA.S_mo_504633.main)
-- Credit: @illya-naumov (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Let `K` be a compact convex set with `closedBall c ρ ⊆ K ⊆ closedBall d R`.

For `t ≥ 0`, convexity gives `K + t • K = (1 + t) • K`, whose volume is `(1 + t) ^ n * volume K`.

* Upper bound. `closedBall 0 r = (r / ρ) • closedBall 0 ρ` and `c + closedBall 0 ρ ⊆ K`, so the
  translate of `K + closedBall 0 r` by `(r / ρ) • c` lies in `K + (r / ρ) • K`.
* Lower bound. For `x' ∈ K` the vector `(r / R) • (x' - d)` has norm at most `r`, so the translate
  of `K + (r / R) • K` by `-(r / R) • d` lies in `K + closedBall 0 r`.

Lebesgue measure is translation invariant, which gives
`(1 + r / R) ^ n * volume K ≤ volume (K + closedBall 0 r) ≤ (1 + r / ρ) ^ n * volume K`.
-/

namespace OMA.P_mo_504633

open MeasureTheory Metric
open scoped Pointwise

variable {n : ℕ}

/-- For a convex set, `K + t • K` is the dilate `(1 + t) • K`; its volume is `(1 + t) ^ n` times
that of `K`. -/
theorem volume_add_smul {K : Set (EuclideanSpace ℝ (Fin n))} (hconv : Convex ℝ K) {t : ℝ}
    (ht : 0 ≤ t) : volume (K + t • K) = ENNReal.ofReal ((1 + t) ^ n) * volume K := by
  have h1 : K + t • K = (1 + t) • K := by
    rw [hconv.add_smul zero_le_one ht, one_smul]
  rw [h1, Measure.addHaar_smul, finrank_euclideanSpace_fin,
    abs_of_nonneg (pow_nonneg (by linarith) n)]

/-- If `closedBall c ρ ⊆ K`, the translate of `K + closedBall 0 r` by `(r / ρ) • c` lies in
`K + (r / ρ) • K`. -/
theorem upper_subset {K : Set (EuclideanSpace ℝ (Fin n))} {c : EuclideanSpace ℝ (Fin n)}
    {r ρ : ℝ} (hr : 0 ≤ r) (hρ : 0 < ρ) (hin : closedBall c ρ ⊆ K) :
    K + closedBall (0 : EuclideanSpace ℝ (Fin n)) r ⊆
      (fun z => z + (r / ρ) • c) ⁻¹' (K + (r / ρ) • K) := by
  have hball : closedBall (0 : EuclideanSpace ℝ (Fin n)) r =
      (r / ρ) • closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ := by
    rw [smul_closedBall _ _ hρ.le, smul_zero, Real.norm_of_nonneg (div_nonneg hr hρ.le),
      div_mul_cancel₀ r hρ.ne']
  rintro z ⟨x, hx, y, hy, rfl⟩
  rw [hball] at hy
  obtain ⟨y', hy', rfl⟩ := Set.mem_smul_set.mp hy
  have hmem : c + y' ∈ K := by
    apply hin
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact mem_closedBall_zero_iff.mp hy'
  show x + (r / ρ) • y' + (r / ρ) • c ∈ K + (r / ρ) • K
  refine Set.mem_add.mpr ⟨x, hx, (r / ρ) • (c + y'), Set.smul_mem_smul_set hmem, ?_⟩
  rw [smul_add]
  abel

/-- If `K ⊆ closedBall d R`, the translate of `K + (r / R) • K` by `-(r / R) • d` lies in
`K + closedBall 0 r`. -/
theorem lower_subset {K : Set (EuclideanSpace ℝ (Fin n))} {d : EuclideanSpace ℝ (Fin n)}
    {r R : ℝ} (hr : 0 ≤ r) (hR : 0 < R) (hout : K ⊆ closedBall d R) :
    K + (r / R) • K ⊆
      (fun z => z + -((r / R) • d)) ⁻¹' (K + closedBall (0 : EuclideanSpace ℝ (Fin n)) r) := by
  rintro z ⟨x, hx, w, hw, rfl⟩
  obtain ⟨x', hx', rfl⟩ := Set.mem_smul_set.mp hw
  show x + (r / R) • x' + -((r / R) • d) ∈ K + closedBall (0 : EuclideanSpace ℝ (Fin n)) r
  refine Set.mem_add.mpr ⟨x, hx, (r / R) • (x' - d), ?_, ?_⟩
  · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (div_nonneg hr hR.le)]
    have h1 : ‖x' - d‖ ≤ R := by
      have h2 := hout hx'
      rwa [mem_closedBall, dist_eq_norm] at h2
    calc r / R * ‖x' - d‖ ≤ r / R * R :=
          mul_le_mul_of_nonneg_left h1 (div_nonneg hr hR.le)
      _ = r := div_mul_cancel₀ r hR.ne'
  · rw [smul_sub]
    abel

end OMA.P_mo_504633

open MeasureTheory Metric in
open scoped Pointwise in
theorem OMA.solution : type_of% @OMA.S_mo_504633.main := by
  intro n K hK hconv c d r ρ R hr hρ hR hin hout
  have hVfin : volume K ≠ ⊤ := hK.measure_lt_top.ne
  have hWfin : volume (K + closedBall (0 : EuclideanSpace ℝ (Fin n)) r) ≠ ⊤ :=
    (hK.add (isCompact_closedBall 0 r)).measure_lt_top.ne
  have hup : volume (K + closedBall (0 : EuclideanSpace ℝ (Fin n)) r) ≤
      ENNReal.ofReal ((1 + r / ρ) ^ n) * volume K :=
    calc volume (K + closedBall (0 : EuclideanSpace ℝ (Fin n)) r)
        ≤ volume ((fun z => z + (r / ρ) • c) ⁻¹' (K + (r / ρ) • K)) :=
          measure_mono (OMA.P_mo_504633.upper_subset hr hρ hin)
      _ = volume (K + (r / ρ) • K) := measure_preimage_add_right _ _ _
      _ = ENNReal.ofReal ((1 + r / ρ) ^ n) * volume K :=
          OMA.P_mo_504633.volume_add_smul hconv (div_nonneg hr hρ.le)
  have hlow : ENNReal.ofReal ((1 + r / R) ^ n) * volume K ≤
      volume (K + closedBall (0 : EuclideanSpace ℝ (Fin n)) r) :=
    calc ENNReal.ofReal ((1 + r / R) ^ n) * volume K = volume (K + (r / R) • K) :=
          (OMA.P_mo_504633.volume_add_smul hconv (div_nonneg hr hR.le)).symm
      _ ≤ volume ((fun z => z + -((r / R) • d)) ⁻¹'
            (K + closedBall (0 : EuclideanSpace ℝ (Fin n)) r)) :=
          measure_mono (OMA.P_mo_504633.lower_subset hr hR hout)
      _ = volume (K + closedBall (0 : EuclideanSpace ℝ (Fin n)) r) :=
          measure_preimage_add_right _ _ _
  have hρ0 : (0 : ℝ) ≤ (1 + r / ρ) ^ n := pow_nonneg (by have := div_nonneg hr hρ.le; linarith) n
  have hR0 : (0 : ℝ) ≤ (1 + r / R) ^ n := pow_nonneg (by have := div_nonneg hr hR.le; linarith) n
  have hupR : (volume (K + closedBall (0 : EuclideanSpace ℝ (Fin n)) r)).toReal ≤
      (1 + r / ρ) ^ n * (volume K).toReal := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVfin) hup
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hρ0] at h
  have hlowR : (1 + r / R) ^ n * (volume K).toReal ≤
      (volume (K + closedBall (0 : EuclideanSpace ℝ (Fin n)) r)).toReal := by
    have h := ENNReal.toReal_mono hWfin hlow
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hR0] at h
  show ((1 + r / R) ^ n - 1) * (volume K).toReal ≤
        (volume (K + closedBall (0 : EuclideanSpace ℝ (Fin n)) r)).toReal - (volume K).toReal ∧
      (volume (K + closedBall (0 : EuclideanSpace ℝ (Fin n)) r)).toReal - (volume K).toReal ≤
        ((1 + r / ρ) ^ n - 1) * (volume K).toReal
  constructor
  · have e : ((1 + r / R) ^ n - 1) * (volume K).toReal =
        (1 + r / R) ^ n * (volume K).toReal - (volume K).toReal := by ring
    rw [e]
    linarith
  · have e : ((1 + r / ρ) ^ n - 1) * (volume K).toReal =
        (1 + r / ρ) ^ n * (volume K).toReal - (volume K).toReal := by ring
    rw [e]
    linarith
