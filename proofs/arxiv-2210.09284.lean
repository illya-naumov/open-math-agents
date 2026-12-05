import OMAStatements.S_arxiv_2210_09284

-- Problem: arxiv-2210.09284
-- Upstream: formal-conjectures statements/arxiv-2210.09284.lean:0 (declaration OMA.S_arxiv_2210_09284.main)
-- Credit: @illya-naumov (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.P_arxiv_2210_09284

open MeasureTheory Set

/-- A progression with a small nonzero step meets every interval `[K, K + δ)` shape modulo one. -/
theorem key (b θ δ : ℝ) (hδ1 : δ ≤ 1) (hθ : θ ≠ 0) (hlt : |θ| < δ) :
    ∃ j : ℕ, Int.fract (b + j * θ) < δ := by
  rcases lt_or_gt_of_ne hθ with h | h
  · have hθ' : 0 < -θ := neg_pos.mpr h
    have habs : -θ < δ := by rwa [abs_of_neg h] at hlt
    have hb : 0 ≤ (b - ⌊b⌋) / (-θ) := div_nonneg (sub_nonneg.mpr (Int.floor_le b)) hθ'.le
    obtain ⟨j, hj⟩ : ∃ j : ℕ, j = ⌊(b - ⌊b⌋) / (-θ)⌋₊ := ⟨_, rfl⟩
    have h1 := Nat.floor_le hb
    have h2 := Nat.lt_floor_add_one ((b - ⌊b⌋) / (-θ))
    rw [← hj] at h1 h2
    rw [le_div_iff₀ hθ'] at h1
    rw [div_lt_iff₀ hθ'] at h2
    refine ⟨j, ?_⟩
    rw [← Int.fract_sub_intCast _ ⌊b⌋, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
    linarith
  · have habs : θ < δ := by rwa [abs_of_pos h] at hlt
    have hb : 0 ≤ (⌊b⌋ + 1 - b) / θ :=
      div_nonneg (by linarith [Int.lt_floor_add_one b]) h.le
    obtain ⟨j, hj⟩ : ∃ j : ℕ, j = ⌈(⌊b⌋ + 1 - b) / θ⌉₊ := ⟨_, rfl⟩
    have h1 := Nat.le_ceil ((⌊b⌋ + 1 - b) / θ)
    have h2 := Nat.ceil_lt_add_one hb
    rw [← hj] at h1 h2
    rw [div_le_iff₀ h] at h1
    rw [← sub_lt_iff_lt_add, lt_div_iff₀ h] at h2
    refine ⟨j, ?_⟩
    rw [← Int.fract_sub_intCast _ (⌊b⌋ + 1),
      Int.fract_eq_self.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩]
    push_cast
    linarith

end OMA.P_arxiv_2210_09284

open OMA.P_arxiv_2210_09284 MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_arxiv_2210_09284.main := by
  intro ε hε
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = min ε 1 / 2 := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; exact half_pos (lt_min hε one_pos)
  have hδ1 : δ ≤ 1 := by have := min_le_right ε 1; linarith
  have hδε : δ + δ ≤ ε := by have := min_le_left ε 1; linarith
  refine ⟨Ici 0 ∩ {x | δ ≤ Int.fract x},
    measurableSet_Ici.inter (measurableSet_le measurable_const measurable_fract),
    inter_subset_left, ?_, ?_⟩
  · intro b Δ hΔ hall
    obtain ⟨m, hm0, -, hm⟩ :=
      Real.exists_nat_abs_mul_sub_round_le Δ (Nat.succ_pos ⌈1 / δ⌉₊)
    have hsmall : (1 : ℝ) / ((⌈1 / δ⌉₊ + 1 : ℕ) + 1) < δ := by
      have h1 := Nat.le_ceil (1 / δ)
      rw [div_le_iff₀ hδ0] at h1
      rw [div_lt_iff₀ (by positivity)]
      push_cast
      nlinarith
    have hθ : (m : ℝ) * Δ - round ((m : ℝ) * Δ) ≠ 0 :=
      sub_ne_zero.mpr ((hΔ.natCast_mul hm0.ne').ne_int _)
    obtain ⟨j, hj⟩ := key b _ δ hδ1 hθ (lt_of_le_of_lt hm hsmall)
    have h2 : δ ≤ Int.fract (b + ((j * m : ℕ) : ℝ) * Δ) := (hall (j * m)).2
    have e : b + ((j * m : ℕ) : ℝ) * Δ
        = b + (j : ℝ) * ((m : ℝ) * Δ - round ((m : ℝ) * Δ))
          + ((j * round ((m : ℝ) * Δ) : ℤ) : ℝ) := by
      push_cast; ring
    rw [e, Int.fract_add_intCast] at h2
    linarith
  · intro t ht
    have hsub : Icc t (t + 1) ⊆ (Ici 0 ∩ {x | δ ≤ Int.fract x}) ∩ Icc t (t + 1) ∪
        (Ico (⌊t⌋ : ℝ) (⌊t⌋ + δ) ∪ Ico ((⌊t⌋ : ℝ) + 1) (⌊t⌋ + 1 + δ)) := by
      intro x hx
      by_cases hxE : δ ≤ Int.fract x
      · exact Or.inl ⟨⟨le_trans ht hx.1, hxE⟩, hx⟩
      · right
        have hxE := not_le.mp hxE
        have h1 : ⌊t⌋ ≤ ⌊x⌋ := Int.floor_le_floor hx.1
        have h2 : ⌊x⌋ < ⌊t⌋ + 2 := by
          rw [Int.floor_lt]
          push_cast
          linarith [hx.2, Int.lt_floor_add_one t]
        have h3 := Int.floor_add_fract x
        have h4 := Int.fract_nonneg x
        rcases (by omega : ⌊x⌋ = ⌊t⌋ ∨ ⌊x⌋ = ⌊t⌋ + 1) with h | h
        · left
          rw [h] at h3
          exact ⟨by linarith, by linarith⟩
        · right
          rw [h] at h3
          push_cast at h3
          exact ⟨by linarith, by linarith⟩
    have h5 : ENNReal.ofReal 1 ≤ volume ((Ici 0 ∩ {x | δ ≤ Int.fract x}) ∩ Icc t (t + 1))
        + (ENNReal.ofReal δ + ENNReal.ofReal δ) := by
      calc ENNReal.ofReal 1 = volume (Icc t (t + 1)) := by
            rw [Real.volume_Icc]; congr 1; ring
        _ ≤ _ := measure_mono hsub
        _ ≤ _ := measure_union_le _ _
        _ ≤ volume ((Ici 0 ∩ {x | δ ≤ Int.fract x}) ∩ Icc t (t + 1))
            + (volume (Ico (⌊t⌋ : ℝ) (⌊t⌋ + δ)) + volume (Ico ((⌊t⌋ : ℝ) + 1) (⌊t⌋ + 1 + δ))) :=
          by gcongr; exact measure_union_le _ _
        _ = _ := by
            rw [Real.volume_Ico, Real.volume_Ico]
            congr 3 <;> ring
    calc ENNReal.ofReal (1 - ε) ≤ ENNReal.ofReal (1 - (δ + δ)) :=
          ENNReal.ofReal_le_ofReal (by linarith)
      _ = ENNReal.ofReal 1 - ENNReal.ofReal (δ + δ) := ENNReal.ofReal_sub _ (by linarith)
      _ = ENNReal.ofReal 1 - (ENNReal.ofReal δ + ENNReal.ofReal δ) := by
          rw [ENNReal.ofReal_add hδ0.le hδ0.le]
      _ ≤ _ := tsub_le_iff_right.mpr h5
