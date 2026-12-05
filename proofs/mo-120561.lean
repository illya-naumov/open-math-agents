import OMAStatements.S_mo_120561

-- Problem: Gaussian conditional laws with common covariance (MathOverflow 120561)
-- Upstream: formal-conjectures statements/mo-120561.lean:0 (declaration OMA.S_mo_120561.main)
-- Credit: @illya-naumov (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Outline.

* `shift γ a` is Gaussian, its dual functionals have mean `γ[L] + L a` and the variance of `γ`.
  Two Gaussian laws on a separable Banach space with the same means and variances of all dual
  functionals are equal (characteristic functional). So a kernel as in `Classification` is
  `y ↦ shift γ (m y)` at every point.
* For that kernel the disintegration identity says
  `μ.map (x ↦ (φ x, x)) = ((μ.map φ).prod γ).map T` with `T (y, z) = (y, z + m y)`, and `T` is a
  measurable bijection with inverse `(y, x) ↦ (y, x - m y)`.
* `a ↦ shiftProba γ a` is continuous (dominated convergence). Conversely, if
  `shiftProba γ (a n) → shiftProba γ a₀`, the family is tight (Prokhorov), a compact set `K` has
  mass at least `3/4` for all of them, hence `a n ∈ K - K + a₀`; every cluster point `x` has
  `shift γ x = shift γ a₀`, so `x = a₀`.
* A continuous map that agrees almost everywhere (for the standard Gaussian) with a step function
  takes the same value on both sides of `0`.
* A Radon probability measure is carried by the closed span of a σ-compact set.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace OMA.P_mo_120561

open OMA.S_mo_120561

section shift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

instance isGaussian_shift (γ : Measure E) [IsGaussian γ] (a : E) : IsGaussian (shift γ a) := by
  unfold shift
  infer_instance

theorem integral_dual_shift (γ : Measure E) [IsGaussian γ] (a : E) (L : StrongDual ℝ E) :
    ∫ x, L x ∂(shift γ a) = (∫ z, L z ∂γ) + L a := by
  unfold shift
  rw [integral_map (by fun_prop) (by fun_prop)]
  simp only [map_add]
  rw [integral_add (IsGaussian.integrable_dual γ L) (integrable_const _)]
  simp

theorem variance_dual_shift (γ : Measure E) [IsGaussian γ] (a : E) (L : StrongDual ℝ E) :
    Var[L; shift γ a] = Var[L; γ] := by
  unfold shift
  rw [variance_map (by fun_prop) (by fun_prop)]
  have h : (⇑L ∘ fun x => x + a) = fun x => L x + L a := by
    funext x
    simp
  rw [h, variance_add_const (by fun_prop)]

theorem shift_injective (γ : Measure E) [IsGaussian γ] {a b : E}
    (h : shift γ a = shift γ b) : a = b := by
  rw [SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)]
  intro L
  have ha := integral_dual_shift γ a L
  have hb := integral_dual_shift γ b L
  rw [h] at ha
  linarith

theorem gaussian_ext [CompleteSpace E] [SecondCountableTopology E] {μ ν : Measure E}
    [IsGaussian μ] [IsGaussian ν]
    (hm : ∀ L : StrongDual ℝ E, ∫ x, L x ∂μ = ∫ x, L x ∂ν)
    (hv : ∀ L : StrongDual ℝ E, Var[L; μ] = Var[L; ν]) : μ = ν := by
  apply Measure.ext_of_charFunDual
  funext L
  rw [IsGaussian.charFunDual_eq, IsGaussian.charFunDual_eq, integral_complex_ofReal,
    integral_complex_ofReal, hm L, hv L]

theorem coe_shiftProba (γ : Measure E) [IsGaussian γ] (a : E) :
    ((shiftProba γ a : ProbabilityMeasure E) : Measure E) = shift γ a := rfl

theorem continuous_shiftProba (γ : Measure E) [IsGaussian γ] :
    Continuous (fun a : E => shiftProba γ a) := by
  rw [continuous_iff_continuousAt]
  intro a
  rw [ContinuousAt, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have h1 : ∀ b : E, ∫ ω, f ω ∂((shiftProba γ b : ProbabilityMeasure E) : Measure E) =
      ∫ z, f (z + b) ∂γ := by
    intro b
    rw [coe_shiftProba]
    unfold shift
    rw [integral_map (measurable_add_const b).aemeasurable f.continuous.aestronglyMeasurable]
  simp only [h1]
  have hc : Continuous (fun b : E => ∫ z, f (z + b) ∂γ) := by
    refine continuous_of_dominated (bound := fun _ => ‖f‖) ?_ ?_ (integrable_const _) ?_
    · intro b
      exact (f.continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable
    · intro b
      exact Eventually.of_forall fun z => f.norm_coe_le_norm _
    · exact Eventually.of_forall fun z => f.continuous.comp (continuous_const.add continuous_id)
  exact hc.tendsto a

theorem tendsto_of_tendsto_shiftProba [CompleteSpace E] [SecondCountableTopology E]
    (γ : Measure E) [IsGaussian γ] (a : ℕ → E) (a₀ : E)
    (h : Tendsto (fun n => shiftProba γ (a n)) atTop (𝓝 (shiftProba γ a₀))) :
    Tendsto a atTop (𝓝 a₀) := by
  have hS : IsCompact (insert (shiftProba γ a₀) (range fun n => shiftProba γ (a n))) :=
    h.isCompact_insert_range
  have htight := isTightMeasureSet_of_isCompact_closure
    (S := insert (shiftProba γ a₀) (range fun n => shiftProba γ (a n)))
    (by rw [hS.isClosed.closure_eq]; exact hS)
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at htight
  obtain ⟨K, hK, hKle⟩ := htight 4⁻¹ (by simp)
  have hKm : MeasurableSet Kᶜ := hK.isClosed.measurableSet.compl
  have hlt : (4⁻¹ : ENNReal) + 4⁻¹ < 1 := by
    have h24 : (4⁻¹ : ENNReal) < 2⁻¹ := ENNReal.inv_lt_inv.mpr (by norm_num)
    calc (4⁻¹ : ENNReal) + 4⁻¹ < 2⁻¹ + 2⁻¹ := ENNReal.add_lt_add h24 h24
      _ = 1 := ENNReal.inv_two_add_inv_two
  have hmem : ∀ n, a n ∈ (fun p : E × E => p.1 - p.2 + a₀) '' (K ×ˢ K) := by
    intro n
    have h0 : (shift γ a₀) Kᶜ ≤ 4⁻¹ := hKle _ ⟨shiftProba γ a₀, mem_insert _ _, rfl⟩
    have hn : (shift γ (a n)) Kᶜ ≤ 4⁻¹ :=
      hKle _ ⟨shiftProba γ (a n), mem_insert_of_mem _ (mem_range_self n), rfl⟩
    unfold shift at h0 hn
    rw [Measure.map_apply (measurable_add_const a₀) hKm] at h0
    rw [Measure.map_apply (measurable_add_const (a n)) hKm] at hn
    have hu : γ (((fun z => z + a₀) ⁻¹' Kᶜ) ∪ ((fun z => z + a n) ⁻¹' Kᶜ)) < γ univ := by
      calc γ (((fun z => z + a₀) ⁻¹' Kᶜ) ∪ ((fun z => z + a n) ⁻¹' Kᶜ))
          ≤ γ ((fun z => z + a₀) ⁻¹' Kᶜ) + γ ((fun z => z + a n) ⁻¹' Kᶜ) := measure_union_le _ _
        _ ≤ 4⁻¹ + 4⁻¹ := add_le_add h0 hn
        _ < 1 := hlt
        _ = γ univ := measure_univ.symm
    obtain ⟨z, hz⟩ : ∃ z, z ∉ ((fun z => z + a₀) ⁻¹' Kᶜ) ∪ ((fun z => z + a n) ⁻¹' Kᶜ) := by
      by_contra hcon
      push Not at hcon
      rw [eq_univ_of_forall hcon] at hu
      exact lt_irrefl _ hu
    simp only [mem_union, mem_preimage, mem_compl_iff, not_or, not_not] at hz
    exact ⟨(z + a n, z + a₀), ⟨hz.2, hz.1⟩, by simp⟩
  have hK' : IsCompact ((fun p : E × E => p.1 - p.2 + a₀) '' (K ×ˢ K)) :=
    (hK.prod hK).image (by fun_prop)
  refine hK'.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall hmem) ?_
  intro x _ hx
  obtain ⟨ψ, hψ, hlim⟩ := hx.tendsto_subseq
  have h1 : Tendsto (fun n => shiftProba γ (a (ψ n))) atTop (𝓝 (shiftProba γ x)) :=
    ((continuous_shiftProba γ).tendsto x).comp hlim
  have h2 : Tendsto (fun n => shiftProba γ (a (ψ n))) atTop (𝓝 (shiftProba γ a₀)) :=
    h.comp hψ.tendsto_atTop
  have h3 : shiftProba γ x = shiftProba γ a₀ := tendsto_nhds_unique h1 h2
  exact shift_injective γ (congrArg (fun p : ProbabilityMeasure E => (p : Measure E)) h3)

theorem continuityCriterion {F : Type*} [NormedAddCommGroup F] [CompleteSpace E]
    [SecondCountableTopology E] : ContinuityCriterion (E := E) (F := F) := by
  intro γ _ _ m
  constructor
  · intro h
    rw [continuous_iff_seqContinuous]
    intro x p hx
    exact tendsto_of_tendsto_shiftProba γ (m ∘ x) (m p) ((h.tendsto p).comp hx)
  · intro hm
    exact (continuous_shiftProba γ).comp hm

end shift

section maps

variable {E F : Type*} [AddGroup E] [MeasurableSpace E] [MeasurableSpace F]

/-- `(y, z) ↦ (y, z + m y)`. -/
def tmap (m : F → E) (p : F × E) : F × E := (p.1, p.2 + m p.1)

/-- `(y, x) ↦ (y, x - m y)`, the inverse of `tmap m`. -/
def tinv (m : F → E) (p : F × E) : F × E := (p.1, p.2 - m p.1)

theorem measurable_tmap [MeasurableAdd₂ E] {m : F → E} (hm : Measurable m) :
    Measurable (tmap m) :=
  measurable_fst.prodMk (measurable_snd.add (hm.comp measurable_fst))

theorem measurable_tinv [MeasurableSub₂ E] {m : F → E} (hm : Measurable m) :
    Measurable (tinv m) :=
  measurable_fst.prodMk (measurable_snd.sub (hm.comp measurable_fst))

end maps

section classification

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
  [BorelSpace F]

omit [NormedAddCommGroup F] [NormedSpace ℝ F] [BorelSpace F] in
theorem lintegral_shift_eq (ν : Measure F) (γ : Measure E) [IsGaussian γ] {m : F → E}
    (hm : Measurable m) {B : Set (F × E)} (hB : MeasurableSet B) :
    ∫⁻ y, (shift γ (m y)) (Prod.mk y ⁻¹' B) ∂ν = ((ν.prod γ).map (tmap m)) B := by
  rw [Measure.map_apply (measurable_tmap hm) hB, Measure.prod_apply (measurable_tmap hm hB)]
  refine lintegral_congr fun y => ?_
  unfold shift
  rw [Measure.map_apply (measurable_add_const (m y)) (measurable_prodMk_left hB)]
  rfl

theorem classification [CompleteSpace E] : Classification (E := E) (F := F) := by
  intro μ γ _ _ φ m hm hγ R
  have hφ : Measurable φ := φ.measurable
  have hg : Measurable (fun x : E => (φ x, x)) := hφ.prodMk measurable_id
  have hg' : Measurable (fun x : E => (φ x, x - m (φ x))) :=
    hφ.prodMk (measurable_id.sub (hm.comp hφ))
  have hdis : Disintegrates μ φ (fun y => shift γ (m y)) ↔
      μ.map (fun x => (φ x, x)) = ((μ.map φ).prod γ).map (tmap m) := by
    constructor
    · intro h
      ext B hB
      exact (h B hB).trans (lintegral_shift_eq (μ.map φ) γ hm hB)
    · intro h B hB
      rw [h]
      exact (lintegral_shift_eq (μ.map φ) γ hm hB).symm
  have hprod : μ.map (fun x => (φ x, x)) = ((μ.map φ).prod γ).map (tmap m) ↔
      μ.map (fun x => (φ x, x - m (φ x))) = (μ.map φ).prod γ := by
    constructor
    · intro h
      have h2 := congrArg (Measure.map (tinv m)) h
      rw [Measure.map_map (measurable_tinv hm) hg,
        Measure.map_map (measurable_tinv hm) (measurable_tmap hm)] at h2
      have e2 : tinv m ∘ tmap m = id := by
        funext p
        simp [tinv, tmap]
      rw [e2, Measure.map_id] at h2
      exact h2
    · intro h
      have h2 := congrArg (Measure.map (tmap m)) h
      rw [Measure.map_map (measurable_tmap hm) hg'] at h2
      have e1 : tmap m ∘ (fun x : E => (φ x, x - m (φ x))) = fun x => (φ x, x) := by
        funext x
        simp [tmap]
      rw [e1] at h2
      exact h2
  constructor
  · rintro ⟨κ, hR, hD, hG⟩
    have hκ : κ = fun y => shift γ (m y) := by
      funext y
      obtain ⟨hGy, hL⟩ := hG y
      have := hGy
      refine gaussian_ext (fun L => ?_) (fun L => ?_)
      · rw [integral_dual_shift, hγ L, zero_add]
        exact (hL L).1
      · rw [variance_dual_shift]
        exact (hL L).2
    subst hκ
    exact ⟨hprod.mp (hdis.mp hD), hR⟩
  · rintro ⟨h1, hR⟩
    refine ⟨fun y => shift γ (m y), hR, hdis.mpr (hprod.mpr h1),
      fun y => ⟨inferInstance, fun L => ⟨?_, ?_⟩⟩⟩
    · rw [integral_dual_shift, hγ L, zero_add]
    · exact variance_dual_shift γ (m y) L

end classification

theorem const_eq_of_ae_eq_step {Y : Type*} [TopologicalSpace Y] [T2Space Y] (g : ℝ → Y) (c d : Y)
    (hg : Continuous g) (hae : g =ᵐ[gaussianReal 0 1] fun y => if y < 0 then c else d) :
    c = d := by
  have : (gaussianReal 0 1).IsOpenPosMeasure :=
    Measure.AbsolutelyContinuous.isOpenPosMeasure (μ := volume)
      (gaussianReal_absolutelyContinuous' 0 one_ne_zero)
  have h1 : EqOn g (fun _ => c) (Iio 0) := by
    refine Measure.eqOn_open_of_ae_eq (μ := gaussianReal 0 1) ?_ isOpen_Iio hg.continuousOn
      continuousOn_const
    filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_Iio] with x hx hmem
    have hx0 : x < 0 := hmem
    rw [hx]
    exact if_pos hx0
  have h2 : EqOn g (fun _ => d) (Ioi 0) := by
    refine Measure.eqOn_open_of_ae_eq (μ := gaussianReal 0 1) ?_ isOpen_Ioi hg.continuousOn
      continuousOn_const
    filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_Ioi] with x hx hmem
    have hx0 : ¬ x < 0 := not_lt.mpr (le_of_lt hmem)
    rw [hx]
    exact if_neg hx0
  have hc : g 0 = c :=
    h1.closure hg continuous_const (by rw [closure_Iio]; exact mem_Iic.mpr le_rfl)
  have hd : g 0 = d :=
    h2.closure hg continuous_const (by rw [closure_Ioi]; exact mem_Ici.mpr le_rfl)
  exact hc.symm.trans hd

theorem stepObstruction : StepObstruction := by
  refine ⟨?_, ?_⟩
  · rintro ⟨g, hg, hae⟩
    exact zero_ne_one (const_eq_of_ae_eq_step g 0 1 hg hae)
  · intro γ _ _
    rintro ⟨κ, hκ, hae⟩
    have h := const_eq_of_ae_eq_step κ (shiftProba γ 0) (shiftProba γ 1) hκ hae
    have h' : (0 : ℝ) = 1 :=
      shift_injective γ (congrArg (fun p : ProbabilityMeasure ℝ => (p : Measure ℝ)) h)
    exact zero_ne_one h'

theorem radonClassification {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] : RadonClassification (E := E) (F := F) := by
  intro μ _ _
  have hex : ∀ n : ℕ, ∃ K : Set E, IsCompact K ∧ μ univ < μ K + (n : ENNReal)⁻¹ := by
    intro n
    obtain ⟨K, -, hK, hlt⟩ := MeasurableSet.univ.exists_isCompact_lt_add (μ := μ)
      (measure_ne_top μ univ) (ε := (n : ENNReal)⁻¹)
      (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top n))
    exact ⟨K, hK, hlt⟩
  choose K hK hlt using hex
  have hAmeas : MeasurableSet (⋃ n, K n) :=
    MeasurableSet.iUnion fun n => (hK n).isClosed.measurableSet
  have hAfull : μ (⋃ n, K n) = μ univ := by
    apply le_antisymm (measure_mono (subset_univ _))
    apply ENNReal.le_of_forall_pos_le_add
    intro ε hε _
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (a := (ε : ENNReal)) (by simpa using hε.ne')
    calc μ univ ≤ μ (K n) + (n : ENNReal)⁻¹ := (hlt n).le
      _ ≤ μ (⋃ n, K n) + ε := add_le_add (measure_mono (subset_iUnion K n)) hn.le
  obtain ⟨S, hS⟩ : ∃ S : Submodule ℝ E, S = (Submodule.span ℝ (⋃ n, K n)).topologicalClosure :=
    ⟨_, rfl⟩
  have hSclosed : IsClosed (S : Set E) := by
    rw [hS]
    exact Submodule.isClosed_topologicalClosure _
  have hAS : (⋃ n, K n) ⊆ (S : Set E) := by
    intro x hx
    rw [hS]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span hx)
  have hSsep : TopologicalSpace.IsSeparable (S : Set E) := by
    rw [hS, Submodule.topologicalClosure_coe]
    exact ((TopologicalSpace.IsSeparable.iUnion fun n => (hK n).isSeparable).span).closure
  have hSmeas : MeasurableSet (S : Set E) := hSclosed.measurableSet
  have hae : ∀ᵐ x ∂μ, x ∈ (S : Set E) := by
    rw [ae_iff]
    refine measure_mono_null (t := (⋃ n, K n)ᶜ) ?_ ?_
    · intro x hx hxA
      exact hx (hAS hxA)
    · rw [measure_compl hAmeas (measure_ne_top μ _), hAfull, tsub_self]
  have hemb : MeasurableEmbedding (Subtype.val : S → E) := MeasurableEmbedding.subtype_coe hSmeas
  have hmap : (μ.comap (Subtype.val : S → E)).map (Subtype.val : S → E) = μ := by
    rw [hemb.map_comap, Subtype.range_coe]
    exact Measure.restrict_eq_self_of_ae_mem hae
  have : CompleteSpace S := IsClosed.completeSpace_coe (hs := hSclosed)
  have : SecondCountableTopology S := hSsep.secondCountableTopology
  refine ⟨S, hSclosed, hSsep, μ.comap (Subtype.val : S → E), ?_, hmap, classification,
    continuityCriterion⟩
  constructor
  have h : ((μ.comap (Subtype.val : S → E)).map (Subtype.val : S → E)) univ = μ univ := by
    rw [hmap]
  rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ] at h
  rw [h]
  exact measure_univ

end OMA.P_mo_120561

theorem OMA.solution : type_of% @OMA.S_mo_120561.main := by
  intro E F _ _ _ _ _ _ _ _ _ _
  refine ⟨OMA.P_mo_120561.radonClassification, ?_, OMA.P_mo_120561.stepObstruction⟩
  intro _
  exact ⟨OMA.P_mo_120561.classification, OMA.P_mo_120561.continuityCriterion⟩
