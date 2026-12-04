import OMAStatements.S_mo_334378

-- Problem: What is topology of all Square matrices such that matrix times it transpose is diagonal
-- Upstream: formal-conjectures statements/mo-334378.lean:0 (declaration OMA.S_mo_334378.main)
-- Credit: @illya-naumov (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
* Polar coordinates: `radius (c • x) = |c| * radius x` and scaling keeps the columns orthogonal,
  so `x ↦ (x / radius x, radius x)` and `(y, r) ↦ r • y` are inverse continuous maps between
  `X n` and `Link n × Ioi 0`.
* The map `q z = weighted z` lands in the link: the frame vectors have norm `1` and the weights
  are nonnegative with sum `1`.
  - It is continuous, its domain is compact (the frames form a closed subset of a product of
    spheres, the simplex is compact) and the link is Hausdorff, so `q` is a quotient map as soon
    as it is surjective.
  - Surjective: for orthogonal columns `x i`, the normalised nonzero columns are orthonormal and
    extend to an orthonormal basis `b` indexed by `Fin n`; then `x i = ‖x i‖ • b i` for all `i`.
  - Fibres: comparing norms in `t i • u i = s i • v i` gives `t i = s i`, and the scalar can be
    cancelled when it is nonzero.
-/

namespace OMA.P_mo_334378

open Set Topology OMA.S_mo_334378

theorem radius_pos {n : ℕ} {x : Cols n} (hx : x ≠ 0) : 0 < radius x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have hi' : x i ≠ 0 := hi
  have h1 : 0 < ‖x i‖ := norm_pos_iff.mpr hi'
  have h2 : ‖x i‖ ≤ ∑ j, ‖x j‖ :=
    Finset.single_le_sum (f := fun j => ‖x j‖) (fun j _ => norm_nonneg (x j)) (Finset.mem_univ i)
  have h3 : radius x = ∑ j, ‖x j‖ := rfl
  linarith

theorem radius_smul {n : ℕ} (c : ℝ) (x : Cols n) : radius (c • x) = |c| * radius x := by
  unfold radius
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs]

theorem orth_smul {n : ℕ} {x : Cols n} (hx : orth x) (c : ℝ) : orth (c • x) := by
  intro i j hij
  have h : inner ℝ (x i) (x j) = 0 := hx hij
  show inner ℝ (c • x i) (c • x j) = 0
  rw [inner_smul_left, inner_smul_right, h]
  simp

theorem radius_normalize {n : ℕ} {x : Cols n} (hx : x ≠ 0) :
    radius ((radius x)⁻¹ • x) = 1 := by
  rw [radius_smul, abs_of_pos (inv_pos.mpr (radius_pos hx)),
    inv_mul_cancel₀ (radius_pos hx).ne']

theorem radius_smul_link {n : ℕ} {y : Cols n} (hy : radius y = 1) {r : ℝ} (hr : 0 < r) :
    radius (r • y) = r := by
  rw [radius_smul, hy, mul_one, abs_of_pos hr]

theorem smul_link_ne_zero {n : ℕ} {y : Cols n} (hy : radius y = 1) {r : ℝ} (hr : 0 < r) :
    r • y ≠ 0 := by
  intro h
  have h1 : radius (r • y) = r := radius_smul_link hy hr
  have h0 : radius (0 : Cols n) = 0 := by simp [radius]
  rw [h, h0] at h1
  exact hr.ne h1

theorem continuous_radius (n : ℕ) : Continuous (radius : Cols n → ℝ) := by
  show Continuous fun x : Cols n => ∑ i, ‖x i‖
  exact continuous_finset_sum _ fun i _ => (continuous_apply i).norm

/-- Polar coordinates on the nonzero matrices with orthogonal columns. -/
noncomputable def polar (n : ℕ) : X n ≃ₜ (Link n × Ioi (0 : ℝ)) where
  toFun x := (⟨(radius x.val)⁻¹ • x.val, orth_smul x.2.1 _, radius_normalize x.2.2⟩,
    ⟨radius x.val, radius_pos x.2.2⟩)
  invFun p := ⟨p.2.val • p.1.val, orth_smul p.1.2.1 _, smul_link_ne_zero p.1.2.2 p.2.2⟩
  left_inv x := by
    apply Subtype.ext
    show radius x.val • ((radius x.val)⁻¹ • x.val) = x.val
    rw [smul_smul, mul_inv_cancel₀ (radius_pos x.2.2).ne', one_smul]
  right_inv p := by
    have hr : radius (p.2.val • p.1.val) = p.2.val := radius_smul_link p.1.2.2 p.2.2
    apply Prod.ext
    · apply Subtype.ext
      show (radius (p.2.val • p.1.val))⁻¹ • (p.2.val • p.1.val) = p.1.val
      rw [hr, smul_smul, inv_mul_cancel₀ (ne_of_gt p.2.2), one_smul]
    · apply Subtype.ext
      exact hr
  continuous_toFun := by
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (Continuous.subtype_mk ?_ _)
    · exact (((continuous_radius n).comp continuous_subtype_val).inv₀
        (fun x => (radius_pos x.2.2).ne')).smul continuous_subtype_val
    · exact (continuous_radius n).comp continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_subtype_val.comp continuous_snd).smul
      (continuous_subtype_val.comp continuous_fst)

theorem orth_weighted {n : ℕ} (z : Frame n × Delta n) : orth (weighted z) := by
  intro i j hij
  have h : inner ℝ (z.1.val i : E n) (z.1.val j : E n) = 0 := z.1.2 hij
  show inner ℝ (z.2.val i • (z.1.val i : E n)) (z.2.val j • (z.1.val j : E n)) = 0
  rw [inner_smul_left, inner_smul_right, h]
  simp

theorem radius_weighted {n : ℕ} (z : Frame n × Delta n) : radius (weighted z) = 1 := by
  have hsum : ∑ i, z.2.val i = 1 := z.2.2.2
  rw [← hsum]
  show ∑ i, ‖z.2.val i • (z.1.val i : E n)‖ = ∑ i, z.2.val i
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [norm_smul, mem_sphere_zero_iff_norm.mp (z.1.val i).2, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (z.2.2.1 i)]

/-- The map from frames with weights to the link. -/
noncomputable def q (n : ℕ) : Frame n × Delta n → Link n :=
  fun z => ⟨weighted z, orth_weighted z, radius_weighted z⟩

theorem continuous_q (n : ℕ) : Continuous (q n) := by
  unfold q
  refine Continuous.subtype_mk ?_ _
  apply continuous_pi
  intro i
  show Continuous fun z : Frame n × Delta n => z.2.val i • (z.1.val i : E n)
  exact ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)).smul
    (continuous_subtype_val.comp
      ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)))

theorem isClosed_frame (n : ℕ) :
    IsClosed {u : Fin n → Metric.sphere (0 : E n) 1 | orth (fun i => (u i : E n))} := by
  have h : {u : Fin n → Metric.sphere (0 : E n) 1 | orth (fun i => (u i : E n))} =
      ⋂ i, ⋂ j, ⋂ (_ : i ≠ j), {u | inner ℝ (u i : E n) (u j : E n) = 0} := by
    ext u
    simp only [mem_setOf_eq, mem_iInter]
    constructor
    · intro hu i j hij
      exact hu hij
    · intro hu i j hij
      exact hu i j hij
  rw [h]
  refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => ?_
  exact isClosed_eq ((continuous_subtype_val.comp (continuous_apply i)).inner
    (continuous_subtype_val.comp (continuous_apply j))) continuous_const

/-- Orthogonal columns are nonnegative multiples of the vectors of an orthonormal basis. -/
theorem exists_frame {n : ℕ} (x : Cols n) (hx : orth x) :
    ∃ b : OrthonormalBasis (Fin n) ℝ (E n), ∀ i, x i = ‖x i‖ • b i := by
  have hv : Orthonormal ℝ (Set.domRestrict {i | x i ≠ 0} (fun i => ‖x i‖⁻¹ • x i)) := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · have hi : x i.val ≠ 0 := i.2
      show ‖‖x i.val‖⁻¹ • x i.val‖ = 1
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hi)]
    · have hne : i.val ≠ j.val := fun h => hij (Subtype.ext h)
      have h : inner ℝ (x i.val) (x j.val) = 0 := hx hne
      show inner ℝ (‖x i.val‖⁻¹ • x i.val) (‖x j.val‖⁻¹ • x j.val) = 0
      rw [inner_smul_left, inner_smul_right, h]
      simp
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨b, fun i => ?_⟩
  by_cases hi : x i = 0
  · rw [hi, norm_zero, zero_smul]
  · have hbi : b i = ‖x i‖⁻¹ • x i := hb i hi
    rw [hbi, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hi), one_smul]

theorem q_surjective (n : ℕ) : Function.Surjective (q n) := by
  intro y
  obtain ⟨b, hb⟩ := exists_frame y.val y.2.1
  refine ⟨(⟨fun i => ⟨b i, mem_sphere_zero_iff_norm.mpr (b.orthonormal.1 i)⟩,
    fun i j hij => b.orthonormal.2 hij⟩,
    ⟨fun i => ‖y.val i‖, fun i => norm_nonneg _, y.2.2⟩), ?_⟩
  apply Subtype.ext
  funext i
  exact (hb i).symm

theorem isQuotientMap_q (n : ℕ) : IsQuotientMap (q n) := by
  have hc : CompactSpace (Frame n) := isCompact_iff_compactSpace.mp (isClosed_frame n).isCompact
  exact IsQuotientMap.of_surjective_continuous (q_surjective n) (continuous_q n)

theorem q_eq_iff (n : ℕ) (a b : Frame n × Delta n) :
    q n a = q n b ↔ a.2 = b.2 ∧ ∀ i, a.2.val i ≠ 0 → a.1.val i = b.1.val i := by
  constructor
  · intro h
    have hw : ∀ i, a.2.val i • (a.1.val i : E n) = b.2.val i • (b.1.val i : E n) := by
      intro i
      have h1 : weighted a = weighted b := congrArg Subtype.val h
      exact congrFun h1 i
    have ht : ∀ i, a.2.val i = b.2.val i := by
      intro i
      have h1 := congrArg norm (hw i)
      rw [norm_smul, norm_smul, mem_sphere_zero_iff_norm.mp (a.1.val i).2,
        mem_sphere_zero_iff_norm.mp (b.1.val i).2, mul_one, mul_one, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg (a.2.2.1 i), abs_of_nonneg (b.2.2.1 i)] at h1
      exact h1
    refine ⟨Subtype.ext (funext ht), fun i hi => ?_⟩
    have h2 := hw i
    rw [← ht i] at h2
    exact Subtype.ext (smul_right_injective (E n) hi h2)
  · rintro ⟨h2, h1⟩
    have ht : ∀ i, a.2.val i = b.2.val i := fun i => by rw [h2]
    apply Subtype.ext
    funext i
    show a.2.val i • (a.1.val i : E n) = b.2.val i • (b.1.val i : E n)
    rw [← ht i]
    by_cases hi : a.2.val i = 0
    · rw [hi, zero_smul, zero_smul]
    · rw [h1 i hi]

end OMA.P_mo_334378

theorem OMA.solution : type_of% @OMA.S_mo_334378.main := by
  intro n
  exact ⟨⟨OMA.P_mo_334378.polar n, fun x => rfl⟩, OMA.P_mo_334378.q n,
    OMA.P_mo_334378.isQuotientMap_q n, fun z => rfl, OMA.P_mo_334378.q_eq_iff n⟩
