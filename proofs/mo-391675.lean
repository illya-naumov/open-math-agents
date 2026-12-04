import OMAStatements.S_mo_391675

-- Problem: Density of signed measures in dual space
-- Upstream: formal-conjectures statements/mo-391675.lean:0 (declaration OMA.S_mo_391675.main)
-- Credit: @illya-naumov (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Both equivalences rest on one separation lemma: a point `g` of the weak-star dual outside a
closed convex set `C` is strictly separated from `C` by the evaluation at some vector `x`.
This is the geometric Hahn-Banach theorem in the locally convex space `WeakDual ℝ E`, combined
with the weak representation theorem (a weak-star continuous functional is an evaluation).

* A subspace `M` is weak-star dense iff it separates the points of `E`. If `M` is dense, a vector
  killed by `M` is killed by every functional, hence is zero. If `M` is not dense, separating a
  point from `closure M` gives a vector `x` on which `M` is bounded above, so `M` vanishes at
  `x`; then `x = 0`, which contradicts the strict separation.
* `M ∩ ball` is weak-star dense in the dual unit ball iff `M` is norming. Density gives norming
  because `{f | r < f x}` is weak-star open and contains a norm-attaining functional of the
  ball. Conversely, a point `g` of the ball outside `closure (M ∩ ball)` is separated from it
  by some `x` and level `u < g x ≤ ‖x‖`, and the norming property at level `u` gives an element
  of `M ∩ ball` above `u`, a contradiction.
-/

namespace OMA.P_mo_391675

open Set

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Strict separation of a point from a weak-star closed convex set by an evaluation. -/
theorem exists_eval_separating {C : Set (WeakDual ℝ E)} (hconv : Convex ℝ C)
    (hclosed : IsClosed C) {g : WeakDual ℝ E} (hg : g ∉ C) :
    ∃ (x : E) (u : ℝ), (∀ f ∈ C, f x < u) ∧ u < g x := by
  haveI : LocallyConvexSpace ℝ (WeakDual ℝ E) :=
    inferInstanceAs (LocallyConvexSpace ℝ (WeakBilin (topDualPairing ℝ E)))
  obtain ⟨φ, u, hφC, hφg⟩ := geometric_hahn_banach_closed_point hconv hclosed hg
  obtain ⟨x, hx⟩ := LinearMap.dualEmbedding_surjective (topDualPairing ℝ E) φ
  have key : ∀ f : WeakDual ℝ E, φ f = f x := fun f => by rw [← hx]; rfl
  exact ⟨x, u, fun f hf => by rw [← key]; exact hφC f hf, by rw [← key]; exact hφg⟩

/-- A subspace of the weak-star dual is dense iff it separates the points of `E`. -/
theorem dense_iff_separating (M : Submodule ℝ (WeakDual ℝ E)) :
    Dense (M : Set (WeakDual ℝ E)) ↔ ∀ x : E, (∀ f ∈ M, f x = 0) → x = 0 := by
  constructor
  · intro hM x hx
    have hclosed : IsClosed {f : WeakDual ℝ E | f x = 0} :=
      isClosed_eq (WeakDual.eval_continuous x) continuous_const
    have hall : ∀ f : WeakDual ℝ E, f x = 0 := fun f =>
      closure_minimal (fun f hf => hx f hf) hclosed (hM f)
    obtain ⟨g, -, hg⟩ := exists_dual_vector'' ℝ x
    have h0 : g x = 0 := hall (StrongDual.toWeakDual g)
    rw [hg] at h0
    exact norm_eq_zero.mp (by simpa using h0)
  · intro htot
    by_contra hnd
    have hex : ∃ g : WeakDual ℝ E, g ∉ closure (M : Set (WeakDual ℝ E)) :=
      not_forall.mp hnd
    obtain ⟨g, hg⟩ := hex
    obtain ⟨x, u, hC, hgu⟩ := exists_eval_separating M.convex.closure isClosed_closure hg
    have hM : ∀ f ∈ M, f x = 0 := by
      intro f hf
      by_contra hne
      have ht : ((u + 1) / f x) • f ∈ M := M.smul_mem _ hf
      have h1 := hC _ (subset_closure ht)
      have h2 : (((u + 1) / f x) • f) x = (u + 1) / f x * f x := rfl
      rw [h2, div_mul_cancel₀ _ hne] at h1
      linarith
    have hx0 : x = 0 := htot x hM
    have h3 := hC 0 (subset_closure M.zero_mem)
    have h4 : (0 : WeakDual ℝ E) x = 0 := rfl
    have h5 : g x = 0 := by rw [hx0]; exact map_zero g
    rw [h4] at h3
    rw [h5] at hgu
    linarith

/-- `M ∩ ball` is weak-star dense in the dual unit ball iff `M` is norming. -/
theorem closure_inter_dualBall_iff (M : Submodule ℝ (WeakDual ℝ E)) :
    closure ((M : Set (WeakDual ℝ E)) ∩ OMA.S_mo_391675.dualBall E) =
        OMA.S_mo_391675.dualBall E ↔
      ∀ (x : E) (r : ℝ), r < ‖x‖ →
        ∃ f ∈ (M : Set (WeakDual ℝ E)) ∩ OMA.S_mo_391675.dualBall E, r < f x := by
  have hBclosed : IsClosed (OMA.S_mo_391675.dualBall E) :=
    WeakDual.isClosed_closedBall (0 : StrongDual ℝ E) 1
  have hBconv : Convex ℝ (OMA.S_mo_391675.dualBall E) := by
    intro f hf g hg a b ha hb hab
    have hf' : WeakDual.toStrongDual f ∈ Metric.closedBall (0 : StrongDual ℝ E) 1 := hf
    have hg' : WeakDual.toStrongDual g ∈ Metric.closedBall (0 : StrongDual ℝ E) 1 := hg
    show WeakDual.toStrongDual (a • f + b • g) ∈ Metric.closedBall (0 : StrongDual ℝ E) 1
    rw [map_add, map_smul, map_smul]
    exact convex_closedBall (0 : StrongDual ℝ E) 1 hf' hg' ha hb hab
  constructor
  · intro hcl x r hr
    obtain ⟨g, hg1, hgx⟩ := exists_dual_vector'' ℝ x
    have hgB : StrongDual.toWeakDual g ∈ OMA.S_mo_391675.dualBall E := by
      show WeakDual.toStrongDual (StrongDual.toWeakDual g) ∈
        Metric.closedBall (0 : StrongDual ℝ E) 1
      rw [mem_closedBall_zero_iff]
      exact hg1
    rw [← hcl] at hgB
    have hopen : IsOpen {f : WeakDual ℝ E | r < f x} :=
      isOpen_lt continuous_const (WeakDual.eval_continuous x)
    have hgx' : g x = ‖x‖ := by simpa using hgx
    have hmem : StrongDual.toWeakDual g ∈ {f : WeakDual ℝ E | r < f x} := by
      show r < (StrongDual.toWeakDual g) x
      rw [StrongDual.toWeakDual_apply, hgx']
      exact hr
    obtain ⟨f, hfU, hfMB⟩ := mem_closure_iff.mp hgB _ hopen hmem
    exact ⟨f, hfMB, hfU⟩
  · intro hnorm
    apply Subset.antisymm
    · exact closure_minimal inter_subset_right hBclosed
    · intro g hgB
      by_contra hg
      obtain ⟨x, u, hC, hgu⟩ :=
        exists_eval_separating (M.convex.inter hBconv).closure isClosed_closure hg
      have h1 : ‖WeakDual.toStrongDual g‖ ≤ 1 := mem_closedBall_zero_iff.mp hgB
      have hle : g x ≤ ‖x‖ :=
        calc g x = (WeakDual.toStrongDual g) x := rfl
          _ ≤ ‖(WeakDual.toStrongDual g) x‖ := Real.le_norm_self _
          _ ≤ ‖WeakDual.toStrongDual g‖ * ‖x‖ := (WeakDual.toStrongDual g).le_opNorm x
          _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg x)
          _ = ‖x‖ := one_mul _
      obtain ⟨f, hfMB, hfu⟩ := hnorm x u (lt_of_lt_of_le hgu hle)
      have h2 := hC f (subset_closure hfMB)
      linarith

end OMA.P_mo_391675

theorem OMA.solution : type_of% @OMA.S_mo_391675.main := by
  intro E _ _ M
  exact ⟨OMA.P_mo_391675.dense_iff_separating M, OMA.P_mo_391675.closure_inter_dualBall_iff M⟩
