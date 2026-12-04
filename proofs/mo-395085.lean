import OMAStatements.S_mo_395085

-- Problem: MathOverflow 395085
-- Upstream: formal-conjectures statements/mo-395085.lean:0 (declaration OMA.S_mo_395085.main)
-- Credit: @illya-naumov (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Already the first coefficient has no limit. For the one-letter word the `(0, 1)` entry of the
cutoff integral is `∫_a^z dt / t = log (z / a)`, which tends to `+∞` as `a → 0⁺`, so it cannot
converge to the finite number required by `HasOrdinarySum`.
-/

namespace OMA.P_mo_395085

open Filter Topology

theorem entry (σ : Equiv.Perm (Fin 1)) (t : ℝ) :
    (List.ofFn (fun k : Fin 1 =>
      OMA.S_mo_395085.kernel ((Fin.cons t Fin.elim0 : Fin 1 → ℝ) (σ k)))).prod 0 1 = 1 / t := by
  have hσ : ∀ k : Fin 1, σ k = 0 := fun k => Subsingleton.elim _ _
  simp [List.ofFn_succ, hσ, OMA.S_mo_395085.kernel]

theorem cutoff_eq (a z : ℝ) (σ : Equiv.Perm (Fin 1)) :
    OMA.S_mo_395085.cutoff a z σ 0 1 = ∫ t in a..z, 1 / t := by
  show (∫ t in a..z, (List.ofFn (fun k : Fin 1 =>
    OMA.S_mo_395085.kernel ((Fin.cons t Fin.elim0 : Fin 1 → ℝ) (σ k)))).prod 0 1) = _
  simp_rw [entry]

theorem tendsto_cutoff (z : ℝ) (hz : 0 < z) (σ : Equiv.Perm (Fin 1)) :
    Tendsto (fun a => OMA.S_mo_395085.cutoff a z σ 0 1) (𝓝[>] (0 : ℝ)) atTop := by
  have h1 : Tendsto (fun a : ℝ => z * a⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
    Filter.Tendsto.const_mul_atTop hz tendsto_inv_nhdsGT_zero
  have h2 : Tendsto (fun a : ℝ => Real.log (z * a⁻¹)) (𝓝[>] (0 : ℝ)) atTop :=
    Real.tendsto_log_atTop.comp h1
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  rw [cutoff_eq, integral_one_div_of_pos ha hz, div_eq_mul_inv]

end OMA.P_mo_395085

theorem OMA.solution : type_of% @OMA.S_mo_395085.main := by
  intro z hz _
  rintro ⟨S, M, hM, -⟩
  exact not_tendsto_nhds_of_tendsto_atTop (OMA.P_mo_395085.tendsto_cutoff z hz 1) _ (hM 0 1 0 1)
