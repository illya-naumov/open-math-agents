import OMAStatements.S_mo_271525

-- Problem: Computing distribution of non-identical coin flips
-- Upstream: formal-conjectures statements/mo-271525.lean:0 (declaration OMA.S_mo_271525.main)
-- Credit: @illya-naumov (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
* By induction on the height, `tree p s h` is the product of the linear factors
  `C (p (s + i)) * X + C (1 - p (s + i))` over `i < 2 ^ h`.
* Expanding the product of sums over subsets `t` (`Finset.prod_add`), the term of `t` is
  `C (∏_{i ∈ t} p i * ∏_{i ∉ t} (1 - p i)) * X ^ card t`, whose `k`-th coefficient is the stated
  indicator.
* The work bound follows by induction from
  `2 (h + 1)² + (h + 1) + (3 h + 5) = 2 (h + 2)²`.
-/

namespace OMA.P_mo_271525

open Polynomial

theorem tree_eq (p : ℕ → ℝ) : ∀ (h s : ℕ), OMA.S_mo_271525.tree p s h =
    ∏ i ∈ Finset.range (2 ^ h), (C (p (s + i)) * X + C (1 - p (s + i))) := by
  intro h
  induction h with
  | zero =>
    intro s
    simp [OMA.S_mo_271525.tree]
  | succ h ih =>
    intro s
    have e : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by ring
    rw [e, Finset.prod_range_add]
    show OMA.S_mo_271525.tree p s h * OMA.S_mo_271525.tree p (s + 2 ^ h) h = _
    rw [ih s, ih (s + 2 ^ h)]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [add_assoc]

theorem term_coeff (p : ℕ → ℝ) (s t : Finset ℕ) (k : ℕ) :
    ((∏ i ∈ t, (C (p i) * X)) * ∏ i ∈ s \ t, C (1 - p i)).coeff k =
      if k = t.card then (∏ i ∈ t, p i) * ∏ i ∈ s \ t, (1 - p i) else 0 := by
  have h1 : ∏ i ∈ t, C (p i) = C (∏ i ∈ t, p i) := (map_prod C _ _).symm
  have h2 : ∏ i ∈ s \ t, C (1 - p i) = C (∏ i ∈ s \ t, (1 - p i)) := (map_prod C _ _).symm
  have h : (∏ i ∈ t, (C (p i) * X)) * ∏ i ∈ s \ t, C (1 - p i) =
      C ((∏ i ∈ t, p i) * ∏ i ∈ s \ t, (1 - p i)) * X ^ t.card := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, h1, h2, map_mul]
    ring
  rw [h, coeff_C_mul_X_pow]

theorem coeff_tree (p : ℕ → ℝ) (n k : ℕ) :
    (OMA.S_mo_271525.tree p 0 n).coeff k = ∑ t ∈ (Finset.range (2 ^ n)).powerset,
      if k = t.card then (∏ i ∈ t, p i) * ∏ i ∈ Finset.range (2 ^ n) \ t, (1 - p i) else 0 := by
  rw [tree_eq]
  simp only [zero_add]
  rw [Finset.prod_add, finset_sum_coeff]
  refine Finset.sum_congr rfl fun t _ => ?_
  exact term_coeff p _ t k

theorem work_le (A : ℕ) : ∀ n : ℕ, OMA.S_mo_271525.work A n ≤ A * 2 ^ n * (n + 1) ^ 2 := by
  intro n
  induction n with
  | zero => simp [OMA.S_mo_271525.work]
  | succ h ih =>
    show 2 * OMA.S_mo_271525.work A h + A * 2 ^ h * (h + 1) ≤ A * 2 ^ (h + 1) * (h + 1 + 1) ^ 2
    have h1 : 2 * OMA.S_mo_271525.work A h ≤ 2 * (A * 2 ^ h * (h + 1) ^ 2) :=
      Nat.mul_le_mul_left 2 ih
    have h2 : 2 * (A * 2 ^ h * (h + 1) ^ 2) + A * 2 ^ h * (h + 1) ≤
        A * 2 ^ (h + 1) * (h + 1 + 1) ^ 2 := by
      have e : A * 2 ^ (h + 1) * (h + 1 + 1) ^ 2 =
          2 * (A * 2 ^ h * (h + 1) ^ 2) + A * 2 ^ h * (h + 1) + A * 2 ^ h * (3 * h + 5) := by
        ring
      rw [e]
      exact Nat.le_add_right _ _
    exact le_trans (Nat.add_le_add_right h1 _) h2

end OMA.P_mo_271525

theorem OMA.solution : type_of% @OMA.S_mo_271525.main := by
  intro n p _ A
  exact ⟨fun k => OMA.P_mo_271525.coeff_tree p n k, OMA.P_mo_271525.work_le A n⟩
