import OMAStatements.S_oeis_a138349

-- Problem: A138349: Moment sequence of tr(A) in USp(4).
-- Upstream: formal-conjectures statements/oeis-a138349.lean:0 (declaration OMA.S_oeis_a138349.main)
-- Credit: @illya-naumov (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
The sequence is defined through central binomial coefficients, and
`catalan n = n.centralBinom / (n + 1)`, so both claims follow by unfolding: an odd index takes
the `else` branch, and for the index `2 * n` one has `2 * n / 2 = n`.
-/

theorem OMA.solution : type_of% @OMA.S_oeis_a138349.main := by
  intro n
  constructor
  · unfold OMA.S_oeis_a138349.a
    have h : ¬ (2 * n + 1) % 2 = 0 := by omega
    rw [if_neg h]
  · unfold OMA.S_oeis_a138349.a
    have h : (2 * n) % 2 = 0 := by omega
    have h2 : 2 * n / 2 = n := by omega
    have e3 : n + 2 + 1 = n + 3 := rfl
    have e2 : n + 1 + 1 = n + 2 := rfl
    rw [if_pos h, h2, catalan_eq_centralBinom_div n, catalan_eq_centralBinom_div (n + 2),
      catalan_eq_centralBinom_div (n + 1), e3, e2]
