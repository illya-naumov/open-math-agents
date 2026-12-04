import OMAStatements.S_mo_371128

-- Problem: Riemannian and symplectic musical maps on a cotangent bundle
-- Upstream: formal-conjectures statements/mo-371128.lean:0 (declaration OMA.S_mo_371128.main)
-- Credit: @illya-naumov (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
All identities are bilinear expansions in the two components. For the uniqueness claim, test the
equation `ω X y = G g y` with `y = (0, X.1 - g.2)` and with `y = (X.2 + g.1, 0)`: they give
`‖X.1 - g.2‖² = 0` and `‖X.2 + g.1‖² = 0`.
-/

namespace OMA.P_mo_371128

theorem uniq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (g X : V × V)
    (hX : ∀ y : V × V, inner ℝ X.1 y.2 - inner ℝ X.2 y.1 = inner ℝ g.1 y.1 + inner ℝ g.2 y.2) :
    X = (g.2, -g.1) := by
  have h1 := hX (0, X.1 - g.2)
  simp only [inner_zero_right, sub_zero, zero_add] at h1
  have e1 : inner ℝ (X.1 - g.2) (X.1 - g.2) = 0 := by
    rw [inner_sub_left]
    linarith
  have h2 := hX (X.2 + g.1, 0)
  simp only [inner_zero_right, zero_sub, add_zero] at h2
  have e2 : inner ℝ (X.2 + g.1) (X.2 + g.1) = 0 := by
    rw [inner_add_left]
    linarith
  have a1 : X.1 = g.2 := sub_eq_zero.mp (inner_self_eq_zero.mp e1)
  have a2 : X.2 = -g.1 := eq_neg_of_add_eq_zero_left (inner_self_eq_zero.mp e2)
  exact Prod.ext a1 a2

end OMA.P_mo_371128

theorem OMA.solution : type_of% @OMA.S_mo_371128.main := by
  intro V _ _
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    apply Prod.ext
    · simp
    · simp
  · intro x y
    rw [inner_neg_left]
    ring
  · intro x y
    simp only [Prod.neg_mk, neg_neg, inner_neg_left]
    ring
  · intro x y
    rw [inner_neg_neg]
    ring
  · intro α g hα
    constructor
    · intro y
      rw [hα y]
      simp only [Prod.neg_mk, neg_neg, inner_neg_left]
      ring
    · intro X hX
      have h := OMA.P_mo_371128.uniq g X (fun y => by rw [hX y, hα y])
      rw [h]
      simp
