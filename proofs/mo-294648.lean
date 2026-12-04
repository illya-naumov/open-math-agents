import OMAStatements.S_mo_294648

-- Problem: Representing meet-semilattices with vector spaces of specified dimensions
-- Upstream: formal-conjectures statements/mo-294648.lean:0 (declaration OMA.S_mo_294648.main)
-- Credit: @illya-naumov (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
A meet-preserving family on the Boolean lattice of subsets of `Fin 4` is determined by the four
subspaces `A, B, C, D` attached to the coatoms, and the dimension function is the corank function
of that arrangement. We use the dimension function coming from the standard polymatroid that
violates Ingleton's inequality: `4` on the top, `2` on the coatoms, `1` on the two-element sets
except `0` on `{0, 1}`, and `0` below.

It is monotone and satisfies the modular inequality (a finite check), but it has no
representation: `A, B, C, D` would be planes with `A ∩ C`, `A ∩ D`, `B ∩ C`, `B ∩ D`, `A ∩ B` lines,
`C ∩ D = 0` and all triple intersections `0`. Then `A = (A ∩ C) + (A ∩ D)`, `B = (B ∩ C) + (B ∩ D)`,
`C = (A ∩ C) + (B ∩ C)`, `D = (A ∩ D) + (B ∩ D)`, so `A + B = C + D` has dimension `4`, which forces
`A ∩ B = 0`.
-/

namespace OMA.P_mo_294648

/-- The dimension function. -/
def n (a : Finset (Fin 4)) : ℕ :=
  if a = Finset.univ then 4 else if a.card = 3 then 2
  else if a.card = 2 then (if a = {0, 1} then 0 else 1) else 0

set_option maxRecDepth 100000 in
theorem n_mono : ∀ a b : Finset (Fin 4), a ⊆ b → n a ≤ n b := by decide

set_option maxRecDepth 100000 in
theorem n_super : ∀ a b : Finset (Fin 4), n a + n b ≤ n (a ∪ b) + n (a ∩ b) := by decide

theorem sup_eq_of_finrank {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    (X Y Z : Submodule K E) [FiniteDimensional K X] [FiniteDimensional K Y]
    [FiniteDimensional K Z] (hX : X ≤ Z) (hY : Y ≤ Z)
    (h0 : Module.finrank K ↥(X ⊓ Y) = 0)
    (hd : Module.finrank K Z ≤ Module.finrank K X + Module.finrank K Y) : X ⊔ Y = Z := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq X Y
  exact Submodule.eq_of_le_of_finrank_le (sup_le hX hY) (by omega)

theorem no_rep (K : Type*) [Field K] (E : Type*) [AddCommGroup E] [Module K E]
    (V : Finset (Fin 4) → Submodule K E) (hfd : ∀ a, FiniteDimensional K (V a))
    (hdim : ∀ a, Module.finrank K (V a) = n a) (hinf : ∀ a b, V (a ⊓ b) = V a ⊓ V b) :
    False := by
  have eAC : ({1, 2, 3} : Finset (Fin 4)) ⊓ {0, 1, 3} = {1, 3} := by decide
  have eAD : ({1, 2, 3} : Finset (Fin 4)) ⊓ {0, 1, 2} = {1, 2} := by decide
  have eBC : ({0, 2, 3} : Finset (Fin 4)) ⊓ {0, 1, 3} = {0, 3} := by decide
  have eBD : ({0, 2, 3} : Finset (Fin 4)) ⊓ {0, 1, 2} = {0, 2} := by decide
  have eAB : ({1, 2, 3} : Finset (Fin 4)) ⊓ {0, 2, 3} = {2, 3} := by decide
  have eCD : ({0, 1, 3} : Finset (Fin 4)) ⊓ {0, 1, 2} = {0, 1} := by decide
  have ePQ : ({1, 3} : Finset (Fin 4)) ⊓ {1, 2} = {1} := by decide
  have eST : ({0, 3} : Finset (Fin 4)) ⊓ {0, 2} = {0} := by decide
  have ePS : ({1, 3} : Finset (Fin 4)) ⊓ {0, 3} = {3} := by decide
  have eQT : ({1, 2} : Finset (Fin 4)) ⊓ {0, 2} = {2} := by decide
  have hP : V {1, 3} = V {1, 2, 3} ⊓ V {0, 1, 3} := by rw [← hinf, eAC]
  have hQ : V {1, 2} = V {1, 2, 3} ⊓ V {0, 1, 2} := by rw [← hinf, eAD]
  have hS : V {0, 3} = V {0, 2, 3} ⊓ V {0, 1, 3} := by rw [← hinf, eBC]
  have hT : V {0, 2} = V {0, 2, 3} ⊓ V {0, 1, 2} := by rw [← hinf, eBD]
  have hAB : V {2, 3} = V {1, 2, 3} ⊓ V {0, 2, 3} := by rw [← hinf, eAB]
  have hCD : V {0, 1} = V {0, 1, 3} ⊓ V {0, 1, 2} := by rw [← hinf, eCD]
  have hPQ : V {1} = V {1, 3} ⊓ V {1, 2} := by rw [← hinf, ePQ]
  have hST : V {0} = V {0, 3} ⊓ V {0, 2} := by rw [← hinf, eST]
  have hPS : V {3} = V {1, 3} ⊓ V {0, 3} := by rw [← hinf, ePS]
  have hQT : V {2} = V {1, 2} ⊓ V {0, 2} := by rw [← hinf, eQT]
  have dA : Module.finrank K (V {1, 2, 3}) = 2 := by rw [hdim]; decide
  have dB : Module.finrank K (V {0, 2, 3}) = 2 := by rw [hdim]; decide
  have dC : Module.finrank K (V {0, 1, 3}) = 2 := by rw [hdim]; decide
  have dD : Module.finrank K (V {0, 1, 2}) = 2 := by rw [hdim]; decide
  have dP : Module.finrank K (V {1, 3}) = 1 := by rw [hdim]; decide
  have dQ : Module.finrank K (V {1, 2}) = 1 := by rw [hdim]; decide
  have dS : Module.finrank K (V {0, 3}) = 1 := by rw [hdim]; decide
  have dT : Module.finrank K (V {0, 2}) = 1 := by rw [hdim]; decide
  have dAB : Module.finrank K (V {2, 3}) = 1 := by rw [hdim]; decide
  have dCD : Module.finrank K (V {0, 1}) = 0 := by rw [hdim]; decide
  have d0 : Module.finrank K (V {0}) = 0 := by rw [hdim]; decide
  have d1 : Module.finrank K (V {1}) = 0 := by rw [hdim]; decide
  have d2 : Module.finrank K (V {2}) = 0 := by rw [hdim]; decide
  have d3 : Module.finrank K (V {3}) = 0 := by rw [hdim]; decide
  have s1 : V {1, 3} ⊔ V {1, 2} = V {1, 2, 3} :=
    sup_eq_of_finrank _ _ _ ((le_of_eq hP).trans inf_le_left) ((le_of_eq hQ).trans inf_le_left)
      (by rw [← hPQ]; exact d1) (by omega)
  have s2 : V {0, 3} ⊔ V {0, 2} = V {0, 2, 3} :=
    sup_eq_of_finrank _ _ _ ((le_of_eq hS).trans inf_le_left) ((le_of_eq hT).trans inf_le_left)
      (by rw [← hST]; exact d0) (by omega)
  have s3 : V {1, 3} ⊔ V {0, 3} = V {0, 1, 3} :=
    sup_eq_of_finrank _ _ _ ((le_of_eq hP).trans inf_le_right) ((le_of_eq hS).trans inf_le_right)
      (by rw [← hPS]; exact d3) (by omega)
  have s4 : V {1, 2} ⊔ V {0, 2} = V {0, 1, 2} :=
    sup_eq_of_finrank _ _ _ ((le_of_eq hQ).trans inf_le_right) ((le_of_eq hT).trans inf_le_right)
      (by rw [← hQT]; exact d2) (by omega)
  have h5 := Submodule.finrank_sup_add_finrank_inf_eq (V {0, 1, 3}) (V {0, 1, 2})
  rw [← hCD] at h5
  have h6 : V {1, 2, 3} ⊔ V {0, 2, 3} = V {0, 1, 3} ⊔ V {0, 1, 2} := by
    rw [← s1, ← s2, ← s3, ← s4, sup_sup_sup_comm]
  have h7 := Submodule.finrank_sup_add_finrank_inf_eq (V {1, 2, 3}) (V {0, 2, 3})
  rw [h6, ← hAB] at h7
  omega

end OMA.P_mo_294648

theorem OMA.solution : type_of% @OMA.S_mo_294648.main := by
  intro K _
  refine ⟨OMA.P_mo_294648.n, fun a b hab => OMA.P_mo_294648.n_mono a b hab,
    fun a b => OMA.P_mo_294648.n_super a b, ?_⟩
  intro E _ _
  rintro ⟨V, hfd, hdim, hinf⟩
  exact OMA.P_mo_294648.no_rep K E V hfd hdim hinf
