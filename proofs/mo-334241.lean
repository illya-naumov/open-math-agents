import OMAStatements.S_mo_334241

-- Problem: mo-334241
-- Upstream: formal-conjectures statements/mo-334241.lean:0 (declaration OMA.S_mo_334241.main)
-- Credit: @illya-naumov (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
An element of `I` that vanishes modulo `(h)` is a multiple `y * h` of `h`, and then
`y * h ∈ I` says exactly that `y` lies in the colon ideal `I : h`; the converse is the same
computation read backwards.
-/

theorem OMA.solution : type_of% @OMA.S_mo_334241.main := by
  intro R _ I h
  ext x
  constructor
  · rintro ⟨hxI, hx0⟩
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq_zero_iff_mem.mp hx0)
    refine ⟨y, Submodule.mem_colon_singleton.mpr ?_, ?_⟩
    · rw [smul_eq_mul, hy]
      exact hxI
    · rw [← hy, mul_comm]
  · rintro ⟨y, hy, rfl⟩
    have hyI : y * h ∈ I := by
      have := Submodule.mem_colon_singleton.mp hy
      rwa [smul_eq_mul] at this
    refine ⟨?_, ?_⟩
    · rw [mul_comm]
      exact hyI
    · exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton'.mpr ⟨y, mul_comm y h⟩)
