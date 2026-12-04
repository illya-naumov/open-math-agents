import OMAStatements.S_mo_421740

-- Problem: Descending chain condition on finitely generated ideals and coherent rings
-- Upstream: formal-conjectures statements/mo-421740.lean:0 (declaration OMA.S_mo_421740.main)
-- Credit: @illya-naumov (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
The statement is false. Counterexample: the trivial square-zero extension `R = ℚ ⊕ M` with
`M = ℕ → ℚ`.

* An element with nonzero first component is a unit, so a proper ideal `K` lies in the square-zero
  part, and there `r * x = r.fst • x`. Hence the `R`-span of finitely many elements of `K` is their
  `ℚ`-span: a finitely generated proper ideal is a finite-dimensional `ℚ`-subspace of `R`.
* A descending chain of finitely generated ideals is either constantly `⊤` or, from some index
  on, a descending chain of subspaces of a finite-dimensional space, which stabilizes.
* `R` is not Artinian: the ideals `J n = {(0, v) | v i = 0 for i < n}` strictly decrease.
-/

namespace OMA.P_mo_421740

/-- The ring `ℚ ⊕ (ℕ → ℚ)` with the second summand of square zero. -/
abbrev Rx : Type := TrivSqZeroExt ℚ (ℕ → ℚ)

theorem fst_eq_zero_of_mem {K : Ideal Rx} (hK : K ≠ ⊤) {x : Rx} (hx : x ∈ K) : x.fst = 0 := by
  by_contra h
  have hu : IsUnit x := TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr h)
  exact hK (Ideal.eq_top_of_isUnit_mem K hx hu)

theorem mul_eq_smul (r x : Rx) (hx : x.fst = 0) : r * x = r.fst • x := by
  apply TrivSqZeroExt.ext
  · simp [hx]
  · simp [hx]

theorem finite_of_fg {K : Ideal Rx} (hfg : K.FG) (hK : K ≠ ⊤) :
    Module.Finite ℚ ↥(K.restrictScalars ℚ) := by
  obtain ⟨S, hS⟩ := hfg
  have hle : K.restrictScalars ℚ ≤ Submodule.span ℚ (S : Set Rx) := by
    intro x hx
    have hxK : x ∈ K := hx
    have hx' : x ∈ Ideal.span (S : Set Rx) := by
      rw [hS]
      exact hxK
    refine Submodule.span_induction (p := fun y _ => y ∈ Submodule.span ℚ (S : Set Rx))
      (fun s hs => Submodule.subset_span hs) (Submodule.zero_mem _)
      (fun y z _ _ hy hz => Submodule.add_mem _ hy hz) ?_ hx'
    intro r y hy hyS
    have hyK : y ∈ K := by
      rw [← hS]
      exact hy
    rw [smul_eq_mul, mul_eq_smul r y (fst_eq_zero_of_mem hK hyK)]
    exact Submodule.smul_mem _ _ hyS
  exact Submodule.finiteDimensional_of_le hle

theorem chain_stabilizes (W : ℕ → Submodule ℚ Rx) (hW : Antitone W)
    (hfin : Module.Finite ℚ ↥(W 0)) : ∃ n, ∀ m, n ≤ m → W m = W n := by
  obtain ⟨n, hn⟩ := IsArtinian.monotone_stabilizes (R := ℚ) (M := ↥(W 0))
    ⟨fun n => OrderDual.toDual (Submodule.comap (W 0).subtype (W n)),
      fun a b hab => Submodule.comap_mono (hW hab)⟩
  refine ⟨n, fun m hm => ?_⟩
  have h1 : Submodule.comap (W 0).subtype (W n) = Submodule.comap (W 0).subtype (W m) :=
    hn m hm
  have h2 := congrArg (Submodule.map (W 0).subtype) h1
  rw [Submodule.map_comap_subtype, Submodule.map_comap_subtype,
    inf_eq_right.mpr (hW (Nat.zero_le n)), inf_eq_right.mpr (hW (Nat.zero_le m))] at h2
  exact h2.symm

theorem dcc_fg (I : ℕ → Ideal Rx) (hI : Antitone I) (hfg : ∀ n, (I n).FG) :
    ∃ n, ∀ m ≥ n, I m = I n := by
  by_cases h : ∀ n, I n = ⊤
  · exact ⟨0, fun m _ => by rw [h m, h 0]⟩
  · push Not at h
    obtain ⟨N, hN⟩ := h
    have hfin : Module.Finite ℚ ↥((I N).restrictScalars ℚ) := finite_of_fg (hfg N) hN
    obtain ⟨n₀, hn₀⟩ := chain_stabilizes (fun n => (I (N + n)).restrictScalars ℚ)
      (fun a b hab x hx => hI (Nat.add_le_add_left hab N) hx) hfin
    refine ⟨N + n₀, fun m hm => ?_⟩
    have h1 : (I (N + (m - N))).restrictScalars ℚ = (I (N + n₀)).restrictScalars ℚ :=
      hn₀ (m - N) (by omega)
    have e : N + (m - N) = m := by omega
    rw [e] at h1
    apply Submodule.ext
    intro x
    exact Iff.of_eq (congrArg (fun W : Submodule ℚ Rx => x ∈ W) h1)

/-- The elements of the square-zero part whose first `n` coordinates vanish. -/
def J (n : ℕ) : Ideal Rx where
  carrier := {x | x.fst = 0 ∧ ∀ i < n, x.snd i = 0}
  zero_mem' := ⟨rfl, fun _ _ => rfl⟩
  add_mem' := by
    intro a b ha hb
    refine ⟨?_, fun i hi => ?_⟩
    · rw [TrivSqZeroExt.fst_add, ha.1, hb.1, add_zero]
    · rw [TrivSqZeroExt.snd_add, Pi.add_apply, ha.2 i hi, hb.2 i hi, add_zero]
  smul_mem' := by
    intro c x hx
    refine ⟨?_, fun i hi => ?_⟩
    · rw [smul_eq_mul, TrivSqZeroExt.fst_mul, hx.1, mul_zero]
    · rw [smul_eq_mul, mul_eq_smul c x hx.1, TrivSqZeroExt.snd_smul, Pi.smul_apply, hx.2 i hi,
        smul_zero]

theorem J_anti : Antitone J :=
  fun _ _ hab _ hx => ⟨hx.1, fun i hi => hx.2 i (lt_of_lt_of_le hi hab)⟩

theorem single_mem (n : ℕ) : (TrivSqZeroExt.inr (Pi.single n (1 : ℚ)) : Rx) ∈ J n := by
  refine ⟨rfl, fun i hi => ?_⟩
  show (Pi.single n (1 : ℚ) : ℕ → ℚ) i = 0
  exact Pi.single_eq_of_ne (ne_of_lt hi) 1

theorem single_not_mem (n : ℕ) : (TrivSqZeroExt.inr (Pi.single n (1 : ℚ)) : Rx) ∉ J (n + 1) := by
  intro h
  have h1 : (Pi.single n (1 : ℚ) : ℕ → ℚ) n = 0 := h.2 n (Nat.lt_succ_self n)
  rw [Pi.single_eq_same] at h1
  exact one_ne_zero h1

theorem not_artinian : ¬ IsArtinianRing Rx := by
  intro h
  obtain ⟨n, hn⟩ := IsArtinian.monotone_stabilizes (R := Rx) (M := Rx)
    ⟨fun n => OrderDual.toDual (J n), fun a b hab => J_anti hab⟩
  have h1 : J n = J (n + 1) := hn (n + 1) (Nat.le_succ n)
  have hmem := single_mem n
  rw [h1] at hmem
  exact single_not_mem n hmem

end OMA.P_mo_421740

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_421740.main) := by
  intro h
  exact OMA.P_mo_421740.not_artinian (h OMA.P_mo_421740.Rx OMA.P_mo_421740.dcc_fg)
