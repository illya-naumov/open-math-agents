import OMAStatements.S_mo_237817

-- Problem: Vanishing of power of nilpotent operator $\mathrm{ad} \, \;e$ in different characteritics
-- Upstream: formal-conjectures statements/mo-237817.lean:0 (declaration OMA.S_mo_237817.main)
-- Credit: @illya-naumov (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Write `e` for the shift matrix and `L`, `R'` for left multiplication by `e` and right
multiplication by `-e`, as linear endomorphisms of the matrix algebra. Then `ad e = L + R'`, the
two maps commute, and the binomial theorem gives
`(ad e) ^ m = ∑ k, L ^ k * R' ^ (m - k) * (m choose k)`, where `L ^ k` is left multiplication by
`e ^ k` and `R' ^ j` is right multiplication by `(-e) ^ j`.

The entries of `e ^ k` are `1` exactly where `j = i + k`, so `e ^ k = 0` for `k ≥ n`, and
`e ^ (n - 1)` is the matrix unit `E (0, n - 1)`.

* `m = 2 n - 1`: in every term `k ≥ n` or `m - k ≥ n`, so the operator is zero.
* `m = 2 n - 2`: only `k = n - 1` survives. On `X = E (n - 1, 0)` (trace zero since `n ≥ 2`) it
  gives `± (2 n - 2 choose n - 1) • E (0, n - 1)`, which is not zero over the rationals.
* `m = p` over `ZMod p` with `p ≥ n` prime: the terms with `k ≥ n` or `p - k ≥ n` vanish as
  before, and for the others `0 < k < p`, so `p` divides the binomial coefficient.
-/

namespace OMA.P_mo_237817

open OMA.S_mo_237817

variable {R : Type} [CommRing R] {n : ℕ}

theorem shift_apply (i j : Fin n) :
    shift R n i j = if j.val = i.val + 1 then 1 else 0 := rfl

/-- The entries of the powers of the shift matrix. -/
theorem shift_pow_apply (k : ℕ) (i j : Fin n) :
    ((shift R n) ^ k) i j = if j.val = i.val + k then 1 else 0 := by
  induction k generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    by_cases h : i = j
    · subst h
      rw [if_pos rfl, if_pos (by omega)]
    · have h' : ¬ j.val = i.val + 0 := fun h' => h (Fin.ext (by omega))
      rw [if_neg h, if_neg h']
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    by_cases h : i.val + k < n
    · have e1 : (⟨i.val + k, h⟩ : Fin n).val = i.val + k := rfl
      have hmain : ((shift R n) ^ k) i ⟨i.val + k, h⟩ * shift R n ⟨i.val + k, h⟩ j =
          if j.val = i.val + (k + 1) then 1 else 0 := by
        rw [ih, if_pos e1, one_mul, shift_apply]
        by_cases hj : j.val = i.val + (k + 1)
        · rw [if_pos hj, if_pos (by rw [e1]; omega)]
        · rw [if_neg hj, if_neg (by rw [e1]; omega)]
      have hrest : ∀ l ∈ (Finset.univ : Finset (Fin n)), l ≠ ⟨i.val + k, h⟩ →
          ((shift R n) ^ k) i l * shift R n l j = 0 := by
        intro l _ hl
        have hl' : ¬ l.val = i.val + k := fun h' => hl (Fin.ext h')
        rw [ih, if_neg hl', zero_mul]
      rw [Finset.sum_eq_single (⟨i.val + k, h⟩ : Fin n) hrest
        (fun h' => absurd (Finset.mem_univ _) h'), hmain]
    · have hs : ∀ l ∈ (Finset.univ : Finset (Fin n)),
          ((shift R n) ^ k) i l * shift R n l j = 0 := by
        intro l _
        have hl' : ¬ l.val = i.val + k := by
          have := l.isLt
          omega
        rw [ih, if_neg hl', zero_mul]
      have hj : ¬ j.val = i.val + (k + 1) := by
        have := j.isLt
        omega
      rw [Finset.sum_eq_zero hs, if_neg hj]

theorem shift_pow_eq_zero {k : ℕ} (hk : n ≤ k) : (shift R n) ^ k = 0 := by
  ext i j
  have hj : ¬ j.val = i.val + k := by
    have := j.isLt
    omega
  rw [shift_pow_apply, if_neg hj]
  rfl

theorem neg_shift_pow_eq_zero {k : ℕ} (hk : n ≤ k) : (-(shift R n)) ^ k = 0 := by
  rw [neg_pow, shift_pow_eq_zero hk, mul_zero]

theorem mulLeft_pow (a : Matrix (Fin n) (Fin n) R) (k : ℕ) :
    (LinearMap.mulLeft R a) ^ k = LinearMap.mulLeft R (a ^ k) := by
  induction k with
  | zero => rw [pow_zero, pow_zero, LinearMap.mulLeft_one, Module.End.one_eq_id]
  | succ k ih =>
    rw [pow_succ (LinearMap.mulLeft R a) k, ih, pow_succ a k, LinearMap.mulLeft_mul,
      Module.End.mul_eq_comp]

theorem mulRight_pow (a : Matrix (Fin n) (Fin n) R) (k : ℕ) :
    (LinearMap.mulRight R a) ^ k = LinearMap.mulRight R (a ^ k) := by
  induction k with
  | zero => rw [pow_zero, pow_zero, LinearMap.mulRight_one, Module.End.one_eq_id]
  | succ k ih =>
    rw [pow_succ (LinearMap.mulRight R a) k, ih, pow_succ' a k, LinearMap.mulRight_mul,
      Module.End.mul_eq_comp]

/-- `ad e` is left multiplication by `e` plus right multiplication by `-e`. -/
theorem ad_eq (e : Matrix (Fin n) (Fin n) R) :
    ad e = ⇑(LinearMap.mulLeft R e + LinearMap.mulRight R (-e)) := by
  funext X
  simp [ad, sub_eq_add_neg]

theorem ad_iterate (e : Matrix (Fin n) (Fin n) R) (m : ℕ) (X : Matrix (Fin n) (Fin n) R) :
    (ad e)^[m] X = ((LinearMap.mulLeft R e + LinearMap.mulRight R (-e)) ^ m) X := by
  rw [ad_eq, Module.End.pow_apply]

/-- The binomial expansion of the powers of `ad e`. -/
theorem op_pow (e : Matrix (Fin n) (Fin n) R) (m : ℕ) :
    (LinearMap.mulLeft R e + LinearMap.mulRight R (-e)) ^ m =
      ∑ k ∈ Finset.range (m + 1),
        LinearMap.mulLeft R (e ^ k) * LinearMap.mulRight R ((-e) ^ (m - k)) *
          ((m.choose k : ℕ) : Module.End R (Matrix (Fin n) (Fin n) R)) := by
  rw [(LinearMap.commute_mulLeft_right (R := R) e (-e)).add_pow]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mulLeft_pow, mulRight_pow]

/-- `(ad e) ^ (2 n - 1) = 0` over any commutative ring. -/
theorem ad_pow_eq_zero (X : Matrix (Fin n) (Fin n) R) :
    (ad (shift R n))^[2 * n - 1] X = 0 := by
  have hterm : ∀ k ∈ Finset.range (2 * n - 1 + 1),
      LinearMap.mulLeft R ((shift R n) ^ k) *
        LinearMap.mulRight R ((-(shift R n)) ^ (2 * n - 1 - k)) *
          (((2 * n - 1).choose k : ℕ) : Module.End R (Matrix (Fin n) (Fin n) R)) = 0 := by
    intro k hk
    by_cases h : n ≤ k
    · rw [shift_pow_eq_zero h, LinearMap.mulLeft_zero_eq_zero, zero_mul, zero_mul]
    · have h' : n ≤ 2 * n - 1 - k := by
        have := Finset.mem_range.mp hk
        omega
      rw [neg_shift_pow_eq_zero h', LinearMap.mulRight_zero_eq_zero, mul_zero, zero_mul]
  rw [ad_iterate, op_pow, Finset.sum_eq_zero hterm, LinearMap.zero_apply]

/-- `(ad e) ^ p = 0` over `ZMod p` when `p ≥ n` is prime. -/
theorem ad_pow_prime_eq_zero {p : ℕ} (hp : p.Prime) (hn : n ≤ p)
    (X : Matrix (Fin n) (Fin n) (ZMod p)) :
    (ad (shift (ZMod p) n))^[p] X = 0 := by
  have hterm : ∀ k ∈ Finset.range (p + 1),
      LinearMap.mulLeft (ZMod p) ((shift (ZMod p) n) ^ k) *
        LinearMap.mulRight (ZMod p) ((-(shift (ZMod p) n)) ^ (p - k)) *
          ((p.choose k : ℕ) : Module.End (ZMod p) (Matrix (Fin n) (Fin n) (ZMod p))) = 0 := by
    intro k hk
    by_cases h : n ≤ k
    · rw [shift_pow_eq_zero h, LinearMap.mulLeft_zero_eq_zero, zero_mul, zero_mul]
    · by_cases h' : n ≤ p - k
      · rw [neg_shift_pow_eq_zero h', LinearMap.mulRight_zero_eq_zero, mul_zero, zero_mul]
      · have hk0 : k ≠ 0 := by omega
        have hkp : k < p := by omega
        have hdvd : p ∣ p.choose k := hp.dvd_choose_self hk0 hkp
        have hz : ((p.choose k : ℕ) :
            Module.End (ZMod p) (Matrix (Fin n) (Fin n) (ZMod p))) = 0 := by
          refine LinearMap.ext fun Y => ?_
          rw [Module.End.natCast_apply, LinearMap.zero_apply, ← Nat.cast_smul_eq_nsmul (ZMod p),
            (ZMod.natCast_eq_zero_iff _ _).mpr hdvd, zero_smul]
        rw [hz, mul_zero]
  rw [ad_iterate, op_pow, Finset.sum_eq_zero hterm, LinearMap.zero_apply]

/-- `(ad e) ^ (2 n - 2)` does not vanish on the trace-zero matrix unit `E (n - 1, 0)`. -/
theorem exists_ad_pow_ne_zero (hn : 2 ≤ n) :
    ∃ X : Matrix (Fin n) (Fin n) ℚ, X.trace = 0 ∧ (ad (shift ℚ n))^[2 * n - 2] X ≠ 0 := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨n - 1, by omega⟩
  have hne : i1 ≠ i0 := by
    intro h
    have h' : n - 1 = 0 := congrArg Fin.val h
    omega
  have hpow : (shift ℚ n) ^ (n - 1) = Matrix.single i0 i1 1 := by
    ext a b
    rw [shift_pow_apply, Matrix.single_apply]
    by_cases h : b.val = a.val + (n - 1)
    · have ha : i0 = a := Fin.ext (by
        show 0 = a.val
        have := b.isLt
        omega)
      have hb : i1 = b := Fin.ext (by
        show n - 1 = b.val
        have := b.isLt
        omega)
      rw [if_pos h, if_pos ⟨ha, hb⟩]
    · have h2 : ¬ (i0 = a ∧ i1 = b) := by
        rintro ⟨ha, hb⟩
        apply h
        rw [← ha, ← hb]
        show n - 1 = 0 + (n - 1)
        omega
      rw [if_neg h, if_neg h2]
  have key : Matrix.single i0 i1 (1 : ℚ) * Matrix.single i1 i0 1 * Matrix.single i0 i1 1 =
      Matrix.single i0 i1 1 := by
    rw [Matrix.single_mul_single_same, Matrix.single_mul_single_same, mul_one, mul_one]
  have hneg : (-(shift ℚ n)) ^ (n - 1) = Matrix.single i0 i1 1 ∨
      (-(shift ℚ n)) ^ (n - 1) = -Matrix.single i0 i1 1 := by
    rw [neg_pow, hpow]
    rcases neg_one_pow_eq_or (Matrix (Fin n) (Fin n) ℚ) (n - 1) with h | h
    · left
      rw [h, one_mul]
    · right
      rw [h, neg_one_mul]
  have hC : (0 : ℚ) < ((2 * n - 2).choose (n - 1) : ℚ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hval : ((2 * n - 2).choose (n - 1)) • Matrix.single i0 i1 (1 : ℚ) ≠ 0 := by
    intro h0
    have h1 := congrFun (congrFun h0 i0) i1
    rw [Matrix.smul_apply, Matrix.single_apply_same, Matrix.zero_apply, nsmul_eq_mul, mul_one]
      at h1
    exact hC.ne' h1
  refine ⟨Matrix.single i1 i0 1, Matrix.trace_single_eq_of_ne i1 i0 1 hne, ?_⟩
  have hrest : ∀ k ∈ Finset.range (2 * n - 2 + 1), k ≠ n - 1 →
      LinearMap.mulLeft ℚ ((shift ℚ n) ^ k) *
        LinearMap.mulRight ℚ ((-(shift ℚ n)) ^ (2 * n - 2 - k)) *
          (((2 * n - 2).choose k : ℕ) : Module.End ℚ (Matrix (Fin n) (Fin n) ℚ)) = 0 := by
    intro k hk hkn
    by_cases h : n ≤ k
    · rw [shift_pow_eq_zero h, LinearMap.mulLeft_zero_eq_zero, zero_mul, zero_mul]
    · have h' : n ≤ 2 * n - 2 - k := by
        have := Finset.mem_range.mp hk
        omega
      rw [neg_shift_pow_eq_zero h', LinearMap.mulRight_zero_eq_zero, mul_zero, zero_mul]
  have hsub : 2 * n - 2 - (n - 1) = n - 1 := by omega
  rw [ad_iterate, op_pow, Finset.sum_eq_single (n - 1) hrest
    (fun h => absurd (Finset.mem_range.mpr (by omega)) h), hsub, hpow,
    Module.End.mul_apply, Module.End.mul_apply, Module.End.natCast_apply,
    LinearMap.mulRight_apply, LinearMap.mulLeft_apply]
  rcases hneg with hN | hN
  · rw [hN, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, key]
    exact hval
  · rw [hN, Matrix.mul_neg, Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul,
      ← Matrix.mul_assoc, key, neg_ne_zero]
    exact hval

end OMA.P_mo_237817

theorem OMA.solution : type_of% @OMA.S_mo_237817.main := by
  refine ⟨fun n hn => ⟨fun X _ => OMA.P_mo_237817.ad_pow_eq_zero X,
    OMA.P_mo_237817.exists_ad_pow_ne_zero hn⟩,
    fun n p _ hp hnp X _ => OMA.P_mo_237817.ad_pow_prime_eq_zero hp hnp X⟩
