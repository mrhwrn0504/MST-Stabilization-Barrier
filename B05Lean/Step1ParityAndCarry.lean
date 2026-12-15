/-!
# B05Lean.Step1ParityAndCarry
Compact Lean 4.36.0 formalization (zero dependencies, zero `sorry`) of Step 1 (S239-S242):
  1. `batch_legendre_carry_cancellation`: `(x * (2^n - 1)) / 2^n = x - 1` for `1 ≤ x < 2^n`.
  2. `popcount_double`, `popcount_double_succ`, `tmSign_pair_cancel`,
     `tmSign_three_consec_bound`, `tmSign_interval_witness`: dyadic equations & interval bound `2`.
  3. `tmTable_bit`: exactness of the `5b`-step Thue-Morse lookup table `P_k` for all `j < 2^k`.
  4. `mul_free_affine_tail_freeze`: tail stabilization of multiplication-free variable-divisor floor.
-/

namespace B05Lean

/-- S242-B: Exact Batch-Legendre carry-cancellation identity. -/
theorem batch_legendre_carry_cancellation (n x : Nat)
    (hx1 : 0 < x) (hx2 : x < 2 ^ n) :
    (x * (2 ^ n - 1)) / 2 ^ n = x - 1 := by
  have hpow : 0 < 2 ^ n := Nat.pow_pos (by decide : 0 < 2)
  have hmul : x * (2 ^ n - 1) + x = (x - 1) * 2 ^ n + 2 ^ n := by
    calc x * (2 ^ n - 1) + x
        = x * (2 ^ n - 1 + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ = ((x - 1) + 1) * 2 ^ n := by rw [Nat.sub_add_cancel hpow, Nat.sub_add_cancel hx1]
      _ = (x - 1) * 2 ^ n + 2 ^ n := by rw [Nat.add_mul, Nat.one_mul]
  have hid : x * (2 ^ n - 1) = (2 ^ n - x) + (x - 1) * 2 ^ n := by omega
  rw [hid, Nat.add_mul_div_right _ _ hpow, Nat.div_eq_of_lt (Nat.sub_lt hpow hx1), Nat.zero_add]

/-- Binary digit sum `s_2(x)`. -/
def popcount (x : Nat) : Nat :=
  if hx : x = 0 then 0 else (x % 2) + popcount (x / 2)
termination_by x
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by decide)

theorem popcount_zero : popcount 0 = 0 := by rw [popcount]; simp

theorem popcount_double (x : Nat) : popcount (2 * x) = popcount x := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [popcount]; simp [show 2 * x ≠ 0 by omega, Nat.mul_mod_right, Nat.mul_div_right _ (by decide : 0 < 2)]

theorem popcount_double_succ (x : Nat) : popcount (2 * x + 1) = popcount x + 1 := by
  rw [popcount]
  simp [show (2 * x + 1) % 2 = 1 by omega, show (2 * x + 1) / 2 = x by omega]
  omega

/-- Thue-Morse sign `(-1)^{s_2(x)}`. -/
def tmSign (x : Nat) : Int := if popcount x % 2 = 0 then 1 else -1

theorem tmSign_pair_cancel (k : Nat) : tmSign (2 * k) + tmSign (2 * k + 1) = 0 := by
  unfold tmSign; rw [popcount_double, popcount_double_succ]
  by_cases h : popcount k % 2 = 0 <;> simp [h, show (popcount k + 1) % 2 = 0 ↔ popcount k % 2 ≠ 0 by omega]

/-- S239-A: Sum of any 3 consecutive Thue-Morse signs has absolute value 1. -/
theorem tmSign_three_consec_bound (x : Nat) :
    tmSign x + tmSign (x + 1) + tmSign (x + 2) = 1 ∨
    tmSign x + tmSign (x + 1) + tmSign (x + 2) = -1 := by
  have hval : ∀ y, tmSign y = 1 ∨ tmSign y = -1 := fun y => by unfold tmSign; split <;> simp
  by_cases hpar : x % 2 = 0
  · have hpair : tmSign x + tmSign (x + 1) = 0 := by
      rw [show x = 2 * (x / 2) by omega]; exact tmSign_pair_cancel (x / 2)
    rw [hpair, Int.zero_add]; exact hval (x + 2)
  · have hpair : tmSign (x + 1) + tmSign (x + 2) = 0 := by
      rw [show x + 1 = 2 * ((x + 1) / 2) by omega, show x + 2 = 2 * ((x + 1) / 2) + 1 by omega]
      exact tmSign_pair_cancel ((x + 1) / 2)
    rw [Int.add_assoc, hpair, Int.add_zero]; exact hval x

/-- Tightness witness on `[1, 3)` for the interval Thue-Morse bound `2`. -/
theorem tmSign_interval_witness : tmSign 1 + tmSign 2 = -2 := by
  have hp1 : popcount 1 = 1 := by simpa [popcount_zero] using popcount_double_succ 0
  have hp2 : popcount 2 = 1 := by simpa [hp1] using popcount_double 1
  unfold tmSign; simp [hp1, hp2]

/-- S242: `5b`-step Thue-Morse lookup table `P_k`. -/
def tmTable : Nat → Nat
  | 0 => 0
  | k + 1 => let u := 2 ^ (2 ^ k); tmTable k + u * ((u - 1) - tmTable k)

theorem tmTable_lt (k : Nat) : tmTable k < 2 ^ (2 ^ k) := by
  induction k with
  | zero => decide
  | succ k ih =>
      dsimp [tmTable]
      have hu : 0 < 2 ^ (2 ^ k) := Nat.pow_pos (by decide : 0 < 2)
      have hpow : 2 ^ (2 ^ (k + 1)) = 2 ^ (2 ^ k) * 2 ^ (2 ^ k) := by
        rw [Nat.pow_succ, Nat.pow_mul]; simp [Nat.pow_two]
      have hmul : 2 ^ (2 ^ k) * (2 ^ (2 ^ k) - 1 - tmTable k) ≤ 2 ^ (2 ^ k) * (2 ^ (2 ^ k) - 1) :=
        Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      have hprod : 2 ^ (2 ^ k) * (2 ^ (2 ^ k) - 1) + 2 ^ (2 ^ k) = 2 ^ (2 ^ k) * 2 ^ (2 ^ k) := by
        calc 2 ^ (2 ^ k) * (2 ^ (2 ^ k) - 1) + 2 ^ (2 ^ k)
            = 2 ^ (2 ^ k) * (2 ^ (2 ^ k) - 1 + 1) := by rw [Nat.mul_add, Nat.mul_one]
          _ = 2 ^ (2 ^ k) * 2 ^ (2 ^ k) := by rw [Nat.sub_add_cancel hu]
      omega

private theorem popcount_pow2_add (k j : Nat) (hj : j < 2 ^ k) :
    popcount (2 ^ k + j) = 1 + popcount j := by
  induction k generalizing j with
  | zero => rw [show j = 0 by omega]; simpa [popcount_zero] using popcount_double_succ 0
  | succ k ih =>
      have hdiv : (2 ^ (k + 1) + j) / 2 = 2 ^ k + j / 2 := by rw [Nat.pow_succ]; omega
      have hmod : (2 ^ (k + 1) + j) % 2 = j % 2 := by rw [Nat.pow_succ]; omega
      have hne : 2 ^ (k + 1) + j ≠ 0 := by omega
      have hj_div : j / 2 < 2 ^ k := by rw [Nat.pow_succ] at hj; omega
      by_cases hj0 : j = 0
      · subst hj0
        have hmod0 : 2 ^ (k + 1) % 2 = 0 := by rw [Nat.pow_succ, Nat.mul_mod_left]
        have hdiv0 : 2 ^ (k + 1) / 2 = 2 ^ k := by rw [Nat.pow_succ, Nat.mul_div_cancel _ (by decide : 0 < 2)]
        rw [Nat.add_zero, popcount]; simp [hmod0, hdiv0]
        simpa [popcount_zero] using ih 0 (Nat.pow_pos (by decide : 0 < 2))
      · have hpj : popcount j = j % 2 + popcount (j / 2) := by rw [popcount]; simp [hj0]
        rw [popcount]; simp [hmod, hdiv, ih (j / 2) hj_div]; omega

private theorem div_complement_eq {m d a : Nat} (hd : 0 < d) (_hm : 0 < m) (ha : a < m * d) :
    (m * d - 1 - a) / d = m - 1 - a / d := by
  have hdivmod : a = d * (a / d) + a % d := (Nat.div_add_mod a d).symm
  have hr : a % d < d := Nat.mod_lt a hd
  have hq : a / d < m := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact ha)
  have hsum : d * (m - 1 - a / d) + d * (a / d) + d = m * d := by
    calc d * (m - 1 - a / d) + d * (a / d) + d
        = d * (m - 1 - a / d + a / d) + d * 1 := by rw [← Nat.mul_add, Nat.mul_one]
      _ = d * (m - 1 - a / d + a / d + 1) := by rw [← Nat.mul_add]
      _ = d * m := by rw [show m - 1 - a / d + a / d + 1 = m by omega]
      _ = m * d := Nat.mul_comm d m
  have hrem : m * d - 1 - a = d * (m - 1 - a / d) + (d - 1 - a % d) := by omega
  have hlt : d - 1 - a % d < d := by omega
  rw [hrem, Nat.mul_add_div hd, Nat.div_eq_of_lt hlt, Nat.add_zero]

/-- Every bit `j < 2^k` of `tmTable k` equals `popcount j % 2`. -/
theorem tmTable_bit (k j : Nat) (hj : j < 2 ^ k) :
    (tmTable k / 2 ^ j) % 2 = popcount j % 2 := by
  induction k generalizing j with
  | zero => rw [show j = 0 by omega]; simp [tmTable, popcount_zero]
  | succ k ih =>
      dsimp [tmTable]
      let u := 2 ^ (2 ^ k)
      change (tmTable k + u * (u - 1 - tmTable k)) / 2 ^ j % 2 = popcount j % 2
      have hlt : tmTable k < u := tmTable_lt k
      by_cases hlow : j < 2 ^ k
      · have hdiv : u = 2 ^ j * 2 ^ (2 ^ k - j) := by dsimp [u]; rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hlow)]
        have h2d : ∃ m, 2 ^ (2 ^ k - j) = 2 * m := by
          let e := 2 ^ k - j - 1
          exact ⟨2 ^ e, by rw [show 2 ^ k - j = e + 1 by omega, Nat.pow_succ, Nat.mul_comm]⟩
        rcases h2d with ⟨m, hm⟩
        rw [hdiv, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < 2)), hm, Nat.mul_assoc, Nat.add_mul_mod_self_left]
        exact ih j hlow
      · let j' := j - 2 ^ k
        have hj' : j' < 2 ^ k := by rw [Nat.pow_succ] at hj; omega
        have hj_eq : j = 2 ^ k + j' := by omega
        have hu_eq : u = 2 ^ (2 ^ k - j') * 2 ^ j' := by
          dsimp [u]; rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hj')]
        have hdiv_base : (tmTable k + u * (u - 1 - tmTable k)) / 2 ^ j = (u - 1 - tmTable k) / 2 ^ j' := by
          rw [hj_eq, Nat.pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < 2)), Nat.div_eq_of_lt hlt, Nat.zero_add]
        rw [hdiv_base, hu_eq, div_complement_eq (Nat.pow_pos (by decide : 0 < 2)) (Nat.pow_pos (by decide : 0 < 2)) (hu_eq ▸ hlt)]
        have hodd : (2 ^ (2 ^ k - j') - 1) % 2 = 1 := by
          let e := 2 ^ k - j' - 1
          have he : 2 ^ k - j' = e + 1 := by omega
          have hpow2 : 2 ^ (2 ^ k - j') = 2 * 2 ^ e := by rw [he, Nat.pow_succ, Nat.mul_comm]
          rw [hpow2]
          have : 0 < 2 ^ e := Nat.pow_pos (by decide : 0 < 2)
          omega
        have hq_le : tmTable k / 2 ^ j' ≤ 2 ^ (2 ^ k - j') - 1 := by
          have : tmTable k / 2 ^ j' < 2 ^ (2 ^ k - j') := by
            rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0 < 2)), ← hu_eq]; exact hlt
          omega
        rw [show (2 ^ (2 ^ k - j') - 1 - tmTable k / 2 ^ j') % 2 = (1 + (tmTable k / 2 ^ j') % 2) % 2 by omega]
        rw [ih j' hj', hj_eq, popcount_pow2_add k j' hj']; omega

/-- S240-B: Multiplication-free variable-divisor tail stabilization. -/
theorem mul_free_affine_tail_freeze (Au Bu Av Bv x q : Int)
    (hlow : 0 ≤ (Au - q * Av) * x + (Bu - q * Bv))
    (hhigh : (Au - q * Av) * x + (Bu - q * Bv) < Av * x + Bv) :
    (Au * x + Bu) / (Av * x + Bv) = q := by
  have hden : 0 < Av * x + Bv := Int.lt_of_le_of_lt hlow hhigh
  have hsplit : Au * x + Bu = ((Au - q * Av) * x + (Bu - q * Bv)) + q * (Av * x + Bv) := by grind
  rw [hsplit, Int.add_mul_ediv_right _ _ (Int.ne_of_gt hden), Int.ediv_eq_zero_of_lt hlow hhigh]
  omega

/-- Disjoint binary-block additivity of `popcount`. -/
theorem popcount_add_mul_pow2 (a b i : Nat) (hb : b < 2 ^ i) :
    popcount (a * 2 ^ i + b) = popcount a + popcount b := by
  induction i generalizing a b with
  | zero =>
    have hb0 : b = 0 := by simp at hb; omega
    subst hb0; simp [popcount_zero]
  | succ i ih =>
    have hpow : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [Nat.pow_succ, Nat.mul_comm]
    have hb2 : b / 2 < 2 ^ i := by rw [hpow] at hb; omega
    have hsplit : a * 2 ^ (i + 1) + b = 2 * (a * 2 ^ i + b / 2) + b % 2 := by
      have h1 : a * 2 ^ (i + 1) = 2 * (a * 2 ^ i) := by rw [hpow]; ac_rfl
      rw [h1, Nat.mul_add]; omega
    by_cases hpar : b % 2 = 0
    · have hb_eq : b = 2 * (b / 2) := by omega
      rw [hsplit, hpar, Nat.add_zero, popcount_double, ih a (b / 2) hb2]
      conv => rhs; rw [hb_eq, popcount_double]
    · have hpar1 : b % 2 = 1 := by omega
      have hb_eq : b = 2 * (b / 2) + 1 := by omega
      rw [hsplit, hpar1, popcount_double_succ, ih a (b / 2) hb2]
      conv => rhs; rw [hb_eq, popcount_double_succ]
      omega

/-- Exact bitwise-complement popcount identity on `[0, 2^i)`. -/
theorem popcount_complement (a i : Nat) (ha : a < 2 ^ i) :
    popcount a + popcount (2 ^ i - 1 - a) = i := by
  induction i generalizing a with
  | zero =>
    have ha0 : a = 0 := by simp at ha; omega
    subst ha0; simp [popcount_zero]
  | succ i ih =>
    have hpow : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [Nat.pow_succ, Nat.mul_comm]
    have ha2 : a / 2 < 2 ^ i := by rw [hpow] at ha; omega
    have hih := ih (a / 2) ha2
    have h2i_pos : 0 < 2 ^ i := Nat.pow_pos (by decide : 0 < 2)
    by_cases hpar : a % 2 = 0
    · have ha_eq : a = 2 * (a / 2) := by omega
      have hcomp : 2 ^ (i + 1) - 1 - a = 2 * (2 ^ i - 1 - a / 2) + 1 := by
        rw [hpow]; omega
      have hpa : popcount a = popcount (a / 2) := by
        conv => lhs; rw [ha_eq]
        exact popcount_double (a / 2)
      rw [hcomp, popcount_double_succ, hpa]
      omega
    · have ha_eq : a = 2 * (a / 2) + 1 := by omega
      have hcomp : 2 ^ (i + 1) - 1 - a = 2 * (2 ^ i - 1 - a / 2) := by
        rw [hpow]; omega
      have hpa : popcount a = popcount (a / 2) + 1 := by
        conv => lhs; rw [ha_eq]
        exact popcount_double_succ (a / 2)
      rw [hcomp, popcount_double, hpa]
      omega

/-- **Unrestricted Model B `PARITY_n` Witness Identity**:
    For every `M > 0` and every `i` with `M < 2^i`, the multiple `x_i = M * (2^i - 1)`
    has binary digit sum `popcount (M * (2^i - 1)) = i` identically!
    Hence `x_i` and `x_{i+1}` are both divisible by `M` yet have opposite bit-parity. -/
theorem popcount_mul_pow2_sub_one (M i : Nat) (hM : 0 < M) (hbound : M < 2 ^ i) :
    popcount (M * (2 ^ i - 1)) = i := by
  have h2i_pos : 0 < 2 ^ i := Nat.pow_pos (by decide : 0 < 2)
  have hmul : M * (2 ^ i - 1) = (M - 1) * 2 ^ i + (2 ^ i - 1 - (M - 1)) := by
    have h1 : M * (2 ^ i - 1) + M = M * 2 ^ i := by
      calc M * (2 ^ i - 1) + M = M * (2 ^ i - 1 + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ = M * 2 ^ i := by rw [Nat.sub_add_cancel h2i_pos]
    have h2 : (M - 1) * 2 ^ i + 2 ^ i = M * 2 ^ i := by
      calc (M - 1) * 2 ^ i + 2 ^ i = (M - 1 + 1) * 2 ^ i := by rw [Nat.add_mul, Nat.one_mul]
        _ = M * 2 ^ i := by rw [Nat.sub_add_cancel hM]
    omega
  rw [hmul, popcount_add_mul_pow2 (M - 1) (2 ^ i - 1 - (M - 1)) i (by omega)]
  exact popcount_complement (M - 1) i (by omega)

end B05Lean
