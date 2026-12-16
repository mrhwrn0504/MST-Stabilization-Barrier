import Std
import B05Lean.SandwichAndB02Filter
import B05Lean.PadicNewtonWindow
import B05Lean.Step1ParityAndCarry

/-!
# B05Lean.FormallyVerifiedTheorems
Zero-dependency Lean 4.36.0 formalization (zero `sorry`) of major theorems and lemmas
from `paper/main.tex` that were previously analytic-only:
  1. `int_fdiv_eq_of_bounds_pos`, `int_fdiv_eq_of_bounds_neg`,
     `floor_poly_stabilize_on_multiples` (exact mathematical floor stabilization for both
     positive and negative divisors, driving Theorem 4.24).
  2. `square_witness_not_perfect_square`, `parity_witness_opposite_parity`,
     `am_gm_four_mul_le_sq` (completing the witness & `T >= 2*sqrt(log n)` core of Theorem 4.24).
  3. `uniform_even_prefix_scale` (complete formalization of Lemma 4.2 with explicit `C = 36`
     for every `{1, 2}` partial-quotient sequence and every scale `m >= 1`).
  4. `four_gcd_extractions` (complete formalization of Lemma 4.15).
  5. `constant_divisor_floor_freeze` (complete formalization of Lemma 7.2 using `Int.fdiv`).
  6. `pure_caseB_floor_reduction` & `pure_caseB_necessary_period` (Theorem 4.18(2)).
  7. `tmSign_interval_bound` (complete all-interval bound `|sum_{x=A}^{B-1} (-1)^{s_2(x)}| <= 2`
     from Theorem 7.1(1)).
  8. Exact `P0-1` `h`-adic valuation and ideal-entry transition rules (`vh_exact_div`,
     `vh_floor_both_in_ideal`, `vh_floor_unit_divisor_iff`, `vh_floor_nonideal_num`).
-/

namespace B05Lean

/-! ## 1. Exact Mathematical Floor Stabilization on Multiples (Theorem 4.24) -/

/-- Exact characterization of mathematical floor `Int.fdiv x d` for positive `d > 0`. -/
theorem int_fdiv_eq_of_bounds_pos {x d q : Int} (hd : 0 < d)
    (hlo : q * d ≤ x) (hhi : x < (q + 1) * d) :
    Int.fdiv x d = q := by
  have h1 : x = (x - q * d) + d * q := by grind
  have hr0 : 0 ≤ x - q * d := by omega
  have hr1 : x - q * d < d := by rw [Int.add_mul, Int.one_mul] at hhi; omega
  rw [Int.fdiv_eq_ediv_of_nonneg _ (Int.le_of_lt hd)]
  rw [h1, Int.add_mul_ediv_left _ _ (Int.ne_of_gt hd), Int.ediv_eq_zero_of_lt hr0 hr1, Int.zero_add]

/-- Negation invariance of mathematical floor `Int.fdiv (-x) (-d) = Int.fdiv x d`. -/
theorem int_fdiv_neg_neg (x d : Int) : Int.fdiv (-x) (-d) = Int.fdiv x d := by
  cases x with
  | ofNat m =>
    cases m with
    | zero => simp [Int.fdiv]
    | succ m' =>
      have hx : -(Int.ofNat (m' + 1)) = Int.negSucc m' := rfl
      rw [hx]
      cases d with
      | ofNat n =>
        cases n with
        | zero => simp [Int.fdiv]
        | succ n' =>
          have hd : -(Int.ofNat (n' + 1)) = Int.negSucc n' := rfl
          rw [hd]; rfl
      | negSucc n =>
        have hd : -(Int.negSucc n) = Int.ofNat (n + 1) := rfl
        rw [hd]; rfl
  | negSucc m =>
    have hx : -(Int.negSucc m) = Int.ofNat (m + 1) := rfl
    rw [hx]
    cases d with
    | ofNat n =>
      cases n with
      | zero =>
        have h0 : -(Int.ofNat 0) = 0 := rfl
        rw [h0]
        simp [Int.fdiv_zero]
      | succ n' =>
        have hd : -(Int.ofNat (n' + 1)) = Int.negSucc n' := rfl
        rw [hd]; rfl
    | negSucc n =>
      have hd : -(Int.negSucc n) = Int.ofNat (n + 1) := rfl
      rw [hd]; rfl

/-- Exact characterization of mathematical floor `Int.fdiv x d` for negative `d < 0`. -/
theorem int_fdiv_eq_of_bounds_neg {x d q : Int} (hd : d < 0)
    (hlo : (q + 1) * d < x) (hhi : x ≤ q * d) :
    Int.fdiv x d = q := by
  have hpos : 0 < -d := by omega
  have hlo' : q * (-d) ≤ -x := by rw [Int.mul_neg]; omega
  have hhi' : -x < (q + 1) * (-d) := by rw [Int.mul_neg]; omega
  rw [← int_fdiv_neg_neg x d]
  exact int_fdiv_eq_of_bounds_pos hpos hlo' hhi'

/-- **Theorem 4.24 Core Floor Stabilization**:
    Given `C * (t * P) = A * Q + B` with `C > 0`, `s > 0`, `m = C * s`, `Q ≠ 0`,
    `A = m * q0 + u` (`0 ≤ u < m`), and `2 * |B| < |Q|` (i.e. `|B / Q| < 1/2`):
    - If `0 < u`, then `Int.fdiv (t * P) (s * Q) = q0` (for both `Q > 0` and `Q < 0`).
    - If `u = 0` and `0 ≤ B * Q`, then `Int.fdiv (t * P) (s * Q) = q0`.
    - If `u = 0` and `B * Q < 0`, then `Int.fdiv (t * P) (s * Q) = q0 - 1`. -/
theorem floor_poly_stabilize_on_multiples
    (P Q A B C s t q0 u : Int)
    (hC : 0 < C) (hs : 0 < s) (_hQ : Q ≠ 0)
    (hid : C * (t * P) = A * Q + B)
    (hA : A = (C * s) * q0 + u)
    (hu0 : 0 ≤ u) (hu1 : u < C * s)
    (hB : 2 * B.natAbs < Q.natAbs) :
    Int.fdiv (t * P) (s * Q) =
      if u = 0 ∧ B * Q < 0 then q0 - 1 else q0 := by
  have hm : 0 < C * s := Int.mul_pos hC hs
  have hBabs : -Q.natAbs < 2 * B ∧ 2 * B < Q.natAbs := by omega
  by_cases hQpos : 0 < Q
  · have hQabs : (Q.natAbs : Int) = Q := by omega
    rw [hQabs] at hBabs
    have hsQ : 0 < s * Q := Int.mul_pos hs hQpos
    have hkey : C * (t * P - q0 * (s * Q)) = u * Q + B := by
      have : C * (t * P) = ((C * s) * q0 + u) * Q + B := by rw [← hA]; exact hid
      grind
    have hkey_m1 : C * (t * P - (q0 - 1) * (s * Q)) = (u + C * s) * Q + B := by grind
    have hkey_p1 : C * ((q0 + 1) * (s * Q) - t * P) = (C * s - u) * Q - B := by grind
    by_cases hcond : u = 0 ∧ B * Q < 0
    · simp only [hcond, and_self, ↓reduceIte]
      have hBneg : B < 0 := by
        rcases hcond with ⟨_, hBQ⟩
        exact Classical.byContradiction fun hge => by
          have : 0 ≤ B * Q := Int.mul_nonneg (by omega) (Int.le_of_lt hQpos)
          omega
      have hu_eq : u = 0 := hcond.1
      have hlo_c : 0 ≤ C * (t * P - (q0 - 1) * (s * Q)) := by
        rw [hkey_m1, hu_eq, Int.zero_add]
        have h1 : Q ≤ (C * s) * Q := by
          have : 1 ≤ C * s := by omega
          calc Q = 1 * Q := (Int.one_mul Q).symm
            _ ≤ (C * s) * Q := Int.mul_le_mul_of_nonneg_right this (Int.le_of_lt hQpos)
        omega
      have hhi_c : C * (t * P - q0 * (s * Q)) < 0 := by
        rw [hkey, hu_eq, Int.zero_mul, Int.zero_add]; exact hBneg
      have hlo : (q0 - 1) * (s * Q) ≤ t * P :=
        Classical.byContradiction fun hlt => by
          have : C * (t * P - (q0 - 1) * (s * Q)) < 0 :=
            Int.mul_neg_of_pos_of_neg hC (by omega)
          omega
      have hhi : t * P < ((q0 - 1) + 1) * (s * Q) :=
        Classical.byContradiction fun hge => by
          have hsub : 0 ≤ t * P - q0 * (s * Q) := by
            have : (q0 - 1) + 1 = q0 := by omega
            rw [this] at hge; omega
          have : 0 ≤ C * (t * P - q0 * (s * Q)) := Int.mul_nonneg (Int.le_of_lt hC) hsub
          omega
      exact int_fdiv_eq_of_bounds_pos hsQ hlo hhi
    · simp only [hcond, ↓reduceIte]
      have hlo_c : 0 ≤ C * (t * P - q0 * (s * Q)) := by
        rw [hkey]
        by_cases hu0' : u = 0
        · subst hu0'
          have hBQ : 0 ≤ B * Q := Classical.byContradiction fun hlt => hcond ⟨rfl, by omega⟩
          have hBge : 0 ≤ B := Classical.byContradiction fun hlt => by
            have : B * Q < 0 := Int.mul_neg_of_neg_of_pos (by omega) hQpos
            omega
          simp; exact hBge
        · have h1 : Q ≤ u * Q := by
            calc Q = 1 * Q := (Int.one_mul Q).symm
              _ ≤ u * Q := Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hQpos)
          omega
      have hhi_c : 0 < C * ((q0 + 1) * (s * Q) - t * P) := by
        rw [hkey_p1]
        have h1 : Q ≤ (C * s - u) * Q := by
          calc Q = 1 * Q := (Int.one_mul Q).symm
            _ ≤ (C * s - u) * Q := Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hQpos)
        omega
      have hlo : q0 * (s * Q) ≤ t * P :=
        Classical.byContradiction fun hlt => by
          have : C * (t * P - q0 * (s * Q)) < 0 := Int.mul_neg_of_pos_of_neg hC (by omega)
          omega
      have hhi : t * P < (q0 + 1) * (s * Q) :=
        Classical.byContradiction fun hge => by
          have : C * ((q0 + 1) * (s * Q) - t * P) ≤ 0 :=
            Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hC) (by omega)
          omega
      exact int_fdiv_eq_of_bounds_pos hsQ hlo hhi
  · have hQneg : Q < 0 := by omega
    have hQabs : (Q.natAbs : Int) = -Q := by omega
    rw [hQabs] at hBabs
    have hsQ : s * Q < 0 := Int.mul_neg_of_pos_of_neg hs hQneg
    have hkey : C * (q0 * (s * Q) - t * P) = u * (-Q) - B := by
      have : C * (t * P) = ((C * s) * q0 + u) * Q + B := by rw [← hA]; exact hid
      grind
    have hkey_m1 : C * ((q0 - 1) * (s * Q) - t * P) = (u + C * s) * (-Q) - B := by grind
    have hkey_p1 : C * (t * P - (q0 + 1) * (s * Q)) = (C * s - u) * (-Q) + B := by grind
    by_cases hcond : u = 0 ∧ B * Q < 0
    · simp only [hcond, and_self, ↓reduceIte]
      have hBpos : 0 < B := by
        rcases hcond with ⟨_, hBQ⟩
        exact Classical.byContradiction fun hle => by
          have : 0 ≤ B * Q := Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (Int.le_of_lt hQneg)
          omega
      have hu_eq : u = 0 := hcond.1
      have hlo_c : 0 < C * (t * P - q0 * (s * Q)) := by
        have h1 : C * (t * P - q0 * (s * Q)) = B := by grind
        rw [h1]; exact hBpos
      have hhi_c : 0 ≤ C * ((q0 - 1) * (s * Q) - t * P) := by
        rw [hkey_m1, hu_eq, Int.zero_add]
        have h1 : -Q ≤ (C * s) * (-Q) := by
          calc -Q = 1 * (-Q) := (Int.one_mul _).symm
            _ ≤ (C * s) * (-Q) := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        omega
      have hlo : ((q0 - 1) + 1) * (s * Q) < t * P :=
        Classical.byContradiction fun hle => by
          have h1 : t * P - q0 * (s * Q) ≤ 0 := by
            have : (q0 - 1) + 1 = q0 := by omega
            rw [this] at hle; omega
          have : C * (t * P - q0 * (s * Q)) ≤ 0 :=
            Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hC) h1
          omega
      have hhi : t * P ≤ (q0 - 1) * (s * Q) :=
        Classical.byContradiction fun hgt => by
          have : C * ((q0 - 1) * (s * Q) - t * P) < 0 :=
            Int.mul_neg_of_pos_of_neg hC (by omega)
          omega
      exact int_fdiv_eq_of_bounds_neg hsQ hlo hhi
    · simp only [hcond, ↓reduceIte]
      have hlo_c : 0 < C * (t * P - (q0 + 1) * (s * Q)) := by
        rw [hkey_p1]
        have h1 : -Q ≤ (C * s - u) * (-Q) := by
          calc -Q = 1 * (-Q) := (Int.one_mul _).symm
            _ ≤ (C * s - u) * (-Q) := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        omega
      have hhi_c : 0 ≤ C * (q0 * (s * Q) - t * P) := by
        rw [hkey]
        by_cases hu0' : u = 0
        · subst hu0'
          have hBQ : 0 ≤ B * Q := Classical.byContradiction fun hlt => hcond ⟨rfl, by omega⟩
          have hBle : B ≤ 0 := Classical.byContradiction fun hgt => by
            have : B * Q < 0 := Int.mul_neg_of_pos_of_neg (by omega) hQneg
            omega
          simp; omega
        · have h1 : -Q ≤ u * (-Q) := by
            calc -Q = 1 * (-Q) := (Int.one_mul _).symm
              _ ≤ u * (-Q) := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
          omega
      have hlo : (q0 + 1) * (s * Q) < t * P :=
        Classical.byContradiction fun hle => by
          have : C * (t * P - (q0 + 1) * (s * Q)) ≤ 0 :=
            Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hC) (by omega)
          omega
      have hhi : t * P ≤ q0 * (s * Q) :=
        Classical.byContradiction fun hgt => by
          have : C * (q0 * (s * Q) - t * P) < 0 := Int.mul_neg_of_pos_of_neg hC (by omega)
          omega
      exact int_fdiv_eq_of_bounds_neg hsQ hlo hhi

/-! ## 2. Witness Non-Squareness, Opposite Parity, and `m*f <= T^2/4` -/

/-- Strictly non-square witness on `M | z`: `(M*B)^2 + M` is NEVER a perfect square. -/
theorem square_witness_not_perfect_square (M B : Nat) (hM : 0 < M) (hB : 0 < B) :
    ∀ k : Nat, k * k ≠ (M * B) * (M * B) + M := by
  intro k hk
  let s := M * B
  have hs_ge_M : M ≤ s := by
    calc M = M * 1 := (Nat.mul_one M).symm
      _ ≤ M * B := Nat.mul_le_mul_left M hB
  have hlt1 : s * s < k * k := by dsimp [s] at *; omega
  have hlt2 : k * k < (s + 1) * (s + 1) := by
    have hexp : (s + 1) * (s + 1) = s * s + 2 * s + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
    dsimp [s] at *; omega
  have hks1 : s < k := Classical.byContradiction fun hle => by
    have : k * k ≤ s * s := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hks2 : k < s + 1 := Classical.byContradiction fun hge => by
    have : (s + 1) * (s + 1) ≤ k * k := Nat.mul_le_mul (by omega) (by omega)
    omega
  omega

/-- Opposite parity of consecutive `PARITY_n` witnesses `M*(2^i - 1)` and `M*(2^(i+1) - 1)`. -/
theorem parity_witness_opposite_parity (M i : Nat) (hM : 0 < M) (hbound : M < 2 ^ i) :
    tmSign (M * (2 ^ i - 1)) + tmSign (M * (2 ^ (i + 1) - 1)) = 0 := by
  have hbound2 : M < 2 ^ (i + 1) := by rw [Nat.pow_succ]; omega
  unfold tmSign
  rw [popcount_mul_pow2_sub_one M i hM hbound,
      popcount_mul_pow2_sub_one M (i + 1) hM hbound2]
  by_cases h : i % 2 = 0 <;> simp [h, show (i + 1) % 2 = 0 ↔ i % 2 ≠ 0 by omega]

/-- Exact AM-GM inequality `4 * m * f ≤ (m + f)^2` driving `T >= 2 * sqrt(log_2 n) - O(1)`. -/
theorem am_gm_four_mul_le_sq (m f : Nat) : 4 * m * f ≤ (m + f) * (m + f) := by
  by_cases hle : m ≤ f
  · have hd : (f - m) * (f - m) + 4 * m * f = (m + f) * (m + f) := by
      have h1 : f = m + (f - m) := by omega
      conv => rhs; rw [h1]
      grind
    omega
  · have hd : (m - f) * (m - f) + 4 * m * f = (m + f) * (m + f) := by
      have h1 : m = f + (m - f) := by omega
      conv => rhs; rw [h1]
      grind
    omega

/-! ## 3. Lemma 4.2: Uniform Even-Prefix Scale Selection (`C = 36`) -/

/-- Continuant step matrix `[[q, 1], [1, 0]]`. -/
def stepMat (q : Nat) : Mat2 := { a11 := q, a12 := 1, a21 := 1, a22 := 0 }

/-- Prefix matrix `C_t = stepMat(qs 0) * ... * stepMat(qs (t-1))`. -/
def prefixMat (qs : Nat → Nat) : Nat → Mat2
  | 0 => { a11 := 1, a12 := 0, a21 := 0, a22 := 1 }
  | t + 1 => (prefixMat qs t).mul (stepMat (qs t))

def Mat2.rowSum1 (M : Mat2) : Int := M.a11 + M.a12
def Mat2.rowSum2 (M : Mat2) : Int := M.a21 + M.a22
def Mat2.colSum1 (M : Mat2) : Int := M.a11 + M.a21
def Mat2.colSum2 (M : Mat2) : Int := M.a12 + M.a22
def Mat2.totalSum (M : Mat2) : Int := M.a11 + M.a12 + M.a21 + M.a22

theorem prefix_step_entries (qs : Nat → Nat) (t : Nat) :
    let M := prefixMat qs t
    let M' := prefixMat qs (t + 1)
    M'.a11 = M.a11 * (qs t : Int) + M.a12 ∧
    M'.a12 = M.a11 ∧
    M'.a21 = M.a21 * (qs t : Int) + M.a22 ∧
    M'.a22 = M.a21 := by
  dsimp [prefixMat, Mat2.mul, stepMat]; grind

theorem prefix_col_sum_bounds (qs : Nat → Nat) (hqs : ∀ j, 1 ≤ qs j ∧ qs j ≤ 2) :
    ∀ t, 1 ≤ t →
      0 < (prefixMat qs t).colSum2 ∧
      (prefixMat qs t).colSum2 ≤ (prefixMat qs t).colSum1 ∧
      (prefixMat qs t).colSum1 ≤ 3 * (prefixMat qs t).colSum2 := by
  intro t ht
  induction t with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      have h0 := hqs 0
      dsimp [prefixMat, Mat2.mul, stepMat, Mat2.colSum1, Mat2.colSum2]
      omega
    | succ m' =>
      rcases ih (by omega) with ⟨hpos, hle, h3⟩
      have hq := hqs (m' + 1)
      have hstep := prefix_step_entries qs (m' + 1)
      dsimp [Mat2.colSum1, Mat2.colSum2] at hpos hle h3 ⊢
      have hc1 : (prefixMat qs (m' + 2)).a11 + (prefixMat qs (m' + 2)).a21 =
          ((prefixMat qs (m' + 1)).a11 + (prefixMat qs (m' + 1)).a21) * (qs (m' + 1) : Int) +
          ((prefixMat qs (m' + 1)).a12 + (prefixMat qs (m' + 1)).a22) := by
        rw [hstep.1, hstep.2.2.1]; grind
      have hc2 : (prefixMat qs (m' + 2)).a12 + (prefixMat qs (m' + 2)).a22 =
          (prefixMat qs (m' + 1)).a11 + (prefixMat qs (m' + 1)).a21 := by
        rw [hstep.2.1, hstep.2.2.2]
      rw [hc1, hc2]
      have hq1 : (qs (m' + 1) : Int) = 1 ∨ (qs (m' + 1) : Int) = 2 := by omega
      rcases hq1 with hq | hq <;> rw [hq] <;> omega

theorem prefix_row_sum_bounds (qs : Nat → Nat) (hqs : ∀ j, 1 ≤ qs j ∧ qs j ≤ 2) :
    ∀ t, 2 ≤ t →
      0 < (prefixMat qs t).a21 ∧
      0 < (prefixMat qs t).a22 ∧
      (prefixMat qs t).a21 ≤ (prefixMat qs t).a11 ∧
      (prefixMat qs t).a11 ≤ 3 * (prefixMat qs t).a21 ∧
      (prefixMat qs t).a22 ≤ (prefixMat qs t).a12 ∧
      (prefixMat qs t).a12 ≤ 3 * (prefixMat qs t).a22 := by
  intro t ht
  induction t with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => omega
    | succ m' =>
      cases m' with
      | zero =>
        have h0 := hqs 0; have h1 := hqs 1
        dsimp [prefixMat, Mat2.mul, stepMat]
        have hq0 : (qs 0 : Int) = 1 ∨ (qs 0 : Int) = 2 := by omega
        have hq1 : (qs 1 : Int) = 1 ∨ (qs 1 : Int) = 2 := by omega
        rcases hq0 with h0' | h0' <;> rcases hq1 with h1' | h1' <;> rw [h0', h1'] <;> omega
      | succ m'' =>
        rcases ih (by omega) with ⟨hpos1, hpos2, ha1, ha2, hb1, hb2⟩
        have hq := hqs (m'' + 1 + 1)
        have hstep := prefix_step_entries qs (m'' + 1 + 1)
        rw [hstep.1, hstep.2.1, hstep.2.2.1, hstep.2.2.2]
        have hq_eq : (qs (m'' + 1 + 1) : Int) = 1 ∨ (qs (m'' + 1 + 1) : Int) = 2 := by omega
        rcases hq_eq with hq | hq <;> rw [hq] <;> omega

theorem prefix_total_sum_growth (qs : Nat → Nat) (hqs : ∀ j, 1 ≤ qs j ∧ qs j ≤ 2)
    (t : Nat) (ht : 1 ≤ t) :
    3 * (prefixMat qs t).totalSum ≤ 2 * (prefixMat qs (t + 1)).totalSum ∧
    (prefixMat qs (t + 1)).totalSum ≤ 3 * (prefixMat qs t).totalSum := by
  rcases prefix_col_sum_bounds qs hqs t ht with ⟨hpos, hle, _⟩
  have hq := hqs t
  have hstep := prefix_step_entries qs t
  dsimp [Mat2.totalSum, Mat2.colSum1, Mat2.colSum2] at hpos hle ⊢
  rw [hstep.1, hstep.2.1, hstep.2.2.1, hstep.2.2.2]
  have hq_eq : (qs t : Int) = 1 ∨ (qs t : Int) = 2 := by omega
  rcases hq_eq with hq | hq <;> rw [hq] <;> omega

theorem prefix_even_sum_ge (qs : Nat → Nat) (hqs : ∀ j, 1 ≤ qs j ∧ qs j ≤ 2) :
    ∀ r : Nat, 1 ≤ r → (r : Int) ≤ (prefixMat qs (2 * r)).totalSum := by
  intro r hr
  induction r with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      have h0 := hqs 0; have h1 := hqs 1
      dsimp [prefixMat, Mat2.mul, stepMat, Mat2.totalSum]
      have hq0 : (qs 0 : Int) = 1 ∨ (qs 0 : Int) = 2 := by omega
      have hq1 : (qs 1 : Int) = 1 ∨ (qs 1 : Int) = 2 := by omega
      rcases hq0 with h0' | h0' <;> rcases hq1 with h1' | h1' <;> rw [h0', h1'] <;> omega
    | succ k' =>
      have ih' := ih (by omega)
      have g1 := prefix_total_sum_growth qs hqs (2 * (k' + 1)) (by omega)
      have g2 := prefix_total_sum_growth qs hqs (2 * (k' + 1) + 1) (by omega)
      have hidx : 2 * (k' + 2) = (2 * (k' + 1) + 1) + 1 := by omega
      rw [hidx]; omega

/-- **Lemma 4.2 (Uniform Even-Prefix Scale Selection, `C = 36`)**:
    For EVERY `{1, 2}` partial-quotient sequence `qs` and EVERY scale `m >= 1`,
    there exists an even prefix length `t = 2 * r` (`r >= 1`) whose row sums `X_t, Y_t` satisfy
      `2^m <= X_t <= 36 * 2^m` and `2^m <= Y_t <= 36 * 2^m`. -/
theorem uniform_even_prefix_scale (qs : Nat → Nat) (hqs : ∀ j, 1 ≤ qs j ∧ qs j ≤ 2)
    (m : Nat) (hm : 1 ≤ m) :
    ∃ r : Nat, 1 ≤ r ∧
      ((2 ^ m : Nat) : Int) ≤ (prefixMat qs (2 * r)).rowSum1 ∧
      ((2 ^ m : Nat) : Int) ≤ (prefixMat qs (2 * r)).rowSum2 ∧
      (prefixMat qs (2 * r)).rowSum1 ≤ 36 * ((2 ^ m : Nat) : Int) ∧
      (prefixMat qs (2 * r)).rowSum2 ≤ 36 * ((2 ^ m : Nat) : Int) := by
  let P2m : Int := Int.ofNat (2 ^ m)
  let target : Int := 4 * P2m
  have hex : ∃ r : Nat, 1 ≤ r ∧ target ≤ (prefixMat qs (2 * r)).totalSum := by
    refine ⟨4 * 2 ^ m, ?_, ?_⟩
    · have : 1 ≤ 2 ^ m := Nat.pow_pos (by decide : 0 < 2); omega
    · have hge := prefix_even_sum_ge qs hqs (4 * 2 ^ m) (by
        have : 1 ≤ 2 ^ m := Nat.pow_pos (by decide : 0 < 2); omega)
      have hcast : ((4 * 2 ^ m : Nat) : Int) = target := by
        show ((4 * 2 ^ m : Nat) : Int) = 4 * ((2 ^ m : Nat) : Int)
        rw [Int.natCast_mul]; rfl
      rw [hcast] at hge; exact hge
  -- Find the least `r >= 1` with `target <= S_{2r}`
  have hmin : ∀ N, (∃ r, 1 ≤ r ∧ r ≤ N ∧ target ≤ (prefixMat qs (2 * r)).totalSum) →
      ∃ r, 1 ≤ r ∧ target ≤ (prefixMat qs (2 * r)).totalSum ∧
        (∀ r', 1 ≤ r' → r' < r → (prefixMat qs (2 * r')).totalSum < target) := by
    intro N
    induction N with
    | zero => intro ⟨r, h1, h2, _⟩; omega
    | succ k ih =>
      intro ⟨r, h1, h2, h3⟩
      by_cases hprev : ∃ r', 1 ≤ r' ∧ r' ≤ k ∧ target ≤ (prefixMat qs (2 * r')).totalSum
      · exact ih hprev
      · refine ⟨r, h1, h3, ?_⟩
        intro r' hr1 hr2
        exact Classical.byContradiction fun hge => hprev ⟨r', hr1, by omega, by omega⟩
  rcases hex with ⟨R, hR1, hR2⟩
  rcases hmin R ⟨R, hR1, Nat.le_refl R, hR2⟩ with ⟨r, hr1, hr_ge, hr_min⟩
  have hS_upper : (prefixMat qs (2 * r)).totalSum < 36 * P2m := by
    by_cases hr_eq1 : r = 1
    · subst hr_eq1
      have h0 := hqs 0; have h1 := hqs 1
      have h2m_nat : 2 ≤ 2 ^ m := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
      have h2m : (2 : Int) ≤ P2m := Int.ofNat_le.mpr h2m_nat
      dsimp [prefixMat, Mat2.mul, stepMat, Mat2.totalSum]
      have hq0 : (qs 0 : Int) = 1 ∨ (qs 0 : Int) = 2 := by omega
      have hq1 : (qs 1 : Int) = 1 ∨ (qs 1 : Int) = 2 := by omega
      rcases hq0 with h0' | h0' <;> rcases hq1 with h1' | h1' <;> rw [h0', h1'] <;> omega
    · have hprev_lt : (prefixMat qs (2 * (r - 1))).totalSum < 4 * P2m :=
        hr_min (r - 1) (by omega) (by omega)
      have g1 := prefix_total_sum_growth qs hqs (2 * (r - 1)) (by omega)
      have g2 := prefix_total_sum_growth qs hqs (2 * (r - 1) + 1) (by omega)
      have hidx : 2 * r = (2 * (r - 1) + 1) + 1 := by omega
      rw [hidx]; omega
  rcases prefix_row_sum_bounds qs hqs (2 * r) (by omega) with ⟨_hpos1, _hpos2, ha1, ha2, hb1, hb2⟩
  change 4 * ((2 ^ m : Nat) : Int) ≤ (prefixMat qs (2 * r)).totalSum at hr_ge
  change (prefixMat qs (2 * r)).totalSum < 36 * ((2 ^ m : Nat) : Int) at hS_upper
  refine ⟨r, hr1, ?_, ?_, ?_, ?_⟩ <;>
    (dsimp [Mat2.rowSum1, Mat2.rowSum2, Mat2.totalSum] at hr_ge hS_upper ⊢; omega)

/-! ## 4. Lemma 4.15: All Four Primitive GCD Extractions -/

/-- **Lemma 4.15**: For `h*b = g*a + 1`, `N = g*h`, `E = h*b`, `R = a*b`,
    all four primitive GCD extractions recover `(h, g, b, a)` identically. -/
theorem four_gcd_extractions (h g a b : Nat) (hdet : h * b = g * a + 1) :
    let N := g * h; let E := h * b; let R := a * b
    Nat.gcd N E = h ∧ Nat.gcd N (E - 1) = g ∧
    Nat.gcd E R = b ∧ Nat.gcd (E - 1) R = a := by
  intro N E R
  have hE1 : E - 1 = g * a := by dsimp [E]; omega
  have hcop_gb : Nat.gcd g b = 1 := by
    have hd1 : Nat.gcd g b ∣ h * b := Nat.dvd_trans (Nat.gcd_dvd_right g b) (Nat.dvd_mul_left b h)
    have hd2 : Nat.gcd g b ∣ g * a := Nat.dvd_trans (Nat.gcd_dvd_left g b) (Nat.dvd_mul_right g a)
    have h1 : h * b - g * a = 1 := by omega
    have hd : Nat.gcd g b ∣ 1 := by rw [← h1]; exact Nat.dvd_sub hd1 hd2
    exact Nat.eq_one_of_dvd_one hd
  have hcop_ha : Nat.gcd h a = 1 := by
    have hd1 : Nat.gcd h a ∣ h * b := Nat.dvd_trans (Nat.gcd_dvd_left h a) (Nat.dvd_mul_right h b)
    have hd2 : Nat.gcd h a ∣ g * a := Nat.dvd_trans (Nat.gcd_dvd_right h a) (Nat.dvd_mul_left a g)
    have h1 : h * b - g * a = 1 := by omega
    have hd : Nat.gcd h a ∣ 1 := by rw [← h1]; exact Nat.dvd_sub hd1 hd2
    exact Nat.eq_one_of_dvd_one hd
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp [N, E]
    rw [Nat.mul_comm g h, Nat.gcd_mul_left, hcop_gb, Nat.mul_one]
  · dsimp [N]; rw [hE1, Nat.gcd_mul_left, hcop_ha, Nat.mul_one]
  · dsimp [E, R]
    rw [Nat.gcd_mul_right, hcop_ha, Nat.one_mul]
  · dsimp [R]; rw [hE1, Nat.mul_comm g a, Nat.gcd_mul_left, hcop_gb, Nat.mul_one]

/-! ## 5. Lemma 7.2: Exact Constant-Divisor Freezing on Residue Classes -/

/-- **Lemma 7.2**: For `F = r0 + |d| * G` with `0 ≤ r0 < |d|` and `d ≠ 0`,
    mathematical floor `Int.fdiv F d` equals `G` if `d > 0`, and `-G - 1_{r0 > 0}` if `d < 0`. -/
theorem constant_divisor_floor_freeze (F G r0 d : Int) (hd : d ≠ 0)
    (hF : F = r0 + (d.natAbs : Int) * G)
    (hr0 : 0 ≤ r0) (hr1 : r0 < (d.natAbs : Int)) :
    Int.fdiv F d = if 0 < d then G else -G - (if r0 = 0 then 0 else 1) := by
  by_cases hpos : 0 < d
  · simp only [hpos, ↓reduceIte]
    have habs : (d.natAbs : Int) = d := by omega
    rw [habs] at hF hr1
    exact int_fdiv_eq_of_bounds_pos hpos (by grind) (by grind)
  · simp only [hpos, ↓reduceIte]
    have hneg : d < 0 := by omega
    have habs : (d.natAbs : Int) = -d := by omega
    rw [habs] at hF hr1
    by_cases hz : r0 = 0
    · simp only [hz, ↓reduceIte, Int.sub_zero]
      exact int_fdiv_eq_of_bounds_neg hneg (by grind) (by grind)
    · simp only [hz, ↓reduceIte]
      exact int_fdiv_eq_of_bounds_neg hneg (by grind) (by grind)

/-! ## 6. Theorem 4.18(2): Pure Case-B Necessary Period `(M_*/2) | L` -/

/-- Exact floor reduction `(N^2) / (M*N + 1) = (N - 1) / M` for all `N >= 1, M >= 1`. -/
theorem pure_caseB_floor_reduction (N M : Nat) (hN : 1 ≤ N) (hM : 1 ≤ M) :
    (N * N) / (M * N + 1) = (N - 1) / M := by
  let q := (N - 1) / M
  let r := (N - 1) % M
  have hdiv : N - 1 = M * q + r := (Nat.div_add_mod (N - 1) M).symm
  have hr : r < M := Nat.mod_lt (N - 1) (by omega)
  have hN_eq : N = M * q + r + 1 := by omega
  have hrem_lt : (r + 1) * N - q < M * N + 1 := by
    have h1 : (r + 1) * N ≤ M * N := Nat.mul_le_mul_right N (by omega)
    have h2 : (r + 1) * N - q ≤ (r + 1) * N := Nat.sub_le _ _
    omega
  have hq_le_N : q < N := by
    have : M * q ≤ N - 1 := by omega
    have : q ≤ M * q := by
      calc q = 1 * q := (Nat.one_mul q).symm
        _ ≤ M * q := Nat.mul_le_mul_right q hM
    omega
  have hdecomp : N * N = ((r + 1) * N - q) + (M * N + 1) * q := by
    have h1 : (r + 1) * N + M * N * q = N * N := by
      calc (r + 1) * N + M * N * q = (M * q + r + 1) * N := by grind
        _ = N * N := by rw [← hN_eq]
    have h2 : (M * N + 1) * q = M * N * q + q := by rw [Nat.add_mul, Nat.one_mul]
    have h3 : q ≤ (r + 1) * N := by
      have : 1 * N ≤ (r + 1) * N := Nat.mul_le_mul_right N (by omega)
      omega
    omega
  rw [hdecomp, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hrem_lt, Nat.zero_add]

/-- Necessary progression period on `S_1(K)` (`N(K) = 4*K^2 - 2*K`):
    if `2^e ∣ N(K + L) - N(K)` (`e >= 1`), then `2^(e - 1) ∣ L`. -/
theorem pure_caseB_necessary_period (e : Nat) (he : 1 ≤ e) (K L : Int)
    (hdvd : ((2 ^ e : Nat) : Int) ∣
      (4 * (K + L) * (K + L) - 2 * (K + L)) - (4 * K * K - 2 * K)) :
    ((2 ^ (e - 1) : Nat) : Int) ∣ L := by
  have hdiff : (4 * (K + L) * (K + L) - 2 * (K + L)) - (4 * K * K - 2 * K) =
      2 * (L * (4 * K + 2 * L - 1)) := by grind
  rw [hdiff] at hdvd
  have h2e : ((2 ^ e : Nat) : Int) = 2 * ((2 ^ (e - 1) : Nat) : Int) := by
    have : 2 ^ e = 2 * 2 ^ (e - 1) := by
      conv => lhs; rw [show e = (e - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    rw [this]; simp [Int.natCast_mul]
  rw [h2e] at hdvd
  rcases hdvd with ⟨q, hq⟩
  have hdvd_nat : 2 ^ (e - 1) ∣ L.natAbs * (4 * K + 2 * L - 1).natAbs := by
    have hcancel : L * (4 * K + 2 * L - 1) = ((2 ^ (e - 1) : Nat) : Int) * q := by grind
    have h1 : ((2 ^ (e - 1) : Nat) : Int) ∣ L * (4 * K + 2 * L - 1) := ⟨q, hcancel⟩
    have h2 : 2 ^ (e - 1) ∣ (L * (4 * K + 2 * L - 1)).natAbs := Int.ofNat_dvd_left.mp h1
    simpa [Int.natAbs_mul] using h2
  have hodd : (4 * K + 2 * L - 1).natAbs % 2 = 1 := by omega
  have hcop : Nat.Coprime (2 ^ (e - 1)) (4 * K + 2 * L - 1).natAbs := by
    apply Nat.Coprime.pow_left
    unfold Nat.Coprime
    have h1 : Nat.gcd 2 (4 * K + 2 * L - 1).natAbs ∣ 2 := Nat.gcd_dvd_left _ _
    have h2 : Nat.gcd 2 (4 * K + 2 * L - 1).natAbs ∣ (4 * K + 2 * L - 1).natAbs := Nat.gcd_dvd_right _ _
    have hle : Nat.gcd 2 (4 * K + 2 * L - 1).natAbs ≤ 2 := Nat.le_of_dvd (by decide) h1
    have hne0 : Nat.gcd 2 (4 * K + 2 * L - 1).natAbs ≠ 0 := by
      intro hz; rw [hz] at h1; exact absurd h1 (by decide)
    have hne2 : Nat.gcd 2 (4 * K + 2 * L - 1).natAbs ≠ 2 := by
      intro h2eq; rw [h2eq] at h2; rcases h2 with ⟨c, hc⟩; omega
    omega
  have hLnat : 2 ^ (e - 1) ∣ L.natAbs := hcop.dvd_of_dvd_mul_right hdvd_nat
  exact Int.ofNat_dvd_left.mpr hLnat

/-! ## 7. Theorem 7.1(1): All-Interval Thue-Morse Sum Bound `|∑_{x=A}^{B-1} (-1)^{s_2(x)}| ≤ 2` -/

/-- Interval sum `∑_{x=A}^{B-1} tmSign x` (returns `0` if `B ≤ A`). -/
def tmSignSum (A : Nat) : Nat → Int
  | 0 => 0
  | B + 1 => if A ≤ B then tmSignSum A B + tmSign B else 0

theorem tmSignSum_le (A B : Nat) (h : B ≤ A) : tmSignSum A B = 0 := by
  cases B with
  | zero => rfl
  | succ m =>
    dsimp [tmSignSum]
    have : ¬ (A ≤ m) := by omega
    simp [this]

theorem tmSignSum_step_right (A B : Nat) (h : A ≤ B) :
    tmSignSum A (B + 1) = tmSignSum A B + tmSign B := by
  dsimp [tmSignSum]; simp [h]

theorem tmSignSum_step_left (A B : Nat) (h : A < B) :
    tmSignSum A B = tmSign A + tmSignSum (A + 1) B := by
  induction B with
  | zero => omega
  | succ m ih =>
    rw [tmSignSum_step_right A m (by omega)]
    by_cases hAm : A = m
    · subst hAm
      rw [tmSignSum_le A A (Nat.le_refl A), tmSignSum_le (A + 1) (A + 1) (Nat.le_refl _)]
      omega
    · rw [tmSignSum_step_right (A + 1) m (by omega), ih (by omega)]
      omega

/-- **Theorem 7.1(1) Complete All-Interval Bound**:
    For EVERY `A, B : Nat`, `-2 ≤ ∑_{x=A}^{B-1} (-1)^{s_2(x)} ≤ 2` (tight on `[1, 3)`). -/
theorem tmSign_interval_bound (A B : Nat) :
    -2 ≤ tmSignSum A B ∧ tmSignSum A B ≤ 2 := by
  have hval : ∀ y, tmSign y = 1 ∨ tmSign y = -1 := fun y => by
    unfold tmSign; split <;> simp
  have hmain : ∀ n A B, B - A = n → -2 ≤ tmSignSum A B ∧ tmSignSum A B ≤ 2 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro A B hn
      by_cases hle : B ≤ A
      · rw [tmSignSum_le A B hle]; omega
      · by_cases hlen1 : B - A = 1
        · have hB : B = A + 1 := by omega
          subst hB
          rw [tmSignSum_step_right A A (Nat.le_refl A), tmSignSum_le A A (Nat.le_refl A)]
          rcases hval A with h1 | h2 <;> omega
        · by_cases hAeven : A % 2 = 0
          · -- Peel aligned pair (A, A+1) from the left!
            have hpair : tmSign A + tmSign (A + 1) = 0 := by
              rw [show A = 2 * (A / 2) by omega]
              exact tmSign_pair_cancel (A / 2)
            have h1 := tmSignSum_step_left A B (by omega)
            have h2 := tmSignSum_step_left (A + 1) B (by omega)
            rw [h1, h2, show A + 1 + 1 = A + 2 by omega]
            have hsub := ih (B - (A + 2)) (by omega) (A + 2) B rfl
            omega
          · by_cases hBeven : B % 2 = 0
            · -- Peel aligned pair (B-2, B-1) from the right!
              have hpair : tmSign (B - 2) + tmSign (B - 1) = 0 := by
                rw [show B - 2 = 2 * ((B - 2) / 2) by omega,
                    show B - 1 = 2 * ((B - 2) / 2) + 1 by omega]
                exact tmSign_pair_cancel ((B - 2) / 2)
              have h1 : B = (B - 1) + 1 := by omega
              have h2 : B - 1 = (B - 2) + 1 := by omega
              have hsum_eq : tmSignSum A B = tmSignSum A (B - 2) + tmSign (B - 2) + tmSign (B - 1) := by
                conv => lhs; rw [h1]
                rw [tmSignSum_step_right A (B - 1) (by omega)]
                conv => lhs; arg 1; rw [h2]
                rw [tmSignSum_step_right A (B - 2) (by omega)]
              rw [hsum_eq]
              have hsub := ih ((B - 2) - A) (by omega) A (B - 2) rfl
              omega
            · -- Both A and B are odd: peel both endpoints? No: A+1 is even and B-1 is even!
              -- So [A+1, B-1) is a union of aligned pairs -> sum is 0!
              have hpair_zero : ∀ k a, tmSignSum (2 * a) (2 * a + 2 * k) = 0 := by
                intro k
                induction k with
                | zero => intro a; rw [Nat.mul_zero, Nat.add_zero]; exact tmSignSum_le _ _ (Nat.le_refl _)
                | succ m ihm =>
                  intro a
                  have h1 := tmSignSum_step_left (2 * a) (2 * a + 2 * (m + 1)) (by omega)
                  have h2 := tmSignSum_step_left (2 * a + 1) (2 * a + 2 * (m + 1)) (by omega)
                  rw [h1, h2]
                  have hidx : 2 * a + 2 * (m + 1) = 2 * (a + 1) + 2 * m := by omega
                  have hidx2 : 2 * a + 1 + 1 = 2 * (a + 1) := by omega
                  rw [hidx, hidx2, ihm (a + 1), Int.add_zero]
                  have hp := tmSign_pair_cancel a
                  omega
              have h1 := tmSignSum_step_left A B (by omega)
              have hB_eq : B = (B - 1) + 1 := by omega
              rw [h1]
              conv => lhs; rw [hB_eq]
              conv => rhs; rw [hB_eq]
              rw [tmSignSum_step_right (A + 1) (B - 1) (by omega)]
              have hmid : tmSignSum (A + 1) (B - 1) = 0 := by
                let a := (A + 1) / 2
                let k := (B - 1 - (A + 1)) / 2
                have ha : A + 1 = 2 * a := by dsimp [a]; omega
                have hb : B - 1 = 2 * a + 2 * k := by dsimp [a, k]; omega
                rw [ha, hb]; exact hpair_zero k a
              rw [hmid]
              rcases hval A with hA1 | hA2 <;> rcases hval (B - 1) with hB1 | hB2 <;> omega
  exact hmain (B - A) A B rfl

/-! ## 8. P0-1 First Ideal Entry: Exact `h`-adic Valuation & Ideal Transition Rules -/

/-- Exact-division valuation subtraction: for prime `h`, `v > 0`, `u > 0`, `v | u`,
    `vpNat h (u / v) + vpNat h v = vpNat h u`. -/
theorem vh_exact_div {h u v : Nat} (hh : IsPrime h) (hu : 0 < u) (hv : 0 < v) (hdvd : v ∣ u) :
    vpNat h (u / v) + vpNat h v = vpNat h u := by
  have hmul : (u / v) * v = u := Nat.div_mul_cancel hdvd
  have hqpos : 0 < u / v := by
    exact Classical.byContradiction fun h0 => by
      have : u / v = 0 := Nat.eq_zero_of_not_pos h0
      rw [this, Nat.zero_mul] at hmul; omega
  have h := congrArg (vpNat h) hmul
  rw [vpNat_mul hh hqpos hv] at h
  exact h

/-- Floor Case (i): if both `u, v ∈ hZ`, then the remainder `u - q*v ∈ hZ`. -/
theorem vh_floor_both_in_ideal (h u v q : Int) (hu : h ∣ u) (hv : h ∣ v) :
    h ∣ (u - q * v) :=
  Int.dvd_sub hu (Int.dvd_trans hv (Int.dvd_mul_left q v))

/-- Floor Case (ii) (`h`-unit divisor): if `gcd(v, h) = 1` and `h | u`,
    then `h | (u - q*v) <-> h | q`. -/
theorem vh_floor_unit_divisor_iff (h u v q : Int)
    (hunit : Nat.Coprime h.natAbs v.natAbs) (hu : h ∣ u) :
    h ∣ (u - q * v) ↔ h ∣ q := by
  constructor
  · intro hrem
    have hqv : h ∣ q * v := by
      have : q * v = u - (u - q * v) := by omega
      rw [this]; exact Int.dvd_sub hu hrem
    have hnat : h.natAbs ∣ q.natAbs * v.natAbs := by
      have := Int.natAbs_dvd_natAbs.mpr hqv
      simpa [Int.natAbs_mul] using this
    have hqnat : h.natAbs ∣ q.natAbs := hunit.dvd_of_dvd_mul_right hnat
    exact Int.natAbs_dvd_natAbs.mp hqnat
  · intro hq
    exact Int.dvd_sub hu (Int.dvd_trans hq (Int.dvd_mul_right q v))

/-- Floor Case (iii): if `h | v` and `¬ h | u`, then the remainder `u - q*v` NEVER enters `hZ`. -/
theorem vh_floor_nonideal_num (h u v q : Int) (hv : h ∣ v) (hnu : ¬ h ∣ u) :
    ¬ h ∣ (u - q * v) := by
  intro hrem
  apply hnu
  have : u = (u - q * v) + q * v := by omega
  rw [this]
  exact Int.dvd_add hrem (Int.dvd_trans hv (Int.dvd_mul_left q v))

/-! ## 9. Lemma 7.7: Base-Digit Packing of Inner-Product Parity -/

/-- Base-`B` polynomial encoding `X(x) = ∑_{i=0}^{k-1} x_i B^i`. -/
def encX (B : Nat) (x : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => encX B x k + x k * B ^ k

/-- Reversed base-`B` encoding `Y(y) = ∑_{j=0}^{n-1} y_j B^{m - j}`. -/
def encY (B m : Nat) (y : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => encY B m y n + y n * B ^ (m - n)

/-- Inner product `∑_{i=0}^{k-1} x_i y_i`. -/
def innerProd (x y : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => innerProd x y k + x k * y k

private def hiY (B : Nat) (y : Nat → Nat) (i : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => hiY B y i n + if n < i then y n * B ^ (i - 1 - n) else 0

private def loY (B m : Nat) (y : Nat → Nat) (i : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => loY B m y i n + if i < n then y n * B ^ (m + i - n) else 0

private theorem mul_encY_decomp (B m : Nat) (y : Nat → Nat) (i : Nat) (hi : i < m) :
    ∀ n, n ≤ m →
      B ^ i * encY B m y n =
        B ^ (m + 1) * hiY B y i n + (if i < n then y i else 0) * B ^ m + loY B m y i n := by
  intro n hn
  induction n with
  | zero => simp [encY, hiY, loY]
  | succ k ih =>
    have ih' := ih (by omega)
    dsimp [encY, hiY, loY]
    rw [Nat.mul_add, ih']
    have hpow : B ^ i * (y k * B ^ (m - k)) = y k * B ^ (m + i - k) := by
      have h1 : B ^ i * B ^ (m - k) = B ^ (i + (m - k)) := (Nat.pow_add B i (m - k)).symm
      have h2 : i + (m - k) = m + i - k := by omega
      calc B ^ i * (y k * B ^ (m - k))
          = y k * (B ^ i * B ^ (m - k)) := by grind
        _ = y k * B ^ (m + i - k) := by rw [h1, h2]
    rw [hpow]
    by_cases hlt : k < i
    · have h1 : ¬ (i < k) := by omega
      have h2 : ¬ (i < k + 1) := by omega
      have hpow2 : B ^ (m + 1) * (y k * B ^ (i - 1 - k)) = y k * B ^ (m + i - k) := by
        have h3 : B ^ (m + 1) * B ^ (i - 1 - k) = B ^ (m + 1 + (i - 1 - k)) :=
          (Nat.pow_add B (m + 1) (i - 1 - k)).symm
        have h4 : m + 1 + (i - 1 - k) = m + i - k := by omega
        calc B ^ (m + 1) * (y k * B ^ (i - 1 - k))
            = y k * (B ^ (m + 1) * B ^ (i - 1 - k)) := by grind
          _ = y k * B ^ (m + i - k) := by rw [h3, h4]
      simp only [hlt, h1, h2, ↓reduceIte, Nat.add_zero]
      rw [Nat.mul_add, hpow2]; omega
    · by_cases heq : k = i
      · subst heq
        have h1 : ¬ (k < k) := by omega
        have h2 : k < k + 1 := by omega
        have hsub : m + k - k = m := by omega
        simp only [h1, h2, hsub, ↓reduceIte, Nat.add_zero, Nat.zero_mul]
        omega
      · have hgt : i < k := by omega
        have h2 : i < k + 1 := by omega
        simp only [hlt, hgt, h2, ↓reduceIte, Nat.add_zero]
        omega

private theorem loY_bound (B m : Nat) (hB : 2 ≤ B) (y : Nat → Nat)
    (hy : ∀ j, j < m → y j ≤ 1) (i : Nat) (hi : i < m) :
    ∀ n, n ≤ m →
      (B - 1) * loY B m y i n + (if i < n then B ^ (m + i + 1 - n) else B ^ m) ≤ B ^ m := by
  intro n hn
  induction n with
  | zero => simp [loY]
  | succ k ih =>
    have ih' := ih (by omega)
    dsimp [loY]
    by_cases hgt : i < k
    · have h2 : i < k + 1 := by omega
      simp only [hgt, h2, ↓reduceIte] at ih' ⊢
      have hyk : y k ≤ 1 := hy k (by omega)
      have hterm : y k * B ^ (m + i - k) ≤ B ^ (m + i - k) := by
        calc y k * B ^ (m + i - k) ≤ 1 * B ^ (m + i - k) := Nat.mul_le_mul_right _ hyk
          _ = B ^ (m + i - k) := Nat.one_mul _
      have hB1 : (B - 1) * B ^ (m + i - k) + B ^ (m + i - k) = B ^ (m + i + 1 - k) := by
        have hsub : m + i + 1 - k = (m + i - k) + 1 := by omega
        rw [hsub, Nat.pow_succ]
        have : (B - 1) + 1 = B := by omega
        calc (B - 1) * B ^ (m + i - k) + B ^ (m + i - k)
            = ((B - 1) + 1) * B ^ (m + i - k) := by grind
          _ = B * B ^ (m + i - k) := by rw [this]
          _ = B ^ (m + i - k) * B := Nat.mul_comm _ _
      have hexp : m + i + 1 - (k + 1) = m + i - k := by omega
      rw [hexp, Nat.mul_add]
      have hmul : (B - 1) * (y k * B ^ (m + i - k)) ≤ (B - 1) * B ^ (m + i - k) :=
        Nat.mul_le_mul_left (B - 1) hterm
      omega
    · simp only [hgt, ↓reduceIte, Nat.add_zero] at ih' ⊢
      by_cases h2 : i < k + 1
      · have heq : k = i := by omega
        subst heq
        have hsub : m + k + 1 - (k + 1) = m := by omega
        simp only [h2, hsub, ↓reduceIte]; exact ih'
      · simp only [h2, ↓reduceIte]; exact ih'

private theorem prod_decomp (B m : Nat) (hB : 2 ≤ B) (x y : Nat → Nat)
    (hx : ∀ i, i < m → x i ≤ 1) (hy : ∀ j, j < m → y j ≤ 1) :
    ∀ k, k ≤ m →
      ∃ H L : Nat,
        encX B x k * encY B m y m = B ^ (m + 1) * H + innerProd x y k * B ^ m + L ∧
        (B - 1) * L + k ≤ k * B ^ m := by
  intro k hk
  induction k with
  | zero =>
    refine ⟨0, 0, ?_, ?_⟩ <;> simp [encX, innerProd]
  | succ r ih =>
    rcases ih (by omega) with ⟨H0, L0, heq0, hL0⟩
    have hr : r < m := by omega
    have hxr : x r ≤ 1 := hx r hr
    have hmul := mul_encY_decomp B m y r hr m (Nat.le_refl m)
    simp only [hr, ↓reduceIte] at hmul
    have hlo := loY_bound B m hB y hy r hr m (Nat.le_refl m)
    simp only [hr, ↓reduceIte] at hlo
    have hpow_pos : 1 ≤ B ^ (m + r + 1 - m) := Nat.pow_pos (by omega : 0 < B)
    have hlo_strict : (B - 1) * loY B m y r m + 1 ≤ B ^ m := by omega
    have hterm_lo : (B - 1) * (x r * loY B m y r m) + 1 ≤ B ^ m := by
      have h1 : x r * loY B m y r m ≤ loY B m y r m := by
        calc x r * loY B m y r m ≤ 1 * loY B m y r m := Nat.mul_le_mul_right _ hxr
          _ = loY B m y r m := Nat.one_mul _
      have h2 := Nat.mul_le_mul_left (B - 1) h1
      omega
    refine ⟨H0 + x r * hiY B y r m, L0 + x r * loY B m y r m, ?_, ?_⟩
    · dsimp [encX, innerProd]
      rw [Nat.add_mul, heq0]
      have hstep : x r * B ^ r * encY B m y m =
          B ^ (m + 1) * (x r * hiY B y r m) + x r * y r * B ^ m + x r * loY B m y r m := by
        calc x r * B ^ r * encY B m y m
            = x r * (B ^ r * encY B m y m) := Nat.mul_assoc _ _ _
          _ = x r * (B ^ (m + 1) * hiY B y r m + y r * B ^ m + loY B m y r m) := by rw [hmul]
          _ = B ^ (m + 1) * (x r * hiY B y r m) + x r * y r * B ^ m + x r * loY B m y r m := by
              grind
      rw [hstep, Nat.mul_add, Nat.add_mul]; omega
    · rw [Nat.mul_add, Nat.add_mul, Nat.one_mul]; omega

/-- **Lemma 7.7 (Base-Digit Packing of Inner-Product Parity)**:
    For `m ≥ 1`, even `B ≥ 2 * m + 2`, and `x, y ∈ {0, 1}^m`,
      `⌊X(x) * Y(y) / B^m⌋ ≡ ∑_{i=0}^{m-1} x_i * y_i (mod 2)`. -/
theorem ip_packing_parity (m B : Nat) (hm : 1 ≤ m) (hBeven : B % 2 = 0) (hB : 2 * m + 2 ≤ B)
    (x y : Nat → Nat) (hx : ∀ i, i < m → x i ≤ 1) (hy : ∀ j, j < m → y j ≤ 1) :
    ((encX B x m * encY B m y m) / B ^ m) % 2 = innerProd x y m % 2 := by
  have hB2 : 2 ≤ B := by omega
  rcases prod_decomp B m hB2 x y hx hy m (Nat.le_refl m) with ⟨H, L, heq, hL⟩
  have hBm_pos : 0 < B ^ m := Nat.pow_pos (by omega : 0 < B)
  have hL_lt : L < B ^ m := by
    have hmul : (B - 1) * L < (B - 1) * B ^ m := by
      have hm_lt : m ≤ B - 1 := by omega
      have hstep : m * B ^ m ≤ (B - 1) * B ^ m := Nat.mul_le_mul_right (B ^ m) hm_lt
      omega
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hrew : encX B x m * encY B m y m = B ^ m * (B * H + innerProd x y m) + L := by
    have hpow : B ^ (m + 1) = B ^ m * B := Nat.pow_succ B m
    rw [heq, hpow]; grind
  rw [hrew, Nat.mul_add_div hBm_pos, Nat.div_eq_of_lt hL_lt, Nat.add_zero]
  have hBH : (B * H) % 2 = 0 := by
    rw [Nat.mul_mod, hBeven]; simp
  rw [Nat.add_mod, hBH, Nat.zero_add, Nat.mod_mod]

/-! ### 10. Truth-Table Bit Extraction (Free-Constant Collapse Core) -/

/-- Truth-table integer `P_f = ∑_{y=0}^{N-1} f(y) * 2^y`. -/
def truthTableInt (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | N + 1 => truthTableInt f N + f N * 2 ^ N

private theorem truthTableInt_lt (f : Nat → Nat) (hf : ∀ y, f y ≤ 1) :
    ∀ N, truthTableInt f N < 2 ^ N
  | 0 => by simp [truthTableInt]
  | N + 1 => by
    have ih := truthTableInt_lt f hf N
    have hfn : f N ≤ 1 := hf N
    have hmul : f N * 2 ^ N ≤ 1 * 2 ^ N := Nat.mul_le_mul_right (2 ^ N) hfn
    dsimp [truthTableInt]
    rw [Nat.pow_succ]
    omega

/-- **Theorem (Free-Constant Collapse Discrete Core)**:
    For any Boolean function `f : Nat → Nat` (`f y ≤ 1`), `P_f = ∑_{y < N} f(y) 2^y`
    satisfies `⌊P_f / 2^x⌋ mod 2 = f(x)` for every `0 ≤ x < N`. -/
theorem truth_table_bit_extract (f : Nat → Nat) (hf : ∀ y, f y ≤ 1) :
    ∀ (N x : Nat), x < N → (truthTableInt f N / 2 ^ x) % 2 = f x := by
  intro N
  induction N with
  | zero => intro x hx; omega
  | succ N ih =>
    intro x hx
    have hpow_pos : 0 < 2 ^ x := Nat.pow_pos (by omega : 0 < 2)
    by_cases hEq : x = N
    · subst hEq
      dsimp [truthTableInt]
      have hlt := truthTableInt_lt f hf x
      rw [Nat.add_comm, Nat.mul_comm (f x) (2 ^ x), Nat.mul_add_div hpow_pos,
          Nat.div_eq_of_lt hlt, Nat.add_zero]
      have hfx := hf x
      omega
    · have hlt : x < N := by omega
      have hsplit : N = x + 1 + (N - x - 1) := by omega
      have hpowN : 2 ^ N = 2 ^ x * (2 * 2 ^ (N - x - 1)) := by
        calc 2 ^ N = 2 ^ (x + 1 + (N - x - 1)) := congrArg (2 ^ ·) hsplit
          _ = 2 ^ (x + 1) * 2 ^ (N - x - 1) := Nat.pow_add 2 (x + 1) (N - x - 1)
          _ = (2 ^ x * 2) * 2 ^ (N - x - 1) := by rw [Nat.pow_succ]
          _ = 2 ^ x * (2 * 2 ^ (N - x - 1)) := Nat.mul_assoc _ _ _
      dsimp [truthTableInt]
      have hrew : truthTableInt f N + f N * 2 ^ N =
          2 ^ x * (2 * (f N * 2 ^ (N - x - 1))) + truthTableInt f N := by
        rw [hpowN]; grind
      rw [hrew, Nat.mul_add_div hpow_pos]
      have heven : (2 * (f N * 2 ^ (N - x - 1))) % 2 = 0 := by omega
      rw [Nat.add_mod, heven, Nat.zero_add, Nat.mod_mod]
      exact ih x hlt

/-! ### 11. Boolean Multilinear Convex-Combination Bound (Parallel Real Linear Floor Core) -/

/-- Scaled multilinear extension `∑_{v ∈ {0,1}^k} Φ(v) ∏_{i < k} (M + (-1)^{v_i} p_i)`. -/
def multilinearExt (M : Int) (p : Nat → Int) : (k : Nat) → (Nat → Int) → Int
  | 0, Phi => Phi 0
  | k + 1, Phi =>
      (M + p k) * multilinearExt M p k (fun v => Phi v) +
      (M - p k) * multilinearExt M p k (fun v => Phi (v + 2 ^ k))

/-- **Theorem (Boolean Multilinear Convex-Combination Bound)**:
    If `M ≥ 0`, `-M ≤ p_i ≤ M` for all `i`, and `-1 ≤ Φ(v) ≤ 1` for all `v`, then
    `|multilinearExt M p k Phi| ≤ (2 * M)^k`. Dividing by `(2 * M)^k` yields the
    pointwise `|Φ̃(x)| ≤ 1` bound used in the parallel arbitrary-real linear floor proof. -/
theorem boolean_convex_combination_bound (M : Int) (p : Nat → Int)
    (hp : ∀ i, -M ≤ p i ∧ p i ≤ M) :
    ∀ (k : Nat) (Phi : Nat → Int),
      (∀ v, -1 ≤ Phi v ∧ Phi v ≤ 1) →
      -(2 * M) ^ k ≤ multilinearExt M p k Phi ∧ multilinearExt M p k Phi ≤ (2 * M) ^ k := by
  intro k
  induction k with
  | zero =>
    intro Phi hPhi
    simpa [multilinearExt] using hPhi 0
  | succ k ih =>
    intro Phi hPhi
    have hL := ih (fun v => Phi v) (fun v => hPhi v)
    have hR := ih (fun v => Phi (v + 2 ^ k)) (fun v => hPhi (v + 2 ^ k))
    have hpk := hp k
    have ha : 0 ≤ M + p k := by omega
    have hb : 0 ≤ M - p k := by omega
    let B : Int := (2 * M) ^ k
    have hL1 : (M + p k) * (-B) ≤ (M + p k) * multilinearExt M p k (fun v => Phi v) :=
      Int.mul_le_mul_of_nonneg_left hL.1 ha
    have hL2 : (M + p k) * multilinearExt M p k (fun v => Phi v) ≤ (M + p k) * B :=
      Int.mul_le_mul_of_nonneg_left hL.2 ha
    have hR1 : (M - p k) * (-B) ≤ (M - p k) * multilinearExt M p k (fun v => Phi (v + 2 ^ k)) :=
      Int.mul_le_mul_of_nonneg_left hR.1 hb
    have hR2 : (M - p k) * multilinearExt M p k (fun v => Phi (v + 2 ^ k)) ≤ (M - p k) * B :=
      Int.mul_le_mul_of_nonneg_left hR.2 hb
    have hpow : (2 * M) ^ (k + 1) = (2 * M) * B := by
      dsimp [B]
      rw [Int.pow_succ, Int.mul_comm]
    dsimp [multilinearExt]
    constructor
    · have hsum : (M + p k) * (-B) + (M - p k) * (-B) = -((2 * M) ^ (k + 1)) := by
        rw [hpow]; grind
      omega
    · have hsum : (M + p k) * B + (M - p k) * B = (2 * M) ^ (k + 1) := by
        rw [hpow]; grind
      omega

/-! ### 12. Route C: Exact-Division-Only `IDEM_n` Chart Bound & Right-Shear Ideal Core -/

/-- **Theorem (Grid-Chart Size Bound for Floor-Free Exact-Division-Only `IDEM_n`)**:
    On the `SL_2` chart `M_0(u,v,z) = [[1+uv, u+z(1+uv)], [v, 1+vz]]` with `1 ≤ u, v, z ≤ S`,
    the coordinates `(N_0, E_0, R_0)` satisfy `E_0^2 = E_0 + N_0 * R_0` and
    `N_0 ≤ 6 * S^5`, `E_0 ≤ 6 * S^5`, `R_0 ≤ 6 * S^5`. -/
theorem idem_grid_chart_size_bound (u v z S : Nat)
    (hu1 : 1 ≤ u) (hu : u ≤ S) (hv : v ≤ S) (hz : z ≤ S) :
    let h0 := 1 + u * v
    let g0 := u + z * h0
    let a0 := v
    let b0 := 1 + v * z
    let N0 := h0 * g0
    let E0 := h0 * b0
    let R0 := a0 * b0
    E0 * E0 = E0 + N0 * R0 ∧ N0 ≤ 6 * S ^ 5 ∧ E0 ≤ 6 * S ^ 5 ∧ R0 ≤ 6 * S ^ 5 := by
  dsimp only
  have hS : 1 ≤ S := by omega
  have hS2 : 1 ≤ S * S := Nat.mul_pos hS hS
  have hS3 : 1 ≤ S * S * S := Nat.mul_pos hS2 hS
  have huv : u * v ≤ S * S := Nat.mul_le_mul hu hv
  have hvz : v * z ≤ S * S := Nat.mul_le_mul hv hz
  have hh0 : 1 + u * v ≤ 2 * (S * S) := by omega
  have hzh0 : z * (1 + u * v) ≤ S * (2 * (S * S)) := Nat.mul_le_mul hz hh0
  have huS3 : u ≤ S * (S * S) := by
    calc u ≤ S := hu
      _ = S * 1 := (Nat.mul_one S).symm
      _ ≤ S * (S * S) := Nat.mul_le_mul_left S hS2
  have hg0 : u + z * (1 + u * v) ≤ 3 * (S * S * S) := by
    have : S * (2 * (S * S)) = 2 * (S * S * S) := by grind
    have : S * (S * S) = S * S * S := by grind
    omega
  have hb0 : 1 + v * z ≤ 2 * (S * S) := by omega
  have hN0 : (1 + u * v) * (u + z * (1 + u * v)) ≤ 6 * S ^ 5 := by
    have hmul := Nat.mul_le_mul hh0 hg0
    have hpow : 2 * (S * S) * (3 * (S * S * S)) = 6 * S ^ 5 := by grind
    omega
  have hE0 : (1 + u * v) * (1 + v * z) ≤ 6 * S ^ 5 := by
    have hmul := Nat.mul_le_mul hh0 hb0
    have h4 : 2 * (S * S) * (2 * (S * S)) = 4 * (S * S * S * S) := by grind
    have hS4 : S * S * S * S ≤ S ^ 5 := by
      have h5 : S ^ 5 = (S * S * S * S) * S := by grind
      calc S * S * S * S = (S * S * S * S) * 1 := (Nat.mul_one _).symm
        _ ≤ (S * S * S * S) * S := Nat.mul_le_mul_left _ hS
        _ = S ^ 5 := h5.symm
    omega
  have hR0 : v * (1 + v * z) ≤ 6 * S ^ 5 := by
    have hmul := Nat.mul_le_mul hv hb0
    have h2 : S * (2 * (S * S)) = 2 * (S * S * S) := by grind
    have hS35 : S * S * S ≤ S ^ 5 := by
      have h5 : S ^ 5 = (S * S * S) * (S * S) := by grind
      calc S * S * S = (S * S * S) * 1 := (Nat.mul_one _).symm
        _ ≤ (S * S * S) * (S * S) := Nat.mul_le_mul_left _ hS2
        _ = S ^ 5 := h5.symm
    omega
  refine ⟨?_, hN0, hE0, hR0⟩
  grind

/-- **Theorem (Right-Column Shear Ideal Identities)**:
    For any `SL_2` matrix `(h, g0; a0, b0)` (`h * b0 - g0 * a0 = 1`), the right-column shear
    `M(K) = (h, g0 + K * h; a0, b0 + K * a0)` preserves determinant `1`, satisfies
    `N(K) = h * g0 + K * h^2`, `E(K) = h * b0 + K * h * a0`, `R(K) = a0 * b0 + K * a0^2`,
    and keeps `h ∣ N(K)` and `h ∣ E(K)` for every `K`. -/
theorem idem_right_shear_mod_h (h g0 a0 b0 K : Int) (hdet : h * b0 - g0 * a0 = 1) :
    let gK := g0 + K * h
    let bK := b0 + K * a0
    let NK := h * gK
    let EK := h * bK
    let RK := a0 * bK
    h * bK - gK * a0 = 1 ∧
    NK = h * g0 + K * (h * h) ∧
    EK = h * b0 + K * (h * a0) ∧
    RK = a0 * b0 + K * (a0 * a0) ∧
    h ∣ NK ∧ h ∣ EK := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ⟨g0 + K * h, rfl⟩, ⟨b0 + K * a0, rfl⟩⟩ <;> grind

/-! ### 13. v1.3.0 Non-Freezing Cores: Near-Balanced Rational Identity & Depth-d Coupling Bound -/

/-- **Theorem (Two-Step Near-Balanced Polynomial Division Core)**:
    For any integers `c, pLead, x, Q, Qrest, P` with `P = pLead * x * Q + P1` (wait: exact two-step
    elimination of degrees `d+1` and `d`), writing `P1 = c * P - pLead * x * Q` and
    `R = c * P1 - p1Lead * Q`, we have the exact identity
    `c^2 * P = (c * pLead * x + p1Lead) * Q + R`. -/
theorem near_balanced_rational_decomp (c pLead p1Lead x P Q : Int) :
    let P1 := c * P - pLead * x * Q
    let R := c * P1 - p1Lead * Q
    c * c * P = (c * pLead * x + p1Lead) * Q + R := by
  dsimp only
  grind

/-- Exact upper-bound recurrence for the effective lower-triangular coupling matrix
    `C = (I - A)^{-1} A` of a depth-`d` nested linear floor:
    `C_bound A 0 = A`, `C_bound A (k + 1) = A + A * ∑_{s=0}^{k} C_bound A s`. -/
def couplingSumBound (A : Nat) : Nat → Nat
  | 0 => A
  | k + 1 => A + A * couplingSumBound A k + couplingSumBound A k

/-- **Theorem (Depth-`d` Lower-Triangular Coupling Geometric Bound)**:
    The cumulative sum `S_k` of the first `k + 1` off-diagonal layers of `C = (I - A)^{-1} A`
    satisfies `couplingSumBound A k + 1 = (A + 1) ^ (k + 1)`, so every effective coupling
    entry satisfies `|c_{j,i}| ≤ (A + 1)^(j - i) - 1 < (A + 1)^d`. -/
theorem depth_d_coupling_bound (A : Nat) :
    ∀ k : Nat, couplingSumBound A k + 1 = (A + 1) ^ (k + 1) := by
  intro k
  induction k with
  | zero =>
    simp [couplingSumBound]
  | succ k ih =>
    dsimp [couplingSumBound]
    rw [Nat.pow_succ]
    have hmul : (A + 1) ^ (k + 1) * (A + 1) = (couplingSumBound A k + 1) * (A + 1) := by
      rw [ih]
    grind

end B05Lean
