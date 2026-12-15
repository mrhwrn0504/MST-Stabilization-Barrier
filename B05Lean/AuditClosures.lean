import Std
import B05Lean.SandwichAndB02Filter

/-!
# B05Lean.AuditClosures
Zero-dependency Lean 4.36.0 formalization of all newly audited algebraic,
number-theoretic, and counterexample closures:
  1. `square_witness_between_consec_squares`: non-square witness `s^2 + M` on `M | z`.
  2. `idem_gcd_coprime_iff` & `gcd_lift_direction_counterexample`: exact `O(1)`
     coprimality predicate under IDEM promise and `(9,2) -> (83,9)` lift refutation.
  3. `idem_lower_shear_coords`, `idem_upper_shear_coords`, `idem_grid_chart_det`,
     `idem_col_scale_invariance`: exact algebraic core of the direct IDEM grid bound.
  4. `round6_four_remainder_identities` & `round6_UV_identity`: exact four floor
     remainder formulas `Vh, Ub, Ug, Va` and `P = UV`.
  5. `pure_caseB_remainder_powering`, `pure_caseB_even_plus_powering`, and
     `p02_chained_quotient_step`: exact geometric powering identities for Pure Case-B
     blow-up and the P0-2 (Round 8B) reversed-jet innovation counterexample.
  6. `modelB_register_growth` & `factor_sensitive_exponent_bound`: exact zero-constant
     register bound `B_t <= B_0^(2^t)` and factor-sensitive exponent bound `b*e <= a*2^T`.
-/

namespace B05Lean

/-! ## 1. Square-Testing Witness on Multiples of `M` -/

/-- For `M > 0`, `B > 0`, setting `s = M * B` gives `B <= s^2 < s^2 + M < (s + 1)^2`
    with both `s^2` and `s^2 + M` divisible by `M` (so `s^2 + M` is strictly non-square). -/
theorem square_witness_between_consec_squares (M B : Nat) (hM : 0 < M) (hB : 0 < B) :
    let s := M * B
    B ≤ s * s ∧ M ∣ s * s ∧ M ∣ (s * s + M) ∧
    s * s < s * s + M ∧ s * s + M < (s + 1) * (s + 1) := by
  intro s
  have hs_ge_M : M ≤ s := by
    calc M = M * 1 := (Nat.mul_one M).symm
      _ ≤ M * B := Nat.mul_le_mul_left M hB
  have hs_ge_B : B ≤ s := by
    calc B = 1 * B := (Nat.one_mul B).symm
      _ ≤ M * B := Nat.mul_le_mul_right B hM
  have hs_pos : 0 < s := Nat.mul_pos hM hB
  have hB_le_sq : B ≤ s * s := by
    calc B ≤ s := hs_ge_B
      _ = s * 1 := (Nat.mul_one s).symm
      _ ≤ s * s := Nat.mul_le_mul_left s hs_pos
  have hdvd1 : M ∣ s * s := ⟨B * s, by dsimp [s]; ac_rfl⟩
  have hdvd2 : M ∣ s * s + M := Nat.dvd_add hdvd1 (Nat.dvd_refl M)
  have hlt1 : s * s < s * s + M := by omega
  have hexp : (s + 1) * (s + 1) = s * s + 2 * s + 1 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
  have hlt2 : s * s + M < (s + 1) * (s + 1) := by rw [hexp]; omega
  exact ⟨hB_le_sq, hdvd1, hdvd2, hlt1, hlt2⟩

/-! ## 2. IDEM-GCD Bridge Audit & Exact Lift Counterexample -/

/-- Under the IDEM divisibility promise `b | a * (a - 1)` with `a >= 1`,
    coprimality `gcd(a, b) = 1` is equivalent to `b | (a - 1)` (decidable in `O(1)` Model B ops). -/
theorem idem_gcd_coprime_iff (a b : Nat) (ha : 1 ≤ a) (hprom : b ∣ a * (a - 1)) :
    Nat.gcd a b = 1 ↔ b ∣ (a - 1) := by
  constructor
  · intro hcop
    have hcop' : Nat.Coprime b a := by
      unfold Nat.Coprime; rw [Nat.gcd_comm]; exact hcop
    exact hcop'.dvd_of_dvd_mul_left hprom
  · intro hd
    have hd1 : Nat.gcd a b ∣ a := Nat.gcd_dvd_left a b
    have hd2 : Nat.gcd a b ∣ b := Nat.gcd_dvd_right a b
    have hd3 : Nat.gcd a b ∣ a - 1 := Nat.dvd_trans hd2 hd
    have hsub : a - (a - 1) = 1 := by omega
    have hd_one : Nat.gcd a b ∣ 1 := by
      rw [← hsub]; exact Nat.dvd_sub hd1 hd3
    exact Nat.eq_one_of_dvd_one hd_one

/-- Machine-checked counterexample to Mansour GCD generator lift preserving IDEM:
    `(9, 2)` satisfies `2 | 9*8`, lifting with `lambda=1, delta=2` gives `(83, 9)`
    with same gcd `1`, yet `83*82 % 9 = 2 != 0` so `9 ∤ 83*(83-1)`. -/
theorem gcd_lift_direction_counterexample :
    (2 ∣ 9 * (9 - 1)) ∧ (83 * (83 - 1)) % 9 = 2 ∧ ¬ (9 ∣ 83 * (83 - 1)) ∧
    Nat.gcd 83 9 = Nat.gcd 9 2 := by
  decide

/-! ## 3. Direct IDEM Grid Bound: Shears, Chart, and Column Scaling -/

def B_shear (lam : Int) : Mat2 := { a11 := 1, a12 := 0, a21 := lam, a22 := 1 }
def U_shear (w : Int) : Mat2 := { a11 := 1, a12 := w, a21 := 0, a22 := 1 }

/-- Exact IDEM coordinate action of lower shear `B_lam * M`. -/
theorem idem_lower_shear_coords (M : Mat2) (lam : Int) (hdet : M.det = 1) :
    let M' := (B_shear lam).mul M
    let N := M.a11 * M.a12; let E := M.a11 * M.a22; let R := M.a21 * M.a22
    M'.det = 1 ∧
    M'.a11 * M'.a12 = N ∧
    M'.a11 * M'.a22 = E + lam * N ∧
    M'.a21 * M'.a22 = R + lam * (2 * E - 1) + lam * lam * N := by
  intro M' N E R
  dsimp [M', N, E, R, B_shear, Mat2.mul, Mat2.det] at hdet ⊢
  grind

/-- Exact IDEM coordinate action of upper shear `U_w * M`. -/
theorem idem_upper_shear_coords (M : Mat2) (w : Int) (hdet : M.det = 1) :
    let M' := (U_shear w).mul M
    let N := M.a11 * M.a12; let E := M.a11 * M.a22; let R := M.a21 * M.a22
    M'.det = 1 ∧
    M'.a11 * M'.a12 = N + w * (2 * E - 1) + w * w * R ∧
    M'.a11 * M'.a22 = E + w * R ∧
    M'.a21 * M'.a22 = R := by
  intro M' N E R
  dsimp [M', N, E, R, U_shear, Mat2.mul, Mat2.det] at hdet ⊢
  grind

/-- Exact `SL_2` determinant-1 parameterization chart `M0(u, v, z)`. -/
theorem idem_grid_chart_det (u v z : Int) :
    let M0 : Mat2 := { a11 := 1 + u * v, a12 := u + z * (1 + u * v), a21 := v, a22 := 1 + v * z }
    M0.det = 1 := by
  intro M0; dsimp [M0, Mat2.det]; grind

/-- Column scaling `(h, a) -> t*(h, a)`, `(g, b) -> t⁻¹*(g, b)` over `Rat` preserves
    `det = 1` and all three IDEM coordinates `(N, E, R)` identically. -/
theorem idem_col_scale_invariance (h g a b t : Rat) (ht : t ≠ 0) :
    (t * h) * (t⁻¹ * g) = h * g ∧
    (t * h) * (t⁻¹ * b) = h * b ∧
    (t * a) * (t⁻¹ * b) = a * b ∧
    (t * h) * (t⁻¹ * b) - (t⁻¹ * g) * (t * a) = h * b - g * a := by
  have hti : t * t⁻¹ = 1 := Rat.mul_inv_cancel t ht
  have hit : t⁻¹ * t = 1 := by rw [Rat.mul_comm]; exact hti
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc (t * h) * (t⁻¹ * g) = (t * t⁻¹) * (h * g) := by grind
      _ = h * g := by rw [hti, Rat.one_mul]
  · calc (t * h) * (t⁻¹ * b) = (t * t⁻¹) * (h * b) := by grind
      _ = h * b := by rw [hti, Rat.one_mul]
  · calc (t * a) * (t⁻¹ * b) = (t * t⁻¹) * (a * b) := by grind
      _ = a * b := by rw [hti, Rat.one_mul]
  · calc (t * h) * (t⁻¹ * b) - (t⁻¹ * g) * (t * a)
        = (t * t⁻¹) * (h * b) - (t⁻¹ * t) * (g * a) := by grind
      _ = h * b - g * a := by rw [hti, hit, Rat.one_mul, Rat.one_mul]

/-! ## 4. Round 6: Four Floor Remainder Identities and `P = UV` -/

/-- Exact algebraic identities for `M = M1 * S1(K) * M2` yielding linear multiples
    `V*h`, `U*b`, `U*g`, `V*a` and the product `X^2 R - X Y (2E-1) + Y^2 N = U * V`. -/
theorem round6_four_remainder_identities (M1 M2 : Mat2) (K : Int)
    (h1 : M1.det = 1) (h2 : M2.det = 1) :
    let X := M1.a11 + M1.a12
    let Y := M1.a21 + M1.a22
    let U := M2.a11 + M2.a21
    let V := M2.a12 + M2.a22
    let M := (M1.mul (S1 K)).mul M2
    let h := M.a11; let g := M.a12; let a := M.a21; let b := M.a22
    let N := h * g; let E := h * b; let R := a * b
    X * E - Y * N = V * h ∧
    X * E * E - N * (X * R + Y) = V * h ∧
    X * R - Y * E = U * b ∧
    R * (Y * N + X) - Y * E * E = U * b ∧
    N * (X * R - Y) - X * (E - 1) * (E - 1) = U * g ∧
    Y * (E - 1) * (E - 1) - R * (Y * N - X) = V * a ∧
    X * X * R - X * Y * (2 * E - 1) + Y * Y * N = U * V := by
  intro X Y U V M h g a b N E R
  have hdetM : h * b - g * a = 1 := sandwich_det_one M1 M2 K h1 h2
  have hVhUg : V * h - U * g = X := by
    dsimp [X, U, V, M, h, g, Mat2.mul, S1, Mat2.det] at h2 ⊢; grind
  have hVaUb : V * a - U * b = Y := by
    dsimp [Y, U, V, M, a, b, Mat2.mul, S1, Mat2.det] at h2 ⊢; grind
  have hXbYg : X * b - Y * g = V := by
    dsimp [X, Y, V, M, g, b, Mat2.mul, S1, Mat2.det] at h1 ⊢; grind
  have hXaYh : X * a - Y * h = U := by
    dsimp [X, Y, U, M, h, a, Mat2.mul, S1, Mat2.det] at h1 ⊢; grind
  have hid : E * E - E = N * R := by dsimp [N, E, R]; grind
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [N, E]; grind
  · dsimp [N, E, R]; grind
  · dsimp [E, R]; grind
  · dsimp [N, E, R]; grind
  · dsimp [N, E, R]; grind
  · dsimp [N, E, R]; grind
  · dsimp [N, E, R]; grind

/-! ## 5. Pure Case-B Remainder Powering & P0-2 Reversed-Jet Blow-Up Counterexample -/

/-- Exact geometric sum `∑_{i=0}^{D-1} M^i x^{D-1-i}`. -/
def geomSum (x M : Int) : Nat → Int
  | 0 => 0
  | d + 1 => x ^ d + M * geomSum x M d

theorem geomSum_identity (x M : Int) (D : Nat) :
    x ^ D = (x - M) * geomSum x M D + M ^ D := by
  induction D with
  | zero => simp [geomSum]
  | succ d ih =>
    dsimp [geomSum]
    rw [Int.pow_succ, Int.pow_succ]
    grind

/-- Exact floor quotient and remainder for Pure Case-B powering `x^D / (x - M)`. -/
theorem pure_caseB_remainder_powering (x M : Int) (D : Nat)
    (hM : 0 ≤ M) (hgap : M ^ D < x - M) :
    x ^ D / (x - M) = geomSum x M D ∧ x ^ D - (x - M) * (x ^ D / (x - M)) = M ^ D := by
  have hMD_nonneg : 0 ≤ M ^ D := Int.pow_nonneg hM
  have hden_pos : 0 < x - M := Int.lt_of_le_of_lt hMD_nonneg hgap
  have hid : x ^ D = M ^ D + (x - M) * geomSum x M D := by
    have := geomSum_identity x M D; omega
  have hq : x ^ D / (x - M) = geomSum x M D := by
    rw [hid, Int.add_mul_ediv_left _ _ (Int.ne_of_gt hden_pos),
        Int.ediv_eq_zero_of_lt hMD_nonneg hgap]
    omega
  refine ⟨hq, ?_⟩
  rw [hq]; omega

/-- Alternating geometric sum for even `D = 2*k` dividing by `E + M`. -/
theorem pure_caseB_even_plus_powering (E M : Int) (k : Nat)
    (hM : 0 ≤ M) (hgap : M ^ (2 * k) < E + M) :
    E ^ (2 * k) / (E + M) = geomSum E (-M) (2 * k) ∧
    E ^ (2 * k) - (E + M) * (E ^ (2 * k) / (E + M)) = M ^ (2 * k) := by
  have heven : (-M) ^ (2 * k) = M ^ (2 * k) := by
    rw [Int.pow_mul, Int.pow_mul]
    have hsq : (-M) ^ 2 = M ^ 2 := by
      simp [Int.pow_succ]; grind
    rw [hsq]
  have hid : E ^ (2 * k) = M ^ (2 * k) + (E + M) * geomSum E (-M) (2 * k) := by
    have h := geomSum_identity E (-M) (2 * k)
    rw [heven] at h
    have hsub : E - (-M) = E + M := by omega
    rw [hsub] at h; omega
  have hMD_nonneg : 0 ≤ M ^ (2 * k) := Int.pow_nonneg hM
  have hden_pos : 0 < E + M := Int.lt_of_le_of_lt hMD_nonneg hgap
  have hq : E ^ (2 * k) / (E + M) = geomSum E (-M) (2 * k) := by
    rw [hid, Int.add_mul_ediv_left _ _ (Int.ne_of_gt hden_pos),
        Int.ediv_eq_zero_of_lt hMD_nonneg hgap]
    omega
  refine ⟨hq, ?_⟩
  rw [hq]; omega

/-- **P0-2 (Round 8B) Reversed-Jet Blow-Up Counterexample (Both Exact Floor Steps)**:
    Proves that on the strictly chained quotient sequence
      `Q_{2j}   = x^(k-1) * (x - M)`
      `Q_{2j+1} = floor(x^(D+k-1) / Q_{2j})`
      `Q_{2j+2} = floor((Q_{2j} * Q_{2j+1}^2 + (x^k - x^(D+k-1)) * Q_{2j+1} + 1) / Q_{2j+1})`,
    every even step produces `Q_{2j+1} = geomSum x M D` with nonzero remainder `M^D * x^(k-1)`,
    and every odd step produces `Q_{2j+2} = x^(k-1) * (x - M^D)` with remainder `1`,
    driving the reversed-jet `[t^1]` coefficient from `-M` to `-M^D` at each 2-step stage! -/
theorem p02_chained_quotient_step (x M : Int) (D k : Nat)
    (hx : 0 < x) (hM : 0 ≤ M) (hgap : M ^ D < x - M) (hk : 1 ≤ k)
    (hQodd_gt1 : 1 < geomSum x M D) :
    let Q_prev := x ^ (k - 1) * (x - M)
    let P_even := x ^ (D + (k - 1))
    let Q_odd := P_even / Q_prev
    let P_odd := Q_prev * (Q_odd * Q_odd) + (x ^ k - P_even) * Q_odd + 1
    let Q_next := P_odd / Q_odd
    Q_odd = geomSum x M D ∧
    P_even - Q_prev * Q_odd = M ^ D * x ^ (k - 1) ∧
    Q_next = x ^ (k - 1) * (x - M ^ D) ∧
    P_odd - Q_odd * Q_next = 1 := by
  intro Q_prev P_even Q_odd P_odd Q_next
  have hxkm1_pos : 0 < x ^ (k - 1) := Int.pow_pos hx
  have hMD_nonneg : 0 ≤ M ^ D := Int.pow_nonneg hM
  have hden_pos : 0 < x - M := Int.lt_of_le_of_lt hMD_nonneg hgap
  have hQprev_pos : 0 < Q_prev := Int.mul_pos hxkm1_pos hden_pos
  have hPeven_id : P_even = M ^ D * x ^ (k - 1) + Q_prev * geomSum x M D := by
    dsimp [P_even, Q_prev]
    rw [Int.pow_add]
    have hgs := geomSum_identity x M D
    calc x ^ D * x ^ (k - 1)
        = ((x - M) * geomSum x M D + M ^ D) * x ^ (k - 1) := by rw [hgs]
      _ = M ^ D * x ^ (k - 1) + (x ^ (k - 1) * (x - M)) * geomSum x M D := by grind
  have hrem_nonneg : 0 ≤ M ^ D * x ^ (k - 1) := Int.mul_nonneg hMD_nonneg (Int.le_of_lt hxkm1_pos)
  have hrem_lt : M ^ D * x ^ (k - 1) < Q_prev := by
    dsimp [Q_prev]
    have := Int.mul_lt_mul_of_pos_left hgap hxkm1_pos
    grind
  have hQodd : Q_odd = geomSum x M D := by
    dsimp [Q_odd]
    rw [hPeven_id, Int.add_mul_ediv_left _ _ (Int.ne_of_gt hQprev_pos),
        Int.ediv_eq_zero_of_lt hrem_nonneg hrem_lt]
    omega
  have hrem_even : P_even - Q_prev * Q_odd = M ^ D * x ^ (k - 1) := by
    rw [hQodd, hPeven_id]; omega
  have hxk_eq : x ^ k = x ^ (k - 1) * x := by
    have hk_eq : k = (k - 1) + 1 := by omega
    conv => lhs; rw [hk_eq, Int.pow_succ]
  have hPodd_id : P_odd = 1 + Q_odd * (x ^ (k - 1) * (x - M ^ D)) := by
    dsimp [P_odd]
    have hdiff : Q_prev * Q_odd - P_even = -(M ^ D * x ^ (k - 1)) := by omega
    calc Q_prev * (Q_odd * Q_odd) + (x ^ k - P_even) * Q_odd + 1
        = ((Q_prev * Q_odd - P_even) + x ^ k) * Q_odd + 1 := by grind
      _ = (-(M ^ D * x ^ (k - 1)) + x ^ (k - 1) * x) * Q_odd + 1 := by rw [hdiff, hxk_eq]
      _ = 1 + Q_odd * (x ^ (k - 1) * (x - M ^ D)) := by grind
  have hQodd_pos : 0 < Q_odd := by rw [hQodd]; omega
  have hQodd_gt1' : 1 < Q_odd := by rw [hQodd]; exact hQodd_gt1
  have hQnext : Q_next = x ^ (k - 1) * (x - M ^ D) := by
    dsimp [Q_next]
    rw [hPodd_id, Int.add_mul_ediv_left _ _ (Int.ne_of_gt hQodd_pos),
        Int.ediv_eq_zero_of_lt (by omega) hQodd_gt1']
    omega
  have hrem_odd : P_odd - Q_odd * Q_next = 1 := by
    rw [hQnext, hPodd_id]; omega
  exact ⟨hQodd, hrem_even, hQnext, hrem_odd⟩

/-! ## 6. Round 8A: Exact Register Growth & Factor-Sensitive Exponent Bound -/

/-- Exact zero-constant Model B register size bound:
    if `B 0 = B0 >= 2` and `B (t + 1) <= B t * B t`, then `B t <= B0 ^ (2 ^ t)`. -/
theorem modelB_register_growth (B0 : Nat) (B : Nat → Nat)
    (h0 : B 0 ≤ B0) (hstep : ∀ t, B (t + 1) ≤ B t * B t) :
    ∀ t, B t ≤ B0 ^ (2 ^ t) := by
  intro t
  induction t with
  | zero => simpa using h0
  | succ m ih =>
    calc B (m + 1) ≤ B m * B m := hstep m
      _ ≤ B0 ^ (2 ^ m) * B0 ^ (2 ^ m) := Nat.mul_le_mul ih ih
      _ = B0 ^ (2 ^ m + 2 ^ m) := (Nat.pow_add B0 _ _).symm
      _ = B0 ^ (2 ^ (m + 1)) := by congr 1; rw [Nat.pow_succ]; omega

/-- Factor-sensitive `H`-adic power-amplification bound:
    if `B0 >= 2`, `B0^b <= H^a` (i.e. `H >= B0^(b/a)`), and `H^e <= z <= B0^(2^T)`,
    then `b * e <= a * 2^T` (so `e <= (a/b) * 2^T` with ZERO hidden constants!). -/
theorem factor_sensitive_exponent_bound (B0 H z e T a b : Nat)
    (hB0 : 2 ≤ B0) (hH : B0 ^ b ≤ H ^ a) (hdvd : H ^ e ≤ z) (hreg : z ≤ B0 ^ (2 ^ T)) :
    b * e ≤ a * 2 ^ T := by
  have h1 : B0 ^ (b * e) ≤ B0 ^ (a * 2 ^ T) := by
    calc B0 ^ (b * e) = (B0 ^ b) ^ e := Nat.pow_mul B0 b e
      _ ≤ (H ^ a) ^ e := Nat.pow_le_pow_left hH e
      _ = (H ^ e) ^ a := by rw [← Nat.pow_mul, Nat.mul_comm a e, Nat.pow_mul]
      _ ≤ z ^ a := Nat.pow_le_pow_left hdvd a
      _ ≤ (B0 ^ (2 ^ T)) ^ a := Nat.pow_le_pow_left hreg a
      _ = B0 ^ (a * 2 ^ T) := by rw [← Nat.pow_mul, Nat.mul_comm]
  exact Classical.byContradiction fun hlt => by
    have hgt : a * 2 ^ T < b * e := by omega
    have hpow : B0 ^ (a * 2 ^ T) < B0 ^ (b * e) := Nat.pow_lt_pow_right hB0 hgt
    omega

end B05Lean
