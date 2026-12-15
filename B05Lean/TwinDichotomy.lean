/-!
# B05Lean.TwinDichotomy
Formalizes selected twin and Pell-6 algebraic identities, together with the
same-`N` CRT divisibility relations and the infinite unit-gap counterexample
refuting universal `|E1 - E2| >= N^{1/3} - 1` separation:
  1. `s237_twin_identity`: exact algebraic identity linking `(dN, dE, dR)` of ANY two
     `IDEM_n` inputs to the quadratic form `dN * R2 + dR * N2 - 2 * dE * E2`.
  2. `v3_pell6_exact`: for ANY `(X, Y)` with `X^2 - 6*Y^2 = 1`, both `Pell-6` quadratics
     have `det = 1`, exact constant difference `f1(Z) - f2(Z) = Z^2 + 6*Z + 3`,
     AND satisfy `b2^2 - 6*b2*g2 + 3*g2^2 = 1`.
  3. `v3_sameN_cube_bound`: conditional product inequality (does NOT imply universal
     same-`N` separation; see `sameN_unit_gap_counterexample`).
  4. `sameN_crt_congruences` & `sameN_unit_gap_counterexample`: exact CRT congruences
     for same-`N` pairs and the infinite family `N = 2*(2k+1)` with `|E1 - E2| = 1`.
-/

namespace B05Lean

/-- S237 exact algebraic identity for any two `IDEM_n` inputs. -/
theorem s237_twin_identity (N1 E1 R1 N2 E2 R2 : Int)
    (h1 : E1 * E1 - E1 = N1 * R1) (h2 : E2 * E2 - E2 = N2 * R2) :
    let dN := N1 - N2
    let dE := E1 - E2
    let dR := R1 - R2
    dN * R2 + dR * N2 - 2 * dE * E2 = dE * (dE - 1) - dN * dR := by
  grind

/-- S233 (`V3-Pell6`) + S237 (`S224` kill):
    For any `X, Y : Int` with `X^2 - 6*Y^2 = 1`, both `Pell-6` matrices have `det = 1`,
    their quadratic polynomials differ by the exact constant `Z^2 + 6*Z + 3`,
    and `(b2, g2)` satisfies `b2^2 - 6*b2*g2 + 3*g2^2 = 1`. -/
theorem v3_pell6_exact (X Y : Int) (hpell : X * X - 6 * (Y * Y) = 1) :
    let h1 := X
    let g1 := X - Y
    let a1 := 3 * X - 6 * Y
    let b1 := 4 * X - 9 * Y
    let h2 := 6 * Y - X
    let g2 := Y
    let a2 := 24 * Y - 9 * X
    let b2 := 3 * Y - X
    (h1 * b1 - g1 * a1 = 1) ∧
    (h2 * b2 - g2 * a2 = 1) ∧
    (h1 * g1 - h2 * g2 = 1) ∧
    ((h1 * b1 + g1 * a1) - (h2 * b2 + g2 * a2) = 6) ∧
    (a1 * b1 - a2 * b2 = 3) ∧
    (b2 * b2 - 6 * (b2 * g2) + 3 * (g2 * g2) = 1) := by
  intro h1 g1 a1 b1 h2 g2 a2 b2
  have hdet1 : h1 * b1 - g1 * a1 = 1 := by
    dsimp [h1, g1, a1, b1]
    rw [Int.mul_sub, Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have t1 : X * (4 * X) = 4 * (X * X) := by ac_rfl
    have t2 : X * (9 * Y) = 9 * (X * Y) := by ac_rfl
    have t3 : X * (3 * X) = 3 * (X * X) := by ac_rfl
    have t4 : X * (6 * Y) = 6 * (X * Y) := by ac_rfl
    have t5 : Y * (3 * X) = 3 * (X * Y) := by ac_rfl
    have t6 : Y * (6 * Y) = 6 * (Y * Y) := by ac_rfl
    rw [t1, t2, t3, t4, t5, t6]; omega
  have hdet2 : h2 * b2 - g2 * a2 = 1 := by
    dsimp [h2, g2, a2, b2]
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub]
    have t1 : 6 * Y * (3 * Y) = 18 * (Y * Y) := by
      have : (6 : Int) * 3 = 18 := rfl
      calc 6 * Y * (3 * Y) = (6 * 3) * (Y * Y) := by ac_rfl
      _ = 18 * (Y * Y) := by rw [this]
    have t2 : 6 * Y * X = 6 * (X * Y) := by ac_rfl
    have t3 : X * (3 * Y) = 3 * (X * Y) := by ac_rfl
    have t4 : Y * (24 * Y) = 24 * (Y * Y) := by ac_rfl
    have t5 : Y * (9 * X) = 9 * (X * Y) := by ac_rfl
    rw [t1, t2, t3, t4, t5]; omega
  have hdN : h1 * g1 - h2 * g2 = 1 := by
    dsimp [h1, g1, h2, g2]
    rw [Int.mul_sub, Int.sub_mul]
    have t1 : 6 * Y * Y = 6 * (Y * Y) := by ac_rfl
    have t2 : X * Y = X * Y := rfl
    rw [t1]; omega
  have hdB : (h1 * b1 + g1 * a1) - (h2 * b2 + g2 * a2) = 6 := by
    -- Since h1*b1 - g1*a1 = 1 and h2*b2 - g2*a2 = 1, suffices 2*(h1*b1 - h2*b2) = 6, i.e., h1*b1 - h2*b2 = 3
    have hdE : h1 * b1 - h2 * b2 = 3 := by
      dsimp [h1, b1, h2, b2]
      rw [Int.mul_sub, Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have t1 : X * (4 * X) = 4 * (X * X) := by ac_rfl
      have t2 : X * (9 * Y) = 9 * (X * Y) := by ac_rfl
      have t3 : 6 * Y * (3 * Y) = 18 * (Y * Y) := by
        have : (6 : Int) * 3 = 18 := rfl
        calc 6 * Y * (3 * Y) = (6 * 3) * (Y * Y) := by ac_rfl
        _ = 18 * (Y * Y) := by rw [this]
      have t4 : 6 * Y * X = 6 * (X * Y) := by ac_rfl
      have t5 : X * (3 * Y) = 3 * (X * Y) := by ac_rfl
      rw [t1, t2, t3, t4, t5]; omega
    omega
  have hdR : a1 * b1 - a2 * b2 = 3 := by
    dsimp [a1, b1, a2, b2]
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have t1 : 3 * X * (4 * X) = 12 * (X * X) := by
      have : (3 : Int) * 4 = 12 := rfl
      calc 3 * X * (4 * X) = (3 * 4) * (X * X) := by ac_rfl
      _ = 12 * (X * X) := by rw [this]
    have t2 : 3 * X * (9 * Y) = 27 * (X * Y) := by
      have : (3 : Int) * 9 = 27 := rfl
      calc 3 * X * (9 * Y) = (3 * 9) * (X * Y) := by ac_rfl
      _ = 27 * (X * Y) := by rw [this]
    have t3 : 6 * Y * (4 * X) = 24 * (X * Y) := by
      have : (6 : Int) * 4 = 24 := rfl
      calc 6 * Y * (4 * X) = (6 * 4) * (X * Y) := by ac_rfl
      _ = 24 * (X * Y) := by rw [this]
    have t4 : 6 * Y * (9 * Y) = 54 * (Y * Y) := by
      have : (6 : Int) * 9 = 54 := rfl
      calc 6 * Y * (9 * Y) = (6 * 9) * (Y * Y) := by ac_rfl
      _ = 54 * (Y * Y) := by rw [this]
    have t5 : 24 * Y * (3 * Y) = 72 * (Y * Y) := by
      have : (24 : Int) * 3 = 72 := rfl
      calc 24 * Y * (3 * Y) = (24 * 3) * (Y * Y) := by ac_rfl
      _ = 72 * (Y * Y) := by rw [this]
    have t6 : 24 * Y * X = 24 * (X * Y) := by ac_rfl
    have t7 : 9 * X * (3 * Y) = 27 * (X * Y) := by
      have : (9 : Int) * 3 = 27 := rfl
      calc 9 * X * (3 * Y) = (9 * 3) * (X * Y) := by ac_rfl
      _ = 27 * (X * Y) := by rw [this]
    have t8 : 9 * X * X = 9 * (X * X) := by ac_rfl
    rw [t1, t2, t3, t4, t5, t6, t7, t8]; omega
  have hs224 : b2 * b2 - 6 * (b2 * g2) + 3 * (g2 * g2) = 1 := by
    dsimp [b2, g2]
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.sub_mul, Int.mul_sub]
    have t1 : 3 * Y * (3 * Y) = 9 * (Y * Y) := by
      have : (3 : Int) * 3 = 9 := rfl
      calc 3 * Y * (3 * Y) = (3 * 3) * (Y * Y) := by ac_rfl
      _ = 9 * (Y * Y) := by rw [this]
    have t2 : 3 * Y * X = 3 * (X * Y) := by ac_rfl
    have t3 : X * (3 * Y) = 3 * (X * Y) := by ac_rfl
    have t4 : 6 * (3 * Y * Y) = 18 * (Y * Y) := by
      have : (6 : Int) * 3 = 18 := rfl
      calc 6 * (3 * Y * Y) = (6 * 3) * (Y * Y) := by ac_rfl
      _ = 18 * (Y * Y) := by rw [this]
    rw [t1, t2, t3, t4]; omega
  exact ⟨hdet1, hdet2, hdN, hdB, hdR, hs224⟩

/-- Conditional product inequality (valid only under the explicit hypotheses;
    universal same-`N` separation is false, see `sameN_unit_gap_counterexample`). -/
theorem v3_sameN_cube_bound (u1 u2 v1 v2 D : Nat)
    (hu : u1 * u2 ≤ D) (hv1 : v1 ≤ D + 1) (hv2 : v2 ≤ D + 1) :
    u1 * u2 * v1 * v2 ≤ (D + 1) * (D + 1) * (D + 1) := by
  have h1 : u1 * u2 ≤ D + 1 := Nat.le_trans hu (Nat.le_succ D)
  have h2 : (u1 * u2) * v1 ≤ (D + 1) * (D + 1) := Nat.mul_le_mul h1 hv1
  exact Nat.mul_le_mul h2 hv2

/-- Exact same-`N` CRT divisibility and congruence relations:
    if `h1*b1 - g1*a1 = 1` and `h2*b2 - g2*a2 = 1`, then any common divisor of
    `(h1, h2)` or `(g1, g2)` divides `E1 - E2`, any common divisor of `(h1, g2)`
    divides `E1 - E2 + 1`, and any common divisor of `(g1, h2)` divides `E1 - E2 - 1`. -/
theorem sameN_crt_congruences (h1 g1 a1 b1 h2 g2 a2 b2 : Int)
    (hd1 : h1 * b1 - g1 * a1 = 1) (hd2 : h2 * b2 - g2 * a2 = 1) :
    let E1 := h1 * b1
    let E2 := h2 * b2
    (∀ d, d ∣ h1 → d ∣ h2 → d ∣ (E1 - E2)) ∧
    (∀ d, d ∣ g1 → d ∣ g2 → d ∣ (E1 - E2)) ∧
    (∀ d, d ∣ h1 → d ∣ g2 → d ∣ (E1 - E2 + 1)) ∧
    (∀ d, d ∣ g1 → d ∣ h2 → d ∣ (E1 - E2 - 1)) := by
  intro E1 E2
  have hE1g : E1 - 1 = g1 * a1 := by dsimp [E1]; omega
  have hE2g : E2 - 1 = g2 * a2 := by dsimp [E2]; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d d1 d2
    exact Int.dvd_sub (Int.dvd_trans d1 (Int.dvd_mul_right h1 b1))
                      (Int.dvd_trans d2 (Int.dvd_mul_right h2 b2))
  · intro d d1 d2
    have hdiff : E1 - E2 = g1 * a1 - g2 * a2 := by omega
    rw [hdiff]
    exact Int.dvd_sub (Int.dvd_trans d1 (Int.dvd_mul_right g1 a1))
                      (Int.dvd_trans d2 (Int.dvd_mul_right g2 a2))
  · intro d d1 d2
    have hdiff : E1 - E2 + 1 = h1 * b1 - g2 * a2 := by dsimp [E1]; omega
    rw [hdiff]
    exact Int.dvd_sub (Int.dvd_trans d1 (Int.dvd_mul_right h1 b1))
                      (Int.dvd_trans d2 (Int.dvd_mul_right g2 a2))
  · intro d d1 d2
    have hdiff : E1 - E2 - 1 = g1 * a1 - h2 * b2 := by dsimp [E2]; omega
    rw [hdiff]
    exact Int.dvd_sub (Int.dvd_trans d1 (Int.dvd_mul_right g1 a1))
                      (Int.dvd_trans d2 (Int.dvd_mul_right h2 b2))

/-- Infinite counterexample family refuting universal `|E1 - E2| >= N^{1/3} - 1`:
    for every `k >= 1` (`m = 2k + 1 >= 3`), both matrices are positive, have determinant 1,
    share `N = 2*(2k+1)`, and have `E2 - E1 = 1`. -/
theorem sameN_unit_gap_counterexample (k : Int) (hk : 1 ≤ k) :
    let m := 2 * k + 1
    let h1 := m; let g1 := (2 : Int); let a1 := k; let b1 := (1 : Int)
    let h2 := (2 : Int); let g2 := m; let a2 := (1 : Int); let b2 := k + 1
    0 < h1 ∧ 0 < g1 ∧ 0 < a1 ∧ 0 < b1 ∧
    0 < h2 ∧ 0 < g2 ∧ 0 < a2 ∧ 0 < b2 ∧
    h1 * b1 - g1 * a1 = 1 ∧
    h2 * b2 - g2 * a2 = 1 ∧
    h1 * g1 = h2 * g2 ∧
    h2 * b2 - h1 * b1 = 1 := by
  intro m h1 g1 a1 b1 h2 g2 a2 b2
  dsimp [m, h1, g1, a1, b1, h2, g2, a2, b2]
  omega

end B05Lean
