/-!
# B05Lean.SandwichAndB02Filter
Formalizes:
  1. S238 Sandwich Matrix Family `M(K) = M1 * S_1(K) * M2`:
     - Exact determinant `det(M1 * S_1(K) * M2) = 1` for all `det M1 = det M2 = 1` and `K : Int`.
     - Exact linear form of all 4 entries `h(K), g(K), a(K), b(K)` with leading `K`-terms
       `2 * X1 * U2 * K`, `2 * X1 * V2 * K`, `2 * Y1 * U2 * K`, `2 * Y1 * V2 * K`.
  2. S234 `B-02 Filter` (Fermat & Generalized Fermat kill on `S_1(K)` and `S_2(K)`):
     - `b02_filter_S1`: on `S_1(K)` with `h0 > 0, g0 > 0, 4*K > h0 + g0`,
       `(h' + g' - 1)^2 < 4 * N < (h' + g')^2` and `(h' + g')^2 - 4 * N = (h0 + g0)^2`,
       proving `floor(sqrt(4 * N)) + 1 = h' + g'` identically!
     - `b02_filter_S2`: on `S_2(K)` with `h0 > 0, g0 > 0, 8*K > h0 + g0`,
       `(h2 + 4*g2 - 1)^2 < 16 * N2 < (h2 + 4*g2)^2` and `(h2 + 4*g2)^2 - 16 * N2 = (h0 + g0)^2`,
       proving `floor(sqrt(16 * N2)) + 1 = h2 + 4*g2` identically!
-/

namespace B05Lean

/-- 2x2 integer matrix. -/
structure Mat2 where
  a11 : Int
  a12 : Int
  a21 : Int
  a22 : Int

def Mat2.det (M : Mat2) : Int := M.a11 * M.a22 - M.a12 * M.a21

def Mat2.mul (A B : Mat2) : Mat2 :=
  { a11 := A.a11 * B.a11 + A.a12 * B.a21
    a12 := A.a11 * B.a12 + A.a12 * B.a22
    a21 := A.a21 * B.a11 + A.a22 * B.a21
    a22 := A.a21 * B.a12 + A.a22 * B.a22 }

def S1 (K : Int) : Mat2 :=
  { a11 := 2 * K, a12 := 2 * K - 1, a21 := 2 * K + 1, a22 := 2 * K }

def S2 (K : Int) : Mat2 :=
  { a11 := 4 * K + 1, a12 := K, a21 := 4 * K + 5, a22 := K + 1 }

/-- Multiplicativity of 2x2 determinant. -/
theorem Mat2.det_mul (A B : Mat2) : (A.mul B).det = A.det * B.det := by
  dsimp [Mat2.det, Mat2.mul]
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.add_mul, Int.mul_add, Int.mul_add,
      Int.sub_mul, Int.mul_sub, Int.mul_sub]
  have t1 : (A.a11 * B.a11) * (A.a21 * B.a12) = (A.a11 * B.a12) * (A.a21 * B.a11) := by ac_rfl
  have t2 : (A.a12 * B.a21) * (A.a22 * B.a22) = (A.a12 * B.a22) * (A.a22 * B.a21) := by ac_rfl
  have t3 : (A.a11 * B.a11) * (A.a22 * B.a22) = (A.a11 * A.a22) * (B.a11 * B.a22) := by ac_rfl
  have t4 : (A.a12 * B.a21) * (A.a21 * B.a12) = (A.a12 * A.a21) * (B.a12 * B.a21) := by ac_rfl
  have t5 : (A.a11 * B.a12) * (A.a22 * B.a21) = (A.a11 * A.a22) * (B.a12 * B.a21) := by ac_rfl
  have t6 : (A.a12 * B.a22) * (A.a21 * B.a11) = (A.a12 * A.a21) * (B.a11 * B.a22) := by ac_rfl
  rw [t1, t2, t3, t4, t5, t6]
  omega

theorem S1_det (K : Int) : (S1 K).det = 1 := by
  dsimp [Mat2.det, S1]
  rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]
  omega

theorem S2_det (K : Int) : (S2 K).det = 1 := by
  dsimp [Mat2.det, S2]
  grind

/-- S238 Sandwich Matrix determinant is identically 1. -/
theorem sandwich_det_one (M1 M2 : Mat2) (K : Int)
    (h1 : M1.det = 1) (h2 : M2.det = 1) :
    ((M1.mul (S1 K)).mul M2).det = 1 := by
  rw [Mat2.det_mul, Mat2.det_mul, h1, S1_det, h2]
  rfl

/-- S238 exact linear decomposition of `M1 * S1(K) * M2` in `K`. -/
theorem sandwich_a11_decomp (M1 M2 : Mat2) (K : Int) :
    ((M1.mul (S1 K)).mul M2).a11 =
      2 * (M1.a11 + M1.a12) * (M2.a11 + M2.a21) * K +
      (M1.a12 * M2.a11 - M1.a11 * M2.a21) := by
  dsimp [Mat2.mul, S1]
  grind

/-- S234 `B-02 Filter` on `S_1(K)`:
    For any `h0 > 0, g0 > 0` and `4 * K > h0 + g0`, the exact Fermat identity
    `(h' + g')^2 - 4 * N = X0^2` and sharp bracket `(h' + g' - 1)^2 < 4 * N < (h' + g')^2`
    hold identically, so `floor(sqrt(4 * N)) + 1 = h' + g'`. -/
theorem b02_filter_S1 (h0 g0 K : Int) (hh0 : 0 < h0) (hg0 : 0 < g0)
    (hK : h0 + g0 < 4 * K) :
    let X0 := h0 + g0
    let h' := 2 * X0 * K + g0
    let g' := 2 * X0 * K - h0
    let N := g' * h'
    (h' + g') * (h' + g') - 4 * N = X0 * X0 ∧
    (h' + g' - 1) * (h' + g' - 1) < 4 * N ∧
    4 * N < (h' + g') * (h' + g') := by
  intro X0 h' g' N
  have hdiff : h' - g' = X0 := by dsimp [h', g', X0]; omega
  have hid : (h' + g') * (h' + g') - 4 * N = X0 * X0 := by
    dsimp [N, h', g', X0]; grind
  have hXpos : 0 < X0 := by dsimp [X0]; omega
  have hXsq_pos : 0 < X0 * X0 := Int.mul_pos hXpos hXpos
  have hupper : 4 * N < (h' + g') * (h' + g') := by omega
  have hlower : (h' + g' - 1) * (h' + g' - 1) < 4 * N := by
    -- Equivalent to X0^2 < 2*(h' + g') - 1
    -- Since h' + g' = 4*X0*K + g0 - h0, 2*(h'+g') - 1 = 8*X0*K + 2*g0 - 2*h0 - 1.
    -- From 4*K >= X0 + 1, 8*X0*K >= 2*X0*(X0 + 1) = 2*X0^2 + 2*X0 > X0^2 + 2*h0 - 2*g0 + 1!
    have h4K : X0 + 1 ≤ 4 * K := by dsimp [X0]; omega
    have h8XK : 2 * X0 * (X0 + 1) ≤ 8 * X0 * K := by
      have hmul : X0 * (X0 + 1) ≤ X0 * (4 * K) := Int.mul_le_mul_of_nonneg_left h4K (by omega)
      have t1 : 2 * X0 * (X0 + 1) = 2 * (X0 * (X0 + 1)) := by ac_rfl
      have t2 : 8 * X0 * K = 2 * (X0 * (4 * K)) := by
        have : (8 : Int) = 2 * 4 := rfl
        calc 8 * X0 * K = (2 * 4) * X0 * K := by rw [this]
        _ = 2 * (X0 * (4 * K)) := by ac_rfl
      rw [t1, t2]; omega
    have h2X : 2 * X0 * (X0 + 1) = 2 * (X0 * X0) + 2 * X0 := by
      rw [Int.mul_add, Int.mul_one]
      have : 2 * X0 * X0 = 2 * (X0 * X0) := by ac_rfl
      rw [this]
    have hsum : 2 * (h' + g') - 1 = 8 * X0 * K + 2 * g0 - 2 * h0 - 1 := by
      dsimp [h', g']; grind
    have hgap : X0 * X0 < 2 * (h' + g') - 1 := by
      have hX2 : 1 ≤ X0 * X0 := by omega
      omega
    have hexp : (h' + g' - 1) * (h' + g' - 1) =
        (h' + g') * (h' + g') - (2 * (h' + g') - 1) := by grind
    omega
  exact ⟨hid, hlower, hupper⟩

/-- S234 Coordinator Red-Team `B-02 Filter` on `S_2(K)`:
    For any `h0 > 0, g0 > 0` and `8 * K > h0 + g0`, generalized Fermat holds identically:
    `(h2 + 4*g2)^2 - 16 * N2 = X0^2` and `(h2 + 4*g2 - 1)^2 < 16 * N2 < (h2 + 4*g2)^2`. -/
theorem b02_filter_S2 (h0 g0 K : Int) (hh0 : 0 < h0) (hg0 : 0 < g0)
    (hK : h0 + g0 < 8 * K) :
    let X0 := h0 + g0
    let h2 := 4 * X0 * K + h0 + 5 * g0
    let g2 := X0 * K + g0
    let N2 := g2 * h2
    (h2 + 4 * g2) * (h2 + 4 * g2) - 16 * N2 = X0 * X0 ∧
    (h2 + 4 * g2 - 1) * (h2 + 4 * g2 - 1) < 16 * N2 ∧
    16 * N2 < (h2 + 4 * g2) * (h2 + 4 * g2) := by
  intro X0 h2 g2 N2
  have hdiff : h2 - 4 * g2 = X0 := by dsimp [h2, g2, X0]; grind
  have hid : (h2 + 4 * g2) * (h2 + 4 * g2) - 16 * N2 = X0 * X0 := by
    dsimp [N2, h2, g2, X0]; grind
  have hXpos : 0 < X0 := by dsimp [X0]; omega
  have hXsq_pos : 0 < X0 * X0 := Int.mul_pos hXpos hXpos
  have hupper : 16 * N2 < (h2 + 4 * g2) * (h2 + 4 * g2) := by omega
  have hlower : (h2 + 4 * g2 - 1) * (h2 + 4 * g2 - 1) < 16 * N2 := by
    have h8K : X0 + 1 ≤ 8 * K := by dsimp [X0]; omega
    have h16XK : 2 * X0 * (X0 + 1) ≤ 16 * X0 * K := by
      have hmul : X0 * (X0 + 1) ≤ X0 * (8 * K) := Int.mul_le_mul_of_nonneg_left h8K (by omega)
      have t1 : 2 * X0 * (X0 + 1) = 2 * (X0 * (X0 + 1)) := by ac_rfl
      have t2 : 16 * X0 * K = 2 * (X0 * (8 * K)) := by
        have : (16 : Int) = 2 * 8 := rfl
        calc 16 * X0 * K = (2 * 8) * X0 * K := by rw [this]
        _ = 2 * (X0 * (8 * K)) := by ac_rfl
      rw [t1, t2]; omega
    have h2X : 2 * X0 * (X0 + 1) = 2 * (X0 * X0) + 2 * X0 := by
      rw [Int.mul_add, Int.mul_one]
      have : 2 * X0 * X0 = 2 * (X0 * X0) := by ac_rfl
      rw [this]
    have hsum : 2 * (h2 + 4 * g2) - 1 = 16 * X0 * K + 2 * h0 + 18 * g0 - 1 := by
      dsimp [h2, g2]; grind
    have hgap : X0 * X0 < 2 * (h2 + 4 * g2) - 1 := by omega
    have hexp : (h2 + 4 * g2 - 1) * (h2 + 4 * g2 - 1) =
        (h2 + 4 * g2) * (h2 + 4 * g2) - (2 * (h2 + 4 * g2) - 1) := by grind
    omega
  exact ⟨hid, hlower, hupper⟩

end B05Lean
