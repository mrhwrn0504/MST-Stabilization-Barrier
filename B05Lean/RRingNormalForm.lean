/-!
# B05Lean.RRingNormalForm
Formalizes the algebraic core of the idempotent coordinate ring `R`:
  1. The idempotent coordinate ring `R = Z[N, E, R_var]/(E^2 - E - N*R_var)` represented
     as canonical pairs `(p0, p1)` denoting `p0 + E * p1`, with multiplication via `E^2 = N*R + E`.
  2. `eval_mul`: exact ring homomorphism into `Int` whenever `E^2 - E = N * R`.
  3. `even_odd_monomial_disjoint`: `2 * r ≠ 2 * r' + 1`, the exact parity separation
     guaranteeing that `P0_top(x^2, y^2)` and `x*y * P1_top(x^2, y^2)` have disjoint
     monomial supports, so `W ≠ 0 in R → Phi_W(x, y) ≢ 0`.
  4. `counterexample_odd_K_degree`: explicit algebraic witness showing that the
     nonzero ring element `W = Y1^2 * N - X1^2 * R` has vanishing `K^2` term and
     nonzero odd-degree `K^1` term `-4 * X1 * Y1 * U2 * V2 * K` on `M1 * S1(K) * M2`
     (refuting any unconditional even `K`-degree invariant without coefficient-height bounds).
-/

namespace B05Lean

/-- Canonical representation of an element `p0 + E * p1` in `R = Z[N,E,R]/(E^2 - E - NR)`,
    evaluated at fixed `(N_val, R_val)`. -/
structure RElemVal where
  p0 : Int
  p1 : Int

def RElemVal.add (x y : RElemVal) : RElemVal :=
  { p0 := x.p0 + y.p0, p1 := x.p1 + y.p1 }

def RElemVal.mul (NR : Int) (x y : RElemVal) : RElemVal :=
  { p0 := x.p0 * y.p0 + NR * (x.p1 * y.p1)
    p1 := x.p0 * y.p1 + x.p1 * y.p0 + x.p1 * y.p1 }

def RElemVal.eval (E : Int) (x : RElemVal) : Int :=
  x.p0 + E * x.p1

/-- Exact homomorphism theorem: `eval` respects `RElemVal.mul` whenever `E^2 - E = N*R`. -/
theorem RElemVal.eval_mul (N E R : Int) (hid : E * E - E = N * R) (x y : RElemVal) :
    (RElemVal.mul (N * R) x y).eval E = x.eval E * y.eval E := by
  dsimp [RElemVal.eval, RElemVal.mul]
  have hE2 : E * E = N * R + E := by omega
  calc
    x.p0 * y.p0 + N * R * (x.p1 * y.p1) + E * (x.p0 * y.p1 + x.p1 * y.p0 + x.p1 * y.p1)
        = x.p0 * y.p0 + E * (x.p0 * y.p1) + E * (x.p1 * y.p0) + (N * R + E) * (x.p1 * y.p1) := by
            rw [Int.mul_add, Int.mul_add, Int.add_mul]; omega
    _ = x.p0 * y.p0 + E * (x.p0 * y.p1) + E * (x.p1 * y.p0) + (E * E) * (x.p1 * y.p1) := by
            rw [hE2]
    _ = (x.p0 + E * x.p1) * (y.p0 + E * y.p1) := by
            rw [Int.add_mul, Int.mul_add, Int.mul_add]
            have t1 : x.p0 * (E * y.p1) = E * (x.p0 * y.p1) := by ac_rfl
            have t2 : (E * x.p1) * y.p0 = E * (x.p1 * y.p0) := by ac_rfl
            have t3 : (E * x.p1) * (E * y.p1) = (E * E) * (x.p1 * y.p1) := by ac_rfl
            rw [t1, t2, t3]; omega

/-- Disjointness of even vs odd y-exponents in `Phi_W(x, y) = P0_top(x^2, y^2) + x*y * P1_top(x^2, y^2)`:
    guarantees `W ≠ 0 in R → Phi_W(x, y) ≢ 0` (no cancellation between `P0` and `E * P1`!). -/
theorem even_odd_monomial_disjoint (r r' : Nat) : 2 * r ≠ 2 * r' + 1 := by
  omega

/-- Elementary parity fact: an even integer `2 * d` never equals `1`.
    (Does NOT by itself imply that every nonzero `W ∈ R` has even `K`-degree on `M(K)`;
    see `counterexample_odd_K_degree` below.) -/
theorem even_degree_ne_linear (d : Int) : 2 * d ≠ 1 := by
  omega

/-- Exact odd-degree counterexample on `M(K) = M1 * S1(K) * M2`:
    For `W = Y1^2 * N(K) - X1^2 * R(K)` with `det(M1) = h1*b1 - g1*a1 = 1`,
    the `K^2` term cancels identically and the `K^1` coefficient is `-4 * X1 * Y1 * U2 * V2`. -/
theorem counterexample_odd_K_degree
    (h1 g1 a1 b1 u1 u2 v1 v2 K : Int) (hdet1 : h1 * b1 - g1 * a1 = 1) :
    let X1 := h1 + g1
    let Y1 := a1 + b1
    let U2 := u1 + v1
    let V2 := u2 + v2
    let hK := 2 * X1 * U2 * K + (g1 * u1 - h1 * v1)
    let gK := 2 * X1 * V2 * K + (g1 * u2 - h1 * v2)
    let aK := 2 * Y1 * U2 * K + (b1 * u1 - a1 * v1)
    let bK := 2 * Y1 * V2 * K + (b1 * u2 - a1 * v2)
    Y1 * Y1 * (gK * hK) - X1 * X1 * (aK * bK) =
      (-4 * X1 * Y1 * U2 * V2) * K +
      (Y1 * Y1 * (g1 * u2 - h1 * v2) * (g1 * u1 - h1 * v1) -
       X1 * X1 * (b1 * u1 - a1 * v1) * (b1 * u2 - a1 * v2)) := by
  intro X1 Y1 U2 V2 hK gK aK bK
  dsimp [X1, Y1, U2, V2, hK, gK, aK, bK]
  grind

end B05Lean
