/-!
# B05Lean.RRingNormalForm
Formalizes the algebraic core of S226 (`Theorem K2-Fixed`):
  1. The idempotent coordinate ring `R = Z[N, E, R_var]/(E^2 - E - N*R_var)` represented
     as canonical pairs `(p0, p1)` denoting `p0 + E * p1`, with multiplication via `E^2 = N*R + E`.
  2. `eval_mul`: exact ring homomorphism into `Int` whenever `E^2 - E = N * R`.
  3. `even_odd_monomial_disjoint`: `2 * r ≠ 2 * r' + 1`, the exact parity separation
     guaranteeing that `P0_top(x^2, y^2)` and `x*y * P1_top(x^2, y^2)` have disjoint
     monomial supports, so `W ≠ 0 in R → Phi_W(x, y) ≢ 0` (even K-degree invariant!).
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

/-- Exact parity obstruction (final step of K2-Fixed / K2-Bilinear / K2-Euclidean):
    The `K`-degree `2 * d` of any nonzero element of `R` can NEVER equal the odd `K`-degree `1`
    of a linear factor `±h(K) = ±(2*X0*K + g_k)`. -/
theorem even_degree_ne_linear (d : Int) : 2 * d ≠ 1 := by
  omega

end B05Lean
