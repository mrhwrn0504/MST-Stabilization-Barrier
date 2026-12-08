/-!
# B05Lean.PrimitiveIdem
Formalizes the native primitive B-05 embedding of `IDEM_n` (S184 / S199 / S226):
  For any integers `h, g, a, b` with `h * b - g * a = 1`, setting
    `N = g * h`, `E = h * b`, `R = a * b`,
  we prove (with ZERO `sorry`):
  1. `idem_identity`: `E * E - E = N * R`.
  2. `quad_expansion`: `(h * X + a) * (g * X + b) = N * X * X + (2 * E - 1) * X + R`.
  3. `primitive_content`: any common divisor `d` of `N`, `2 * E - 1`, `R` divides `1`
     (strict primitivity -> zero allocation freedom).
  4. `unique_primitive_factorization`: ANY valid complete integer factorization
     `(p * X + q) * (r * X + s) = N * X^2 + (2 * E - 1) * X + R`
     MUST equal `(eps * h, eps * a, eps * g, eps * b)` or `(eps * g, eps * b, eps * h, eps * a)`
     with `eps = 1` or `eps = -1` (constraining ALL Model B programs!).
-/

namespace B05Lean

/-- Exact idempotent identity `E^2 - E = N * R` from `det = h*b - g*a = 1`. -/
theorem idem_identity (h g a b : Int) (hdet : h * b - g * a = 1) :
    (h * b) * (h * b) - (h * b) = (g * h) * (a * b) := by
  have h1 : h * b - 1 = g * a := by omega
  calc
    (h * b) * (h * b) - (h * b)
        = (h * b) * (h * b - 1) := by
            rw [Int.mul_sub, Int.mul_one]
    _ = (h * b) * (g * a) := by rw [h1]
    _ = (g * h) * (a * b) := by
            ac_rfl

/-- Exact quadratic expansion `(hX + a)(gX + b) = N X^2 + (2E - 1) X + R`. -/
theorem quad_expansion (h g a b X : Int) (hdet : h * b - g * a = 1) :
    (h * X + a) * (g * X + b) =
      (g * h) * (X * X) + (2 * (h * b) - 1) * X + (a * b) := by
  have hga : g * a = h * b - 1 := by omega
  have hmid : h * b + g * a = 2 * (h * b) - 1 := by omega
  calc
    (h * X + a) * (g * X + b)
        = (h * X) * (g * X) + (h * X) * b + a * (g * X) + a * b := by
            rw [Int.add_mul, Int.mul_add, Int.mul_add]
            omega
    _ = (g * h) * (X * X) + (h * b + g * a) * X + (a * b) := by
            have t1 : (h * X) * (g * X) = (g * h) * (X * X) := by ac_rfl
            have t2 : (h * X) * b = (h * b) * X := by ac_rfl
            have t3 : a * (g * X) = (g * a) * X := by ac_rfl
            rw [t1, t2, t3, Int.add_mul]
            omega
    _ = (g * h) * (X * X) + (2 * (h * b) - 1) * X + (a * b) := by
            rw [hmid]

/-- Strict primitivity: `gcd(N, 2E - 1, R) = 1` (zero allocation freedom!). -/
theorem primitive_content (h g a b d : Int) (hdet : h * b - g * a = 1)
    (hdN : d ∣ g * h) (hdB : d ∣ 2 * (h * b) - 1) : d ∣ 1 := by
  rcases hdN with ⟨kN, hkN⟩
  rcases hdB with ⟨kB, hkB⟩
  have hid : (h * b) * (h * b) - (h * b) = (g * h) * (a * b) := idem_identity h g a b hdet
  -- Note: (2E - 1)^2 = 4(E^2 - E) + 1 = 4 N R + 1, so d | (2E-1)^2 - 4 N R = 1!
  refine ⟨d * kB * kB - 4 * kN * (a * b), ?_⟩
  have hsq : (2 * (h * b) - 1) * (2 * (h * b) - 1) - 4 * ((g * h) * (a * b)) = 1 := by
    grind
  calc
    (1 : Int) = (2 * (h * b) - 1) * (2 * (h * b) - 1) - 4 * ((g * h) * (a * b)) := hsq.symm
    _ = (d * kB) * (d * kB) - 4 * ((d * kN) * (a * b)) := by rw [hkB, hkN]
    _ = d * (d * kB * kB - 4 * kN * (a * b)) := by
          rw [Int.mul_sub]
          have t1 : (d * kB) * (d * kB) = d * (d * kB * kB) := by ac_rfl
          have t2 : 4 * ((d * kN) * (a * b)) = d * (4 * kN * (a * b)) := by ac_rfl
          rw [t1, t2]

/-- Helper: if `x * y = 1` in `Int`, then `x = 1` or `x = -1`, and `y = x`. -/
theorem int_mul_eq_one {x y : Int} (hxy : x * y = 1) :
    (x = 1 ∧ y = 1) ∨ (x = -1 ∧ y = -1) := by
  have hx0 : x ≠ 0 := by
    intro h0; rw [h0, Int.zero_mul] at hxy; omega
  have hy0 : y ≠ 0 := by
    intro h0; rw [h0, Int.mul_zero] at hxy; omega
  have habs : x.natAbs * y.natAbs = 1 := by
    have := congrArg Int.natAbs hxy
    simpa [Int.natAbs_mul] using this
  have hx1 : x.natAbs = 1 := Nat.eq_one_of_mul_eq_one_right habs
  have hy1 : y.natAbs = 1 := Nat.eq_one_of_mul_eq_one_left habs
  rcases Int.natAbs_eq x with hx | hx <;> rcases Int.natAbs_eq y with hy | hy
  · rw [hx1] at hx; rw [hy1] at hy; left; exact ⟨hx, hy⟩
  · rw [hx1] at hx; rw [hy1] at hy; rw [hx, hy] at hxy; omega
  · rw [hx1] at hx; rw [hy1] at hy; rw [hx, hy] at hxy; omega
  · rw [hx1] at hx; rw [hy1] at hy; right; exact ⟨hx, hy⟩

/-- Core algebraic uniqueness lemma (oriented case `p*s = h*b, q*r = g*a`):
    Zero-GCD pure-ring proof via `eps = p*b - q*g`, `delta = h*s - a*r`, `eps * delta = 1`! -/
theorem unique_oriented_factorization (h g a b p q r s : Int)
    (hdet : h * b - g * a = 1)
    (hpr : p * r = g * h) (hps : p * s = h * b) (hqr : q * r = g * a) (hqs : q * s = a * b) :
    ∃ eps : Int, (eps = 1 ∨ eps = -1) ∧
      p = eps * h ∧ q = eps * a ∧ r = eps * g ∧ s = eps * b := by
  let eps := p * b - q * g
  let delta := h * s - a * r
  have her : eps * r = g := by
    dsimp [eps]
    calc
      (p * b - q * g) * r = (p * r) * b - (q * r) * g := by
          rw [Int.sub_mul]
          have t1 : (p * b) * r = (p * r) * b := by ac_rfl
          have t2 : (q * g) * r = (q * r) * g := by ac_rfl
          rw [t1, t2]
      _ = (g * h) * b - (g * a) * g := by rw [hpr, hqr]
      _ = g * (h * b - g * a) := by
          rw [Int.mul_sub]
          have t1 : (g * h) * b = g * (h * b) := by ac_rfl
          have t2 : (g * a) * g = g * (g * a) := by ac_rfl
          rw [t1, t2]
      _ = g := by rw [hdet, Int.mul_one]
  have hes : eps * s = b := by
    dsimp [eps]
    calc
      (p * b - q * g) * s = (p * s) * b - (q * s) * g := by
          rw [Int.sub_mul]
          have t1 : (p * b) * s = (p * s) * b := by ac_rfl
          have t2 : (q * g) * s = (q * s) * g := by ac_rfl
          rw [t1, t2]
      _ = (h * b) * b - (a * b) * g := by rw [hps, hqs]
      _ = b * (h * b - g * a) := by
          rw [Int.mul_sub]
          have t1 : (h * b) * b = b * (h * b) := by ac_rfl
          have t2 : (a * b) * g = b * (g * a) := by ac_rfl
          rw [t1, t2]
      _ = b := by rw [hdet, Int.mul_one]
  have hdp : p * delta = h := by
    dsimp [delta]
    calc
      p * (h * s - a * r) = h * (p * s) - a * (p * r) := by
          rw [Int.mul_sub]
          have t1 : p * (h * s) = h * (p * s) := by ac_rfl
          have t2 : p * (a * r) = a * (p * r) := by ac_rfl
          rw [t1, t2]
      _ = h * (h * b) - a * (g * h) := by rw [hps, hpr]
      _ = h * (h * b - g * a) := by
          rw [Int.mul_sub]
          have t1 : a * (g * h) = h * (g * a) := by ac_rfl
          rw [t1]
      _ = h := by rw [hdet, Int.mul_one]
  have hdq : q * delta = a := by
    dsimp [delta]
    calc
      q * (h * s - a * r) = h * (q * s) - a * (q * r) := by
          rw [Int.mul_sub]
          have t1 : q * (h * s) = h * (q * s) := by ac_rfl
          have t2 : q * (a * r) = a * (q * r) := by ac_rfl
          rw [t1, t2]
      _ = h * (a * b) - a * (g * a) := by rw [hqs, hqr]
      _ = a * (h * b - g * a) := by
          rw [Int.mul_sub]
          have t1 : h * (a * b) = a * (h * b) := by ac_rfl
          rw [t1]
      _ = a := by rw [hdet, Int.mul_one]
  have hed : eps * delta = 1 := by
    dsimp [eps]
    calc
      (p * b - q * g) * delta = b * (p * delta) - g * (q * delta) := by
          rw [Int.sub_mul]
          have t1 : (p * b) * delta = b * (p * delta) := by ac_rfl
          have t2 : (q * g) * delta = g * (q * delta) := by ac_rfl
          rw [t1, t2]
      _ = b * h - g * a := by rw [hdp, hdq]
      _ = h * b - g * a := by rw [Int.mul_comm b h]
      _ = 1 := hdet
  rcases int_mul_eq_one hed with ⟨he1, hd1⟩ | ⟨he1, hd1⟩
  · refine ⟨1, Or.inl rfl, ?_, ?_, ?_, ?_⟩
    · rw [hd1, Int.mul_one] at hdp; omega
    · rw [hd1, Int.mul_one] at hdq; omega
    · rw [he1, Int.one_mul] at her; omega
    · rw [he1, Int.one_mul] at hes; omega
  · refine ⟨-1, Or.inr rfl, ?_, ?_, ?_, ?_⟩
    · rw [hd1] at hdp; omega
    · rw [hd1] at hdq; omega
    · rw [he1] at her; omega
    · rw [he1] at hes; omega

/-- Full B-05 output uniqueness theorem (constrains ALL valid Model B outputs on `f_K(X)`):
    Any integer factorization `(pX+q)(rX+s) = N X^2 + (2E-1) X + R` MUST be
    `±(hX+a) · ±(gX+b)` (up to swapping the two factors). -/
theorem unique_primitive_factorization (h g a b p q r s : Int)
    (hdet : h * b - g * a = 1)
    (hA : p * r = g * h) (hB : p * s + q * r = 2 * (h * b) - 1) (hC : q * s = a * b) :
    (∃ eps : Int, (eps = 1 ∨ eps = -1) ∧
      p = eps * h ∧ q = eps * a ∧ r = eps * g ∧ s = eps * b) ∨
    (∃ eps : Int, (eps = 1 ∨ eps = -1) ∧
      p = eps * g ∧ q = eps * b ∧ r = eps * h ∧ s = eps * a) := by
  have hid : (h * b) * (h * b) - (h * b) = (g * h) * (a * b) := idem_identity h g a b hdet
  have hdiff_sq : (p * s - q * r) * (p * s - q * r) = 1 := by
    grind
  rcases int_mul_eq_one hdiff_sq with ⟨hpos, _⟩ | ⟨hneg, _⟩
  · left
    have hps : p * s = h * b := by omega
    have hqr : q * r = g * a := by omega
    exact unique_oriented_factorization h g a b p q r s hdet hA hps hqr hC
  · right
    have hps : p * s = g * a := by omega
    have hqr : q * r = h * b := by omega
    have hA' : r * p = g * h := by rw [Int.mul_comm, hA]
    have hC' : s * q = a * b := by rw [Int.mul_comm, hC]
    have hqr' : r * q = h * b := by rw [Int.mul_comm, hqr]
    have hps' : s * p = g * a := by rw [Int.mul_comm, hps]
    rcases unique_oriented_factorization h g a b r s p q hdet hA' hqr' hps' hC' with
      ⟨eps, heps, hr, hs, hp, hq⟩
    exact ⟨eps, heps, hp, hq, hr, hs⟩

end B05Lean
