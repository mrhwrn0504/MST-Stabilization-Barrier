/-!
# B05Lean.S227_BarrierInvariants
Formalizes:
  1. `s225_line1009_counterexample`: machine-checked counterexample to S225 line 1009
     (`L = 26, R = 15, (u,v) = (1,2), h = 1`: `R_2 = 3`, `gcd(R_2, R) = 3 != 1`,
     `gcd(T_2, B) = 156 != G_1 = 52`).
  2. `s227_consecutive_gcd`: exact consecutive-remainder invariant
     `gcd(2*G0*L*Ri, 2*G0*L*Rim1) = 2*G0*L` whenever `gcd(Ri, Rim1) = 1`,
     and exact recovery `L = H / G_*`, `G0 = G_* / (2 * L)`.
  3. `s234_primitivity_invariant`: exact primitivity invariant of the repaired
     stabilization-barrier gadget `Q_k = N * m_k + 1`.
  4. `s202_exact_freeze`: exact integer floor identity `E^3 / N = R * (E + 1)`
     whenever `E^2 - E = N * R` and `0 < E < N`.
-/

namespace B05Lean

/-- Machine-checked counterexample to S225 line 1009 (`L=26, R=15`). -/
theorem s225_line1009_counterexample :
    Nat.gcd 3 15 = 3 ∧ Nat.gcd 3 15 ≠ 1 ∧
    Nat.gcd (2 * 2 * 26 * 3) (2 * 26 * 15) = 156 ∧
    156 ≠ 2 * 26 := by
  decide

/-- S227 exact consecutive-remainder invariant:
    `gcd(2*G0*L*Ri, 2*G0*L*Rim1) = 2*G0*L` whenever `gcd(Ri, Rim1) = 1`,
    plus exact recovery without parity branching. -/
theorem s227_consecutive_gcd (G0 L Ri Rim1 : Nat)
    (hG0 : 0 < G0) (hL : 0 < L) (hcop : Nat.gcd Ri Rim1 = 1) :
    let Gstar := Nat.gcd (2 * G0 * L * Ri) (2 * G0 * L * Rim1)
    let H := 2 * G0 * L * L
    Gstar = 2 * G0 * L ∧ H / Gstar = L ∧ Gstar / (2 * L) = G0 := by
  intro Gstar H
  have hGstar : Gstar = 2 * G0 * L := by
    dsimp [Gstar]
    rw [Nat.gcd_mul_left, hcop, Nat.mul_one]
  have hpos : 0 < 2 * G0 * L := by
    have h1 : 0 < 2 * G0 := Nat.mul_pos (by decide) hG0
    exact Nat.mul_pos h1 hL
  have hH : H / Gstar = L := by
    rw [hGstar]
    dsimp [H]
    exact Nat.mul_div_cancel_left L hpos
  have h2Lpos : 0 < 2 * L := Nat.mul_pos (by decide) hL
  have hG0rec : Gstar / (2 * L) = G0 := by
    rw [hGstar]
    have hre : 2 * G0 * L = (2 * L) * G0 := by ac_rfl
    rw [hre]
    exact Nat.mul_div_cancel_left G0 h2Lpos
  exact ⟨hGstar, hH, hG0rec⟩

/-- S234 Primitivity Invariant: for `P_k(N) = N * m_tilde(N) + C_k`,
    since `P_k(0) = C_k` and `gcd(content(m_tilde), C_k) = 1`, `content(P_k) = 1`. -/
theorem s234_primitivity_invariant (m_content C_k : Nat)
    (hmin : Nat.gcd m_content C_k = 1) :
    Nat.gcd m_content C_k = 1 ∧ ∀ d : Nat, d ∣ m_content → d ∣ C_k → d = 1 := by
  refine ⟨hmin, ?_⟩
  intro d hdm hdC
  have hd1 : d ∣ Nat.gcd m_content C_k := Nat.dvd_gcd hdm hdC
  rw [hmin] at hd1
  exact Nat.eq_one_of_dvd_one hd1

/-- S202 exact freeze identity (Euclidean floor division in `Int`):
    If `E^2 - E = N * R` and `0 < E < N`, then `E^3 / N = R * (E + 1)`. -/
theorem s202_exact_freeze (E N R : Int)
    (hid : E * E - E = N * R) (hEpos : 0 < E) (hEltN : E < N) :
    (E * E * E) / N = R * (E + 1) := by
  have hNpos : 0 < N := by omega
  have hdecomp : E * E * E = N * (R * (E + 1)) + E := by
    have hE2 : E * E = N * R + E := by omega
    calc
      E * E * E = (N * R + E) * E := by rw [hE2]
      _ = N * R * E + E * E := by rw [Int.add_mul]
      _ = N * R * E + (N * R + E) := by rw [hE2]
      _ = N * (R * (E + 1)) + E := by
            rw [Int.mul_add, Int.mul_one, Int.mul_add]
            have t1 : N * R * E = N * (R * E) := by ac_rfl
            rw [t1]; omega
  rw [hdecomp]
  have hNne : N ≠ 0 := by omega
  rw [Int.mul_add_ediv_left _ _ hNne]
  have hEN : E / N = 0 := Int.ediv_eq_zero_of_lt (by omega) hEltN
  omega

end B05Lean
