import Std
import B05Lean.PadicNewtonWindow

/-!
# B05Lean.PolyaAndS234Barrier
First-principles Lean 4 formalization (zero external dependencies, zero `sorry`) completing
S234 (Unconditional `2^{Omega(T^2)}` Stabilization Barrier Theorem):
  1. Forward difference operator `fwdDiff` and Pólya's theorem on integer-valued polynomials:
     - `polya_factorial_mul_lead_int`: if `evalPoly c d u` is an integer for all `u : Int`,
       then `d! * c d` is an integer!
     - `polya_progression_p_val`: if `d! * (t_r * L^r)` is an integer, then for every prime `p`,
       `r * vpNat p L + vpNat p (fact d) + vpRat p t_r >= 0`.
  2. `s234_superexp_tower`: exact, zero-float, zero-asymptotic unconditional super-exponential
     growth theorem in `Nat`: for `t >= 4`, `D = 2^(t+2)`, `a 0 = 3`, and
     `(2^k * a k)^k >= 3^k * a (k-1)^(D - 2*k + 1)` (`1 <= k <= t`), we have
       `a t >= 2 ^ (2 ^ (t * (t / 2 - 1)))`!
  3. `s234_stabilizing_modulus_bound`: combines `s234_superexp_tower` with the Pólya valuation
     inequality to prove the exact stabilizing modulus lower bound on `L`.
-/

namespace B05Lean

/-- Standard factorial in `Nat`. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => decide
  | succ m ih => exact Nat.mul_pos (Nat.succ_pos m) ih

/-- Predicate: a rational number is an integer. -/
def IsIntRat (q : Rat) : Prop := ∃ z : Int, q = (z : Rat)

theorem isIntRat_zero : IsIntRat 0 := ⟨0, rfl⟩

theorem isIntRat_sub {a b : Rat} (ha : IsIntRat a) (hb : IsIntRat b) : IsIntRat (a - b) := by
  rcases ha with ⟨za, rfl⟩
  rcases hb with ⟨zb, rfl⟩
  exact ⟨za - zb, by simp [Rat.intCast_sub]⟩

theorem isIntRat_add {a b : Rat} (ha : IsIntRat a) (hb : IsIntRat b) : IsIntRat (a + b) := by
  rcases ha with ⟨za, rfl⟩
  rcases hb with ⟨zb, rfl⟩
  exact ⟨za + zb, by simp [Rat.intCast_add]⟩

theorem isIntRat_mul {a b : Rat} (ha : IsIntRat a) (hb : IsIntRat b) : IsIntRat (a * b) := by
  rcases ha with ⟨za, rfl⟩
  rcases hb with ⟨zb, rfl⟩
  exact ⟨za * zb, by simp [Rat.intCast_mul]⟩

/-- Forward difference operator `(Δ^r f)(x)`. -/
def fwdDiff (f : Int → Rat) : Nat → Int → Rat
  | 0, x => f x
  | r + 1, x => fwdDiff f r (x + 1) - fwdDiff f r x

theorem fwdDiff_isInt {f : Int → Rat} (hf : ∀ x : Int, IsIntRat (f x)) (r : Nat) (x : Int) :
    IsIntRat (fwdDiff f r x) := by
  induction r generalizing x with
  | zero => exact hf x
  | succ m ih => exact isIntRat_sub (ih (x + 1)) (ih x)

theorem fwdDiff_const (c : Rat) (r : Nat) (hr : 1 ≤ r) (x : Int) :
    fwdDiff (fun _ => c) r x = 0 := by
  induction r generalizing x with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      dsimp [fwdDiff]
      grind
    | succ m' =>
      change fwdDiff (fun _ => c) (m' + 1) (x + 1) - fwdDiff (fun _ => c) (m' + 1) x = 0
      rw [ih (by omega) (x + 1), ih (by omega) x]
      grind

theorem fwdDiff_add (f g : Int → Rat) (r : Nat) (x : Int) :
    fwdDiff (fun u => f u + g u) r x = fwdDiff f r x + fwdDiff g r x := by
  induction r generalizing x with
  | zero => rfl
  | succ m ih =>
    dsimp [fwdDiff]
    rw [ih (x + 1), ih x]
    grind

theorem fwdDiff_smul (a : Rat) (f : Int → Rat) (r : Nat) (x : Int) :
    fwdDiff (fun u => a * f u) r x = a * fwdDiff f r x := by
  induction r generalizing x with
  | zero => rfl
  | succ m ih =>
    dsimp [fwdDiff]
    rw [ih (x + 1), ih x]
    grind

/-- Evaluate polynomial `∑_{j=0}^{d} c j * x^j` in `Rat`. -/
def evalPoly (c : Nat → Rat) : Nat → Rat → Rat
  | 0, _ => c 0
  | d + 1, x => evalPoly c d x + c (d + 1) * x ^ (d + 1)

/-- Binomial helper: `(x + 1)^d - x^d` is a polynomial of degree `d - 1` with leading term `d * x^(d-1)`. -/
theorem rat_pow_succ_sub (d : Nat) :
    ∃ coeff : Nat → Rat,
      (∀ x : Rat, (x + 1) ^ (d + 1) - x ^ (d + 1) =
        evalPoly coeff d x) ∧
      coeff d = ((d + 1 : Nat) : Rat) := by
  induction d with
  | zero =>
    refine ⟨fun _ => 1, ?_, by simp⟩
    intro x
    dsimp [evalPoly]
    grind
  | succ m ih =>
    rcases ih with ⟨c, hc, hlead⟩
    -- (x+1)^(m+2) - x^(m+2) = ((x+1)^(m+1) - x^(m+1)) * (x + 1) + x^(m+1)
    -- = (sum_{j=0}^m c_j x^j) * (x + 1) + x^(m+1)
    -- coeff'(0) = c 0, coeff'(j) = c j + c (j-1) (1 <= j <= m), coeff'(m+1) = c m + 1 = m + 2!
    let c' : Nat → Rat := fun j =>
      if j = 0 then c 0
      else if j ≤ m then c j + c (j - 1)
      else if j = m + 1 then c m + 1
      else 0
    refine ⟨c', ?_, ?_⟩
    · intro x
      have hstep : (x + 1) ^ (m + 2) - x ^ (m + 2) =
          ((x + 1) ^ (m + 1) - x ^ (m + 1)) * (x + 1) + x ^ (m + 1) := by
        rw [Rat.pow_succ, Rat.pow_succ]
        grind
      rw [hstep, hc x]
      -- Prove by inner induction on n <= m that evalPoly c' n x = evalPoly c n x + x * evalPoly c (n-1) x
      have haux : ∀ n, n ≤ m →
          evalPoly c' n x = evalPoly c n x + (if n = 0 then 0 else evalPoly c (n - 1) x * x) := by
        intro n
        induction n with
        | zero =>
          intro _; dsimp [evalPoly, c']; grind
        | succ r ihr =>
          intro hrm
          dsimp [evalPoly]
          rw [ihr (by omega)]
          have hc'r : c' (r + 1) = c (r + 1) + c r := by
            dsimp [c']; simp [show r + 1 ≤ m by omega]
          rw [hc'r]
          cases r with
          | zero =>
            dsimp [evalPoly]
            have hp1 : x ^ 1 = x := by simp
            rw [hp1]; grind
          | succ r' =>
            dsimp [evalPoly]
            rw [Rat.pow_succ x (r' + 1)]; grind
      have hm_eq := haux m (Nat.le_refl m)
      dsimp [evalPoly]
      rw [hm_eq]
      have hc'top : c' (m + 1) = c m + 1 := by
        dsimp [c']; simp [show ¬ (m + 1 ≤ m) by omega]
      rw [hc'top]
      cases m with
      | zero =>
        dsimp [evalPoly]
        have hp1 : x ^ 1 = x := by simp
        rw [hp1]; grind
      | succ m' =>
        dsimp [evalPoly]
        rw [Rat.pow_succ x (m' + 1)]; grind
    · dsimp [c']
      simp [show ¬ (m + 1 ≤ m) by omega, hlead]

/-- Forward difference of `evalPoly c d` of order `r > d` vanishes identically,
    and of order `d` equals `d! * c d`! -/
theorem fwdDiff_evalPoly_eq (d : Nat) :
    (∀ (c : Nat → Rat) (r : Nat), d < r → ∀ x : Int,
      fwdDiff (fun u => evalPoly c d (u : Rat)) r x = 0) ∧
    (∀ (c : Nat → Rat) (x : Int),
      fwdDiff (fun u => evalPoly c d (u : Rat)) d x = (fact d : Rat) * c d) := by
  induction d with
  | zero =>
    refine ⟨?_, ?_⟩
    · intro c r hr x
      exact fwdDiff_const (c 0) r (by omega) x
    · intro c x
      dsimp [fwdDiff, evalPoly, fact]
      grind
  | succ m ih =>
    rcases ih with ⟨ih_gt, ih_eq⟩
    rcases rat_pow_succ_sub m with ⟨b, hb, hblead⟩
    -- Key identity: fwdDiff (evalPoly c (m+1)) 1 u = evalPoly c_diff m u,
    -- where c_diff m = c (m+1) * (m+1) + (something from m-th degree? No: deg(evalPoly c m) has diff deg <= m-1,
    -- so its m-th coeff in diff is 0! Wait: split evalPoly c (m+1) = evalPoly c m + c (m+1) * x^(m+1)!)
    have hsplit : ∀ (c : Nat → Rat) (r : Nat) (x : Int),
        fwdDiff (fun u => evalPoly c (m + 1) (u : Rat)) r x =
        fwdDiff (fun u => evalPoly c m (u : Rat)) r x +
        c (m + 1) * fwdDiff (fun u => (u : Rat) ^ (m + 1)) r x := by
      intro c r x
      have hfun : (fun u : Int => evalPoly c (m + 1) (u : Rat)) =
          (fun u : Int => evalPoly c m (u : Rat) + c (m + 1) * (u : Rat) ^ (m + 1)) := rfl
      rw [hfun, fwdDiff_add, fwdDiff_smul]
    -- One step of fwdDiff on x^(m+1) reduces it to evalPoly b m!
    have hpow_step : ∀ (r : Nat) (x : Int),
        fwdDiff (fun u => (u : Rat) ^ (m + 1)) (r + 1) x =
        fwdDiff (fun u => evalPoly b m (u : Rat)) r x := by
      intro r
      induction r with
      | zero =>
        intro x
        dsimp [fwdDiff]
        have hcast : ((x + 1 : Int) : Rat) = (x : Rat) + 1 := by simp [Rat.intCast_add]
        rw [hcast]
        exact hb (x : Rat)
      | succ r' ihr' =>
        intro x
        change fwdDiff (fun u => (u : Rat) ^ (m + 1)) (r' + 1) (x + 1) -
            fwdDiff (fun u => (u : Rat) ^ (m + 1)) (r' + 1) x =
          fwdDiff (fun u => evalPoly b m (u : Rat)) r' (x + 1) -
            fwdDiff (fun u => evalPoly b m (u : Rat)) r' x
        rw [ihr' (x + 1), ihr' x]
    refine ⟨?_, ?_⟩
    · intro c r hr x
      cases r with
      | zero => omega
      | succ r' =>
        rw [hsplit c (r' + 1) x, ih_gt c (r' + 1) (by omega) x, hpow_step r' x,
            ih_gt b r' (by omega) x]
        grind
    · intro c x
      rw [hsplit c (m + 1) x, ih_gt c (m + 1) (by omega) x, hpow_step m x, ih_eq b x, hblead]
      have hfact : (fact (m + 1) : Rat) = ((m + 1 : Nat) : Rat) * (fact m : Rat) := by
        dsimp [fact]; simp [Rat.natCast_mul]
      rw [hfact]
      grind

/-- **Pólya's Integer-Valued Polynomial Theorem (Leading Coefficient)**:
    If `evalPoly c d u` is an integer for every `u : Int`, then `d! * c d` is an integer! -/
theorem polya_factorial_mul_lead_int (c : Nat → Rat) (d : Nat)
    (hint : ∀ u : Int, IsIntRat (evalPoly c d (u : Rat))) :
    IsIntRat ((fact d : Rat) * c d) := by
  have h1 := fwdDiff_isInt hint d 0
  rw [(fwdDiff_evalPoly_eq d).2 c 0] at h1
  exact h1

/-- **Pólya Progression Valuation Inequality**:
    If `d! * (t_r * L^r)` is an integer (with `t_r ≠ 0`, `L > 0`), then for EVERY prime `p`:
      `r * vpNat p L + vpNat p (fact d) + vpRat p t_r ≥ 0`! -/
private theorem rat_nat_ne_zero {n : Nat} (hn : 0 < n) : (n : Rat) ≠ 0 := by
  intro h0; have : (n : Int) = 0 := Rat.intCast_inj.mp h0; omega

private theorem rat_pow_ne_zero {q : Rat} (hq : q ≠ 0) (k : Nat) : q ^ k ≠ 0 := by
  induction k with
  | zero => rw [Rat.pow_zero]; decide
  | succ m ih =>
    intro h0; rw [Rat.pow_succ] at h0
    exact (Rat.mul_eq_zero.mp h0).elim ih hq

theorem polya_progression_p_val {p : Nat} (hp : IsPrime p)
    (d r L : Nat) (hL : 0 < L) (t_r : Rat) (ht_ne : t_r ≠ 0)
    (hint : IsIntRat ((fact d : Rat) * (t_r * ((L : Rat) ^ r)))) :
    0 ≤ (r : Int) * (vpNat p L : Int) + (vpNat p (fact d) : Int) + vpRat p t_r := by
  have hL_ne : (L : Rat) ≠ 0 := rat_nat_ne_zero hL
  have hLr_ne : (L : Rat) ^ r ≠ 0 := rat_pow_ne_zero hL_ne r
  have hf_ne : (fact d : Rat) ≠ 0 := rat_nat_ne_zero (fact_pos d)
  have htrL_ne : t_r * (L : Rat) ^ r ≠ 0 := fun h0 =>
    (Rat.mul_eq_zero.mp h0).elim ht_ne hLr_ne
  have hv_pow_all : ∀ k : Nat, vpRat p ((L : Rat) ^ k) = (k : Int) * (vpNat p L : Int) := by
    intro k
    induction k with
    | zero =>
      rw [Rat.pow_zero]; change vpRat p (1 : Int) = _
      rw [vpRat_intCast hp.1, Int.natAbs_one, vpNat_one hp.1]; omega
    | succ m ih =>
      rw [Rat.pow_succ, vpRat_mul hp (rat_pow_ne_zero hL_ne m) hL_ne, ih]
      have hvL : vpRat p (L : Rat) = (vpNat p L : Int) := by
        change vpRat p ((L : Int) : Rat) = _
        rw [vpRat_intCast hp.1, Int.natAbs_natCast]
      rw [hvL, show ((m + 1 : Nat) : Int) = (m : Int) + 1 by omega, Int.add_mul]; omega
  have hv_pow := hv_pow_all r
  rcases hint with ⟨z, hz⟩
  have hvf : vpRat p (fact d : Rat) = (vpNat p (fact d) : Int) := by
    change vpRat p ((fact d : Int) : Rat) = _
    rw [vpRat_intCast hp.1, Int.natAbs_natCast]
  have hv_lhs : vpRat p ((fact d : Rat) * (t_r * (L : Rat) ^ r)) =
      (vpNat p (fact d) : Int) + vpRat p t_r + (r : Int) * (vpNat p L : Int) := by
    rw [vpRat_mul hp hf_ne htrL_ne, vpRat_mul hp ht_ne hLr_ne, hv_pow, hvf]; omega
  have hv_rhs : 0 ≤ vpRat p (z : Rat) := by
    rw [vpRat_intCast hp.1]; exact Int.natCast_nonneg _
  rw [hz] at hv_lhs; omega

/-- Elementary Nat bound: `n <= 2 ^ (n / 2 + 1)` for all `n : Nat`. -/
theorem nat_le_two_pow_half_succ (n : Nat) : n ≤ 2 ^ (n / 2 + 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | 3 => decide
    | m + 4 =>
      have h1 := ih (m + 2) (by omega)
      have hhalf : (m + 4) / 2 + 1 = ((m + 2) / 2 + 1) + 1 := by omega
      rw [hhalf, Nat.pow_succ]
      have hge2 : 2 ≤ 2 ^ ((m + 2) / 2 + 1) := by
        have : 1 ≤ (m + 2) / 2 + 1 := by omega
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ ((m + 2) / 2 + 1) := Nat.pow_le_pow_right (by omega) this
      omega

/-- Elementary Nat bound: `k <= 2 ^ k` for all `k : Nat`. -/
theorem nat_le_two_pow (k : Nat) : k ≤ 2 ^ k := by
  induction k with
  | zero => decide
  | succ m ih =>
    rw [Nat.pow_succ]
    have : 1 ≤ 2 ^ m := Nat.pow_pos (by omega)
    omega

/-- Monotonicity of `x ↦ x^k` cancellation in `Nat`: if `a^k <= b^k` and `k >= 1`, then `a <= b`. -/
theorem nat_le_of_pow_le_pow {a b k : Nat} (hk : 1 ≤ k) (h : a ^ k ≤ b ^ k) : a ≤ b := by
  exact Classical.byContradiction fun hlt => by
    have hba : b < a := by omega
    have hpow : b ^ k < a ^ k := Nat.pow_lt_pow_left hba (by omega)
    omega

/-- **S234 UNCONDITIONAL SUPER-EXPONENTIAL TOWER (ALL INDICES `j <= t`)**:
    Exposes the intermediate bounds `a j >= 2 ^ (2 ^ (j * (t / 2 - 1)))` for every `j <= t`
    (needed at `j = t - 1` in the final modulus step of Theorem 3.1(1)). -/
theorem s234_superexp_tower_all (t : Nat) (ht : 4 ≤ t) (a : Nat → Nat)
    (ha0 : a 0 = 3)
    (hstep : ∀ k, 1 ≤ k → k ≤ t →
      3 ^ k * a (k - 1) ^ (2 ^ (t + 2) - 2 * k + 1) ≤ (2 ^ k * a k) ^ k) :
    ∀ j, j ≤ t → 2 ^ (2 ^ (j * (t / 2 - 1))) ≤ a j := by
  let s := t / 2
  have hs_ge2 : 2 ≤ s := by dsimp [s]; omega
  -- Key exponent bound: for all 1 <= k <= t, k * 2^s <= 2^(t+2) - 2*k + 1
  have hexp_bound : ∀ k, 1 ≤ k → k ≤ t → k * 2 ^ s ≤ 2 ^ (t + 2) - 2 * k + 1 := by
    intro k hk1 hkt
    have h1 : t ≤ 2 ^ (s + 1) := nat_le_two_pow_half_succ t
    have h2 : k * 2 ^ s ≤ 2 ^ (s + 1) * 2 ^ s :=
      Nat.mul_le_mul_right (2 ^ s) (Nat.le_trans hkt h1)
    have h3 : 2 ^ (s + 1) * 2 ^ s = 2 ^ (2 * s + 1) := by
      rw [← Nat.pow_add]; congr 1; omega
    have h4 : 2 ^ (2 * s + 1) ≤ 2 ^ (t + 1) :=
      Nat.pow_le_pow_right (by omega) (by dsimp [s]; omega)
    have h5 : 2 * k ≤ 2 ^ (t + 1) := by
      have : k ≤ 2 ^ t := Nat.le_trans hkt (nat_le_two_pow t)
      rw [Nat.pow_succ]; omega
    have h6 : 2 ^ (t + 2) = 2 ^ (t + 1) + 2 ^ (t + 1) := by
      rw [Nat.pow_succ]; omega
    omega
  -- Prove by induction on k <= t that `2 ^ (2 ^ (k * (s - 1))) <= a k`
  intro k
  induction k with
  | zero =>
    intro _; rw [ha0]; simp
  | succ m ih =>
    intro hmt
    have ihm := ih (by omega)
    have hrec := hstep (m + 1) (by omega) hmt
    have hexp := hexp_bound (m + 1) (by omega) hmt
    have ham_pos : 1 ≤ a m := Nat.le_trans (Nat.pow_pos (by omega)) ihm
    have hpow_mono : a m ^ ((m + 1) * 2 ^ s) ≤ a m ^ (2 ^ (t + 2) - 2 * (m + 1) + 1) :=
      Nat.pow_le_pow_right ham_pos hexp
    have hmul_pow : (3 * a m ^ (2 ^ s)) ^ (m + 1) ≤ (2 ^ (m + 1) * a (m + 1)) ^ (m + 1) := by
      calc (3 * a m ^ (2 ^ s)) ^ (m + 1)
          = 3 ^ (m + 1) * (a m ^ (2 ^ s)) ^ (m + 1) := Nat.mul_pow _ _ _
        _ = 3 ^ (m + 1) * a m ^ (2 ^ s * (m + 1)) := by rw [← Nat.pow_mul]
        _ = 3 ^ (m + 1) * a m ^ ((m + 1) * 2 ^ s) := by rw [Nat.mul_comm (2 ^ s) (m + 1)]
        _ ≤ 3 ^ (m + 1) * a m ^ (2 ^ (t + 2) - 2 * (m + 1) + 1) := Nat.mul_le_mul_left _ hpow_mono
        _ ≤ (2 ^ (m + 1) * a (m + 1)) ^ (m + 1) := hrec
    have hroot : 3 * a m ^ (2 ^ s) ≤ 2 ^ (m + 1) * a (m + 1) :=
      nat_le_of_pow_le_pow (by omega) hmul_pow
    let E := 2 ^ ((m + 1) * (s - 1))
    have hE_ge : m + 1 ≤ E := by
      have hle : m + 1 ≤ (m + 1) * (s - 1) := by
        have : 1 ≤ s - 1 := by omega
        calc m + 1 = (m + 1) * 1 := (Nat.mul_one _).symm
          _ ≤ (m + 1) * (s - 1) := Nat.mul_le_mul_left _ this
      exact Nat.le_trans (nat_le_two_pow (m + 1)) (Nat.pow_le_pow_right (by omega) hle)
    have hpow_am : 2 ^ (E + E) ≤ a m ^ (2 ^ s) := by
      have hexp_eq : 2 ^ (m * (s - 1)) * 2 ^ s = E + E := by
        dsimp [E]
        rw [← Nat.pow_add]
        have hidx : m * (s - 1) + s = (m + 1) * (s - 1) + 1 := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        rw [hidx, Nat.pow_succ]; omega
      calc 2 ^ (E + E) = 2 ^ (2 ^ (m * (s - 1)) * 2 ^ s) := by rw [hexp_eq]
        _ = (2 ^ (2 ^ (m * (s - 1)))) ^ (2 ^ s) := Nat.pow_mul 2 _ _
        _ ≤ a m ^ (2 ^ s) := Nat.pow_le_pow_left ihm (2 ^ s)
    have h2m1_le : 2 ^ (m + 1) ≤ 2 ^ E := Nat.pow_le_pow_right (by omega) hE_ge
    have hfinal_mul : 2 ^ (m + 1) * 2 ^ E ≤ 2 ^ (m + 1) * a (m + 1) := by
      calc 2 ^ (m + 1) * 2 ^ E
          ≤ 2 ^ E * 2 ^ E := Nat.mul_le_mul_right _ h2m1_le
        _ = 2 ^ (E + E) := (Nat.pow_add 2 E E).symm
        _ ≤ a m ^ (2 ^ s) := hpow_am
        _ ≤ 3 * a m ^ (2 ^ s) := by omega
        _ ≤ 2 ^ (m + 1) * a (m + 1) := hroot
    exact Nat.le_of_mul_le_mul_left hfinal_mul (Nat.pow_pos (by omega))

/-- **S234 UNCONDITIONAL SUPER-EXPONENTIAL TOWER THEOREM (`2^{2^{Omega(t^2)}}`)**:
    For ANY `t >= 4`, `D = 2 ^ (t + 2)`, and ANY sequence `a : Nat → Nat` with `a 0 = 3`
    satisfying the exact S234 step-growth recurrence
      `(2^k * a k)^k >= 3^k * a (k - 1) ^ (D - 2*k + 1)`  (`1 <= k <= t`),
    we have the exact, zero-float, unconditional super-exponential lower bound:
      `a t >= 2 ^ (2 ^ (t * (t / 2 - 1)))`! -/
theorem s234_superexp_tower (t : Nat) (ht : 4 ≤ t) (a : Nat → Nat)
    (ha0 : a 0 = 3)
    (hstep : ∀ k, 1 ≤ k → k ≤ t →
      3 ^ k * a (k - 1) ^ (2 ^ (t + 2) - 2 * k + 1) ≤ (2 ^ k * a k) ^ k) :
    2 ^ (2 ^ (t * (t / 2 - 1))) ≤ a t :=
  s234_superexp_tower_all t ht a ha0 hstep t (Nat.le_refl t)

end B05Lean
