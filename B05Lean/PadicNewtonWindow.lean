import Std

/-!
# B05Lean.PadicNewtonWindow
First-principles Lean 4 formalization (zero external dependencies, zero `sorry`) of the
p-adic Newton Polygon Window Lemma driving S234 (Unconditional `2^{Omega(T^2)}`
Stabilization Barrier Theorem).
-/

namespace B05Lean

/-- Prime predicate via Euclid's lemma (completely standard, zero dependencies). -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ a b : Nat, p ∣ a * b → p ∣ a ∨ p ∣ b

/-- Exact p-adic valuation on `Nat`. -/
def vpNat (p n : Nat) : Nat :=
  if h : 2 ≤ p ∧ 0 < n ∧ p ∣ n then
    1 + vpNat p (n / p)
  else
    0
termination_by n
decreasing_by
  exact Nat.div_lt_self h.2.1 (by omega)

theorem vpNat_of_not_dvd {p n : Nat} (h : ¬ p ∣ n) : vpNat p n = 0 := by
  unfold vpNat; simp [h]

theorem vpNat_zero (p : Nat) : vpNat p 0 = 0 := by
  unfold vpNat; simp

theorem vpNat_one {p : Nat} (hp : 2 ≤ p) : vpNat p 1 = 0 := by
  apply vpNat_of_not_dvd
  intro hd
  have := Nat.le_of_dvd (by omega) hd
  omega

theorem vpNat_step {p n : Nat} (hp : 2 ≤ p) (hn : 0 < n) (hd : p ∣ n) :
    vpNat p n = 1 + vpNat p (n / p) := by
  conv => lhs; unfold vpNat
  simp [hp, hn, hd]

theorem pow_vpNat_dvd (p n : Nat) (hp : 2 ≤ p) (hn : 0 < n) :
    p ^ vpNat p n ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hd : p ∣ n
    · rw [vpNat_step hp hn hd]
      have hdiv_pos : 0 < n / p := by
        rcases hd with ⟨q, rfl⟩
        have hq : 0 < q := by
          cases q with
          | zero => omega
          | succ q' => exact Nat.succ_pos q'
        rw [Nat.mul_div_cancel_left q (by omega)]; exact hq
      have hsub := ih (n / p) (Nat.div_lt_self hn (by omega)) hdiv_pos
      let ev := vpNat p (n / p)
      rcases hsub with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      have hmul : p * (n / p) = n := Nat.mul_div_cancel' hd
      rw [Nat.pow_add, Nat.pow_one]
      calc n = p * (n / p) := hmul.symm
        _ = p * (p ^ ev * q) := by rw [hq]
        _ = p * p ^ ev * q := by ac_rfl
    · rw [vpNat_of_not_dvd hd, Nat.pow_zero]
      exact Nat.one_dvd n

theorem not_pow_succ_vpNat_dvd (p n : Nat) (hp : 2 ≤ p) (hn : 0 < n) :
    ¬ (p ^ (vpNat p n + 1) ∣ n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hd : p ∣ n
    · rw [vpNat_step hp hn hd]
      have hdiv_pos : 0 < n / p := by
        rcases hd with ⟨q, rfl⟩
        have hq : 0 < q := by
          cases q with
          | zero => omega
          | succ q' => exact Nat.succ_pos q'
        rw [Nat.mul_div_cancel_left q (by omega)]; exact hq
      have hsub := ih (n / p) (Nat.div_lt_self hn (by omega)) hdiv_pos
      intro hbad; apply hsub
      rcases hbad with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      have hmul : p * (n / p) = n := Nat.mul_div_cancel' hd
      have hpow : p ^ (1 + vpNat p (n / p) + 1) = p * p ^ (vpNat p (n / p) + 1) := by
        rw [Nat.add_assoc, Nat.pow_add, Nat.pow_one]
      rw [hpow] at hq
      have hq' : p * (n / p) = p * (p ^ (vpNat p (n / p) + 1) * q) := by
        calc p * (n / p) = n := hmul
          _ = p * p ^ (vpNat p (n / p) + 1) * q := hq
          _ = p * (p ^ (vpNat p (n / p) + 1) * q) := by ac_rfl
      exact Nat.eq_of_mul_eq_mul_left (by omega) hq'
    · rw [vpNat_of_not_dvd hd]
      simpa using hd

theorem vpNat_ge_of_pow_dvd {p n e : Nat} (hp : 2 ≤ p) (hn : 0 < n) (hd : p ^ e ∣ n) :
    e ≤ vpNat p n := by
  exact Classical.byContradiction fun hlt =>
    not_pow_succ_vpNat_dvd p n hp hn (Nat.dvd_trans (Nat.pow_dvd_pow p (by omega)) hd)

theorem vpNat_eq_of_dvd_not_dvd {p n e : Nat} (hp : 2 ≤ p) (hn : 0 < n)
    (hd : p ^ e ∣ n) (hnd : ¬ (p ^ (e + 1) ∣ n)) : vpNat p n = e := by
  have hle1 : e ≤ vpNat p n := vpNat_ge_of_pow_dvd hp hn hd
  have hle2 : vpNat p n ≤ e := Classical.byContradiction fun hlt =>
    hnd (Nat.dvd_trans (Nat.pow_dvd_pow p (by omega)) (pow_vpNat_dvd p n hp hn))
  omega

theorem vpNat_mul {p a b : Nat} (hp : IsPrime p) (ha : 0 < a) (hb : 0 < b) :
    vpNat p (a * b) = vpNat p a + vpNat p b := by
  let ea := vpNat p a
  let eb := vpNat p b
  rcases pow_vpNat_dvd p a hp.1 ha with ⟨qa, hqa⟩
  rcases pow_vpNat_dvd p b hp.1 hb with ⟨qb, hqb⟩
  have hnda : ¬ p ∣ qa := by
    intro ⟨r, hr⟩
    apply not_pow_succ_vpNat_dvd p a hp.1 ha
    refine ⟨r, ?_⟩
    calc a = p ^ ea * qa := hqa
      _ = p ^ ea * (p * r) := by rw [hr]
      _ = p ^ (ea + 1) * r := by rw [Nat.pow_succ]; ac_rfl
  have hndb : ¬ p ∣ qb := by
    intro ⟨r, hr⟩
    apply not_pow_succ_vpNat_dvd p b hp.1 hb
    refine ⟨r, ?_⟩
    calc b = p ^ eb * qb := hqb
      _ = p ^ eb * (p * r) := by rw [hr]
      _ = p ^ (eb + 1) * r := by rw [Nat.pow_succ]; ac_rfl
  apply vpNat_eq_of_dvd_not_dvd hp.1 (Nat.mul_pos ha hb)
  · refine ⟨qa * qb, ?_⟩
    calc a * b = (p ^ ea * qa) * (p ^ eb * qb) := by rw [← hqa, ← hqb]
      _ = p ^ (ea + eb) * (qa * qb) := by rw [Nat.pow_add]; ac_rfl
  · intro ⟨r, hr⟩
    have hpow : p ^ (ea + eb + 1) = p ^ ea * p ^ eb * p := by
      rw [Nat.pow_succ, Nat.pow_add]
    rw [hpow] at hr
    have heq : (p ^ ea * p ^ eb) * (qa * qb) = (p ^ ea * p ^ eb) * (p * r) := by
      calc (p ^ ea * p ^ eb) * (qa * qb)
          = (p ^ ea * qa) * (p ^ eb * qb) := by ac_rfl
        _ = a * b := by rw [← hqa, ← hqb]
        _ = p ^ ea * p ^ eb * p * r := hr
        _ = (p ^ ea * p ^ eb) * (p * r) := by ac_rfl
    have hp_pos : 0 < p := by have := hp.1; omega
    have hpos : 0 < p ^ ea * p ^ eb :=
      Nat.mul_pos (Nat.pow_pos hp_pos) (Nat.pow_pos hp_pos)
    have hqeq : qa * qb = p * r := Nat.eq_of_mul_eq_mul_left hpos heq
    rcases hp.2 qa qb ⟨r, hqeq⟩ with h1 | h2
    · exact hnda h1
    · exact hndb h2

theorem vpNat_int_add_ge {p : Nat} (hp : 2 ≤ p) {a b : Int}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0) :
    min (vpNat p a.natAbs) (vpNat p b.natAbs) ≤ vpNat p (a + b).natAbs := by
  let m := min (vpNat p a.natAbs) (vpNat p b.natAbs)
  have hda : ((p ^ m : Nat) : Int) ∣ a := by
    have h1 : p ^ m ∣ a.natAbs :=
      Nat.dvd_trans (Nat.pow_dvd_pow p (Nat.min_le_left _ _))
        (pow_vpNat_dvd p a.natAbs hp (Int.natAbs_pos.mpr ha))
    exact Int.ofNat_dvd_left.mpr h1
  have hdb : ((p ^ m : Nat) : Int) ∣ b := by
    have h1 : p ^ m ∣ b.natAbs :=
      Nat.dvd_trans (Nat.pow_dvd_pow p (Nat.min_le_right _ _))
        (pow_vpNat_dvd p b.natAbs hp (Int.natAbs_pos.mpr hb))
    exact Int.ofNat_dvd_left.mpr h1
  have hdab : ((p ^ m : Nat) : Int) ∣ a + b := Int.dvd_add hda hdb
  have hdab_nat : p ^ m ∣ (a + b).natAbs := Int.ofNat_dvd_left.mp hdab
  exact vpNat_ge_of_pow_dvd hp (Int.natAbs_pos.mpr hab) hdab_nat

/-- Exact p-adic valuation on nonzero rationals. -/
def vpRat (p : Nat) (q : Rat) : Int :=
  (vpNat p q.num.natAbs : Int) - (vpNat p q.den : Int)

theorem vpRat_normalize {p : Nat} (hp : IsPrime p) (n : Int) (d : Nat)
    (hn : n ≠ 0) (hd : d ≠ 0) :
    vpRat p (Rat.normalize n d hd) = (vpNat p n.natAbs : Int) - (vpNat p d : Int) := by
  by_cases hg1 : Nat.gcd n.natAbs d = 1
  · dsimp [vpRat, Rat.normalize, Rat.maybeNormalize]
    simp [hg1]
  · have hnum : (Rat.normalize n d hd).num = n / (Nat.gcd n.natAbs d : Int) := by
      simp [Rat.normalize, Rat.maybeNormalize, hg1]
    have hden : (Rat.normalize n d hd).den = d / Nat.gcd n.natAbs d := by
      simp [Rat.normalize, Rat.maybeNormalize, hg1]
    dsimp [vpRat]
    rw [hnum, hden]
    let g := Nat.gcd n.natAbs d
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right n.natAbs (Nat.pos_of_ne_zero hd)
    have hgd1 : g ∣ n.natAbs := Nat.gcd_dvd_left n.natAbs d
    have hgd2 : g ∣ d := Nat.gcd_dvd_right n.natAbs d
    have hdiv_int : (n / (g : Int)) * (g : Int) = n :=
      Int.ediv_mul_cancel (Int.ofNat_dvd_left.mpr hgd1)
    have hnum_abs_mul : (n / (g : Int)).natAbs * g = n.natAbs := by
      have := congrArg Int.natAbs hdiv_int
      simpa [Int.natAbs_mul] using this
    have h2 : (d / g) * g = d := Nat.div_mul_cancel hgd2
    have h1_pos : 0 < (n / (g : Int)).natAbs := by
      have hn_pos : 0 < n.natAbs := Int.natAbs_pos.mpr hn
      exact Classical.byContradiction fun h0 => by
        have : (n / (g : Int)).natAbs = 0 := by omega
        rw [this, Nat.zero_mul] at hnum_abs_mul; omega
    have h2_pos : 0 < d / g := by
      have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
      exact Classical.byContradiction fun h0 => by
        have hdg0 : d / g = 0 := Nat.eq_zero_of_not_pos h0
        rw [hdg0, Nat.zero_mul] at h2; omega
    have hv1 := congrArg (vpNat p) hnum_abs_mul
    have hv2 := congrArg (vpNat p) h2
    rw [vpNat_mul hp h1_pos hg_pos] at hv1
    rw [vpNat_mul hp h2_pos hg_pos] at hv2
    change (vpNat p (n / (g : Int)).natAbs : Int) - (vpNat p (d / g) : Int) =
      (vpNat p n.natAbs : Int) - (vpNat p d : Int)
    omega

theorem vpRat_intCast {p : Nat} (hp : 2 ≤ p) (a : Int) :
    vpRat p (a : Rat) = (vpNat p a.natAbs : Int) := by
  dsimp [vpRat]
  rw [vpNat_one hp]
  omega

theorem vpRat_neg {p : Nat} (q : Rat) : vpRat p (-q) = vpRat p q := by
  dsimp [vpRat]
  rw [Int.natAbs_neg]

theorem rat_num_ne_zero_of_ne_zero {q : Rat} (hq : q ≠ 0) : q.num ≠ 0 := by
  intro h0
  apply hq
  exact Rat.ext h0 (by
    have hcop := q.reduced
    rw [h0] at hcop
    simpa [Nat.gcd_zero_left] using hcop)

theorem vpRat_mul {p : Nat} (hp : IsPrime p) {q1 q2 : Rat} (h1 : q1 ≠ 0) (h2 : q2 ≠ 0) :
    vpRat p (q1 * q2) = vpRat p q1 + vpRat p q2 := by
  rw [Rat.mul_def]
  have hn1 : q1.num ≠ 0 := rat_num_ne_zero_of_ne_zero h1
  have hn2 : q2.num ≠ 0 := rat_num_ne_zero_of_ne_zero h2
  have hn12 : q1.num * q2.num ≠ 0 := Int.mul_ne_zero hn1 hn2
  have hd12 : q1.den * q2.den ≠ 0 := Nat.mul_ne_zero q1.den_nz q2.den_nz
  rw [vpRat_normalize hp _ _ hn12 hd12]
  rw [Int.natAbs_mul, vpNat_mul hp (Int.natAbs_pos.mpr hn1) (Int.natAbs_pos.mpr hn2),
      vpNat_mul hp q1.den_pos q2.den_pos]
  dsimp [vpRat]
  omega

theorem vpRat_add_ge {p : Nat} (hp : IsPrime p) {q1 q2 : Rat}
    (h1 : q1 ≠ 0) (h2 : q2 ≠ 0) (h12 : q1 + q2 ≠ 0) :
    min (vpRat p q1) (vpRat p q2) ≤ vpRat p (q1 + q2) := by
  rw [Rat.add_def]
  have hn1 : q1.num ≠ 0 := rat_num_ne_zero_of_ne_zero h1
  have hn2 : q2.num ≠ 0 := rat_num_ne_zero_of_ne_zero h2
  have hd12 : q1.den * q2.den ≠ 0 := Nat.mul_ne_zero q1.den_nz q2.den_nz
  have hsum_ne : q1.num * (q2.den : Int) + q2.num * (q1.den : Int) ≠ 0 := by
    intro hz
    apply h12
    rw [Rat.add_def, hz]
    by_cases hden1 : q1.den * q2.den = 1
    · exact Rat.ext (by simp [Rat.normalize, Rat.maybeNormalize, hden1])
        (by simp [Rat.normalize, Rat.maybeNormalize, hden1])
    · exact Rat.ext (by simp [Rat.normalize, Rat.maybeNormalize, hden1])
        (by simp [Rat.normalize, Rat.maybeNormalize, hden1, Nat.gcd_zero_left, Nat.div_self (Nat.pos_of_ne_zero hd12)])
  rw [vpRat_normalize hp _ _ hsum_ne hd12]
  have ha_ne : q1.num * (q2.den : Int) ≠ 0 :=
    Int.mul_ne_zero hn1 (Int.ofNat_ne_zero.mpr q2.den_nz)
  have hb_ne : q2.num * (q1.den : Int) ≠ 0 :=
    Int.mul_ne_zero hn2 (Int.ofNat_ne_zero.mpr q1.den_nz)
  have hadd := vpNat_int_add_ge hp.1 ha_ne hb_ne hsum_ne
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at hadd
  rw [vpNat_mul hp (Int.natAbs_pos.mpr hn1) q2.den_pos,
      vpNat_mul hp (Int.natAbs_pos.mpr hn2) q1.den_pos] at hadd
  rw [vpNat_mul hp q1.den_pos q2.den_pos]
  dsimp [vpRat]
  omega

/-- Strict ultrametric triangle law: if `vpRat p q1 < vpRat p q2`, then
    `q1 + q2 ≠ 0` and `vpRat p (q1 + q2) = vpRat p q1`. -/
theorem vpRat_add_eq_left {p : Nat} (hp : IsPrime p) {q1 q2 : Rat}
    (h1 : q1 ≠ 0) (h2 : q2 ≠ 0) (hlt : vpRat p q1 < vpRat p q2) :
    q1 + q2 ≠ 0 ∧ vpRat p (q1 + q2) = vpRat p q1 := by
  have hne : q1 + q2 ≠ 0 := by
    intro hz
    have hq1 : q1 = -q2 := by grind
    rw [hq1, vpRat_neg] at hlt
    omega
  refine ⟨hne, ?_⟩
  have hge := vpRat_add_ge hp h1 h2 hne
  have hle : vpRat p (q1 + q2) ≤ vpRat p q1 := by
    have hback : (q1 + q2) + (-q2) = q1 := by grind
    have hneg2 : -q2 ≠ 0 := by intro h0; apply h2; grind
    have hge2 := vpRat_add_ge hp hne hneg2 (by rw [hback]; exact h1)
    rw [hback, vpRat_neg] at hge2
    omega
  omega

/-- Finite sum `∑_{j=0}^{n} f j` in `Rat`. -/
def ratSum (f : Nat → Rat) : Nat → Rat
  | 0 => f 0
  | n + 1 => ratSum f n + f (n + 1)

/-- Lower bound on `vpRat` of a finite sum. -/
theorem vpRat_ratSum_ge {p : Nat} (hp : IsPrime p) (f : Nat → Rat) (n : Nat) (B : Int)
    (hB : ∀ j ≤ n, f j ≠ 0 → B ≤ vpRat p (f j)) :
    ratSum f n = 0 ∨ B ≤ vpRat p (ratSum f n) := by
  induction n with
  | zero =>
    dsimp [ratSum]
    by_cases h0 : f 0 = 0
    · exact Or.inl h0
    · exact Or.inr (hB 0 (Nat.le_refl 0) h0)
  | succ m ih =>
    dsimp [ratSum]
    have ih' := ih (fun j hj => hB j (Nat.le_trans hj (Nat.le_succ m)))
    by_cases hf : f (m + 1) = 0
    · rw [hf, Rat.add_zero]; exact ih'
    · rcases ih' with hsum0 | hsumB
      · rw [hsum0, Rat.zero_add]; exact Or.inr (hB (m + 1) (Nat.le_refl _) hf)
      · by_cases htot : ratSum f m + f (m + 1) = 0
        · exact Or.inl htot
        · right
          by_cases hsum_z : ratSum f m = 0
          · rw [hsum_z, Rat.zero_add]; exact hB (m + 1) (Nat.le_refl _) hf
          · have hadd := vpRat_add_ge hp hsum_z hf htot
            have hfm := hB (m + 1) (Nat.le_refl _) hf
            omega

/-- Killer Ultrametric Dominance Lemma:
    If a finite sum `∑_{j=0}^n f j` has a UNIQUE strictly minimal term at `jStar <= n`,
    then `ratSum f n ≠ 0` and `vpRat p (ratSum f n) = vpRat p (f jStar)`. -/
theorem ultrametric_unique_min_ne_zero {p : Nat} (hp : IsPrime p) (f : Nat → Rat)
    (n jStar : Nat) (hjStar : jStar ≤ n) (hjne : f jStar ≠ 0)
    (hmin : ∀ j ≤ n, j ≠ jStar → f j ≠ 0 → vpRat p (f jStar) < vpRat p (f j)) :
    ratSum f n ≠ 0 ∧ vpRat p (ratSum f n) = vpRat p (f jStar) := by
  induction n with
  | zero =>
    have hj0 : jStar = 0 := by omega
    subst hj0
    exact ⟨hjne, rfl⟩
  | succ m ih =>
    dsimp [ratSum]
    by_cases hjm : jStar = m + 1
    · subst hjm
      have hrest := vpRat_ratSum_ge hp f m (vpRat p (f (m + 1)) + 1) (fun j hj hne => by
        have hlt := hmin j (Nat.le_trans hj (Nat.le_succ m)) (by omega) hne
        omega)
      rcases hrest with h0 | hgt
      · rw [h0, Rat.zero_add]; exact ⟨hjne, rfl⟩
      · by_cases hsum0 : ratSum f m = 0
        · rw [hsum0, Rat.zero_add]; exact ⟨hjne, rfl⟩
        · have hres := vpRat_add_eq_left hp hjne hsum0 (by omega)
          rw [Rat.add_comm] at hres
          exact hres
    · have hjle : jStar ≤ m := by omega
      have ih' := ih hjle (fun j hj hne => hmin j (Nat.le_trans hj (Nat.le_succ m)) hne)
      by_cases hf : f (m + 1) = 0
      · rw [hf, Rat.add_zero]; exact ih'
      · have hlt : vpRat p (ratSum f m) < vpRat p (f (m + 1)) := by
          rw [ih'.2]
          exact hmin (m + 1) (Nat.le_refl _) (by omega) hf
        have hres := vpRat_add_eq_left hp ih'.1 hf hlt
        exact ⟨hres.1, by rw [hres.2, ih'.2]⟩

/-- Find maximal Newton slope `(aStar, bStar)` among `j ∈ {1, ..., k}` with `P j ≠ 0`. -/
theorem exists_max_newton_slope (p k : Nat) (hk : 1 ≤ k) (P : Nat → Int)
    (e : Nat) (he_eq : e = vpNat p (P 0).natAbs) (he_pos : 1 ≤ e)
    (hprim : ∃ j0, 1 ≤ j0 ∧ j0 ≤ k ∧ P j0 ≠ 0 ∧ vpNat p (P j0).natAbs = 0) :
    ∃ aStar bStar jMax : Nat,
      1 ≤ bStar ∧ bStar ≤ k ∧ 1 ≤ aStar ∧
      bStar * e ≤ k * aStar ∧
      1 ≤ jMax ∧ jMax ≤ k ∧ P jMax ≠ 0 ∧
      (bStar : Int) * (vpNat p (P jMax).natAbs : Int) + (jMax : Int) * (aStar : Int) = (bStar : Int) * (e : Int) ∧
      (∀ j ≤ k, P j ≠ 0 →
        (bStar : Int) * (vpNat p (P j).natAbs : Int) + (j : Int) * (aStar : Int) ≥ (bStar : Int) * (e : Int)) ∧
      (∀ j, jMax < j → j ≤ k → P j ≠ 0 →
        (bStar : Int) * (vpNat p (P j).natAbs : Int) + (j : Int) * (aStar : Int) > (bStar : Int) * (e : Int)) := by
  let fac : Nat := Nat.rec 1 (fun n acc => (n + 1) * acc) k
  have hfac_dvd : ∀ j, 1 ≤ j → j ≤ k → j ∣ fac := by
    have aux : ∀ m j, 1 ≤ j → j ≤ m → j ∣ (Nat.rec 1 (fun n acc => (n + 1) * acc) m) := by
      intro m
      induction m with
      | zero => intro j h1 h2; omega
      | succ m ih =>
        intro j h1 h2
        dsimp
        by_cases hjm : j = m + 1
        · subst hjm; exact Nat.dvd_mul_right (m + 1) _
        · rcases ih j h1 (by omega) with ⟨q, hq⟩
          refine ⟨(m + 1) * q, ?_⟩
          rw [hq]; ac_rfl
    exact aux k
  have hfac_pos : 0 < fac := by
    have aux : ∀ m, 0 < (Nat.rec 1 (fun n acc => (n + 1) * acc) m : Nat) := by
      intro m; induction m with
      | zero => decide
      | succ m ih => dsimp; exact Nat.mul_pos (Nat.succ_pos m) ih
    exact aux k
  let score : Nat → Int := fun j =>
    if 1 ≤ j ∧ P j ≠ 0 then
      ((e : Int) - (vpNat p (P j).natAbs : Int)) * ((fac / j : Nat) : Int)
    else
      -(Int.ofNat fac * (e : Int) + 1)
  have hex_max : ∀ m, 1 ≤ m → ∃ jMax, 1 ≤ jMax ∧ jMax ≤ m ∧
      (∀ j, 1 ≤ j → j ≤ m → score j ≤ score jMax) ∧
      (∀ j, jMax < j → j ≤ m → score j < score jMax) := by
    intro m hm
    induction m with
    | zero => omega
    | succ r ih =>
      by_cases hr0 : r = 0
      · subst hr0
        refine ⟨1, by omega, by omega, ?_, ?_⟩
        · intro j h1 h2
          have hj1 : j = 1 := by omega
          rw [hj1]
          exact Int.le_refl _
        · intro j h1 h2; omega
      · rcases ih (by omega) with ⟨jm, hjm1, hjm2, hle, hlt⟩
        by_cases hcmp : score jm ≤ score (r + 1)
        · refine ⟨r + 1, by omega, by omega, ?_, ?_⟩
          · intro j hj1 hj2
            by_cases hjr : j = r + 1
            · subst hjr; exact Int.le_refl _
            · exact Int.le_trans (hle j hj1 (by omega)) hcmp
          · intro j hj1 hj2; omega
        · refine ⟨jm, hjm1, by omega, ?_, ?_⟩
          · intro j hj1 hj2
            by_cases hjr : j = r + 1
            · subst hjr; omega
            · exact hle j hj1 (by omega)
          · intro j hj1 hj2
            by_cases hjr : j = r + 1
            · subst hjr; omega
            · exact hlt j hj1 (by omega)
  rcases hex_max k hk with ⟨jMax, hjM1, hjM2, hle, hlt⟩
  rcases hprim with ⟨j0, hj01, hj02, hj0ne, hj0v⟩
  have hscore_j0 : score j0 = (e : Int) * ((fac / j0 : Nat) : Int) := by
    dsimp [score]; simp [hj01, hj0ne, hj0v]
  have hj0_pos : 0 < fac / j0 := by
    have hm := Nat.div_mul_cancel (hfac_dvd j0 hj01 hj02)
    exact Classical.byContradiction fun h0 => by
      have h0' : fac / j0 = 0 := Nat.eq_zero_of_not_pos h0
      rw [h0', Nat.zero_mul] at hm; omega
  have hscore_pos : 0 < score jMax := by
    have h1 := hle j0 hj01 hj02
    have h2 : 0 < (e : Int) * ((fac / j0 : Nat) : Int) := Int.mul_pos (by omega) (by omega)
    omega
  have hfac_int_pos : (0 : Int) < Int.ofNat fac := Int.natCast_pos.mpr hfac_pos
  have hjM_ne : P jMax ≠ 0 := by
    intro h0
    have hsc0 : score jMax = -(Int.ofNat fac * (e : Int) + 1) := by dsimp [score]; simp [h0]
    have hfe : (0 : Int) < Int.ofNat fac * (e : Int) := Int.mul_pos hfac_int_pos (by omega)
    omega
  have hv_lt : vpNat p (P jMax).natAbs < e := by
    have hsc : score jMax = ((e : Int) - (vpNat p (P jMax).natAbs : Int)) * ((fac / jMax : Nat) : Int) := by
      dsimp [score]; simp [hjM1, hjM_ne]
    rw [hsc] at hscore_pos
    exact Classical.byContradiction fun hge => by
      have h1 : ((e : Int) - (vpNat p (P jMax).natAbs : Int)) ≤ 0 := by omega
      have h2 : (0 : Int) ≤ ((fac / jMax : Nat) : Int) := Int.natCast_nonneg (fac / jMax)
      have h3 := Int.mul_nonpos_of_nonpos_of_nonneg h1 h2
      omega
  let aStar : Nat := e - vpNat p (P jMax).natAbs
  let bStar : Nat := jMax
  have haStar_pos : 1 ≤ aStar := by dsimp [aStar]; omega
  have haStar_int : (aStar : Int) = (e : Int) - (vpNat p (P jMax).natAbs : Int) := by
    dsimp [aStar]; omega
  have hscM : score jMax = (aStar : Int) * ((fac / bStar : Nat) : Int) := by
    dsimp [score, bStar]; simp [hjM1, hjM_ne, haStar_int]
  have hfac_eq : ∀ j, 1 ≤ j → j ≤ k → ((fac / j : Nat) : Int) * (j : Int) = Int.ofNat fac := by
    intro j hj1 hj2
    have h := Nat.div_mul_cancel (hfac_dvd j hj1 hj2)
    have h' := congrArg Int.ofNat h
    simpa [Int.natCast_mul] using h'
  have hslope_clear : ∀ j (X : Int), 1 ≤ j → j ≤ k →
      X * ((fac / j : Nat) : Int) ≤ (aStar : Int) * ((fac / bStar : Nat) : Int) →
      X * (bStar : Int) ≤ (j : Int) * (aStar : Int) := by
    intro j X hj1 hj2 hcmp
    have hmul := Int.mul_le_mul_of_nonneg_right hcmp (Int.mul_nonneg (Int.natCast_nonneg j) (Int.natCast_nonneg bStar))
    have hfj := hfac_eq j hj1 hj2
    have hfM := hfac_eq bStar hjM1 hjM2
    have hL : X * ((fac / j : Nat) : Int) * ((j : Int) * (bStar : Int)) = Int.ofNat fac * (X * (bStar : Int)) := by
      calc _ = (((fac / j : Nat) : Int) * (j : Int)) * (X * (bStar : Int)) := by ac_rfl
        _ = _ := by rw [hfj]
    have hR : (aStar : Int) * ((fac / bStar : Nat) : Int) * ((j : Int) * (bStar : Int)) = Int.ofNat fac * ((j : Int) * (aStar : Int)) := by
      calc _ = (((fac / bStar : Nat) : Int) * (bStar : Int)) * ((j : Int) * (aStar : Int)) := by ac_rfl
        _ = _ := by rw [hfM]
    rw [hL, hR] at hmul
    exact Classical.byContradiction fun hbad => by
      have := Int.mul_lt_mul_of_pos_left (show (j : Int) * (aStar : Int) < X * (bStar : Int) by omega) hfac_int_pos
      omega
  have hslope_clear_lt : ∀ j (X : Int), 1 ≤ j → j ≤ k →
      X * ((fac / j : Nat) : Int) < (aStar : Int) * ((fac / bStar : Nat) : Int) →
      X * (bStar : Int) < (j : Int) * (aStar : Int) := by
    intro j X hj1 hj2 hcmp
    have hjb_pos : (0 : Int) < (j : Int) * (bStar : Int) := Int.mul_pos (by omega) (by omega)
    have hmul := Int.mul_lt_mul_of_pos_right hcmp hjb_pos
    have hfj := hfac_eq j hj1 hj2
    have hfM := hfac_eq bStar hjM1 hjM2
    have hL : X * ((fac / j : Nat) : Int) * ((j : Int) * (bStar : Int)) = Int.ofNat fac * (X * (bStar : Int)) := by
      calc _ = (((fac / j : Nat) : Int) * (j : Int)) * (X * (bStar : Int)) := by ac_rfl
        _ = _ := by rw [hfj]
    have hR : (aStar : Int) * ((fac / bStar : Nat) : Int) * ((j : Int) * (bStar : Int)) = Int.ofNat fac * ((j : Int) * (aStar : Int)) := by
      calc _ = (((fac / bStar : Nat) : Int) * (bStar : Int)) * ((j : Int) * (aStar : Int)) := by ac_rfl
        _ = _ := by rw [hfM]
    rw [hL, hR] at hmul
    exact Classical.byContradiction fun hbad => by
      have := Int.mul_le_mul_of_nonneg_left (show (j : Int) * (aStar : Int) ≤ X * (bStar : Int) by omega) (Int.le_of_lt hfac_int_pos)
      omega
  have hslope_le : bStar * e ≤ k * aStar := by
    have h1 := hle j0 hj01 hj02
    rw [hscore_j0, hscM] at h1
    have hcancel := hslope_clear j0 (e : Int) hj01 hj02 h1
    have hj0k : (j0 : Int) * (aStar : Int) ≤ (k : Int) * (aStar : Int) :=
      Int.mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg aStar)
    have te : (e : Int) * (bStar : Int) = (bStar : Int) * (e : Int) := Int.mul_comm _ _
    omega
  refine ⟨aStar, bStar, jMax, hjM1, hjM2, haStar_pos, hslope_le, hjM1, hjM2, hjM_ne, ?_, ?_, ?_⟩
  · rw [haStar_int, Int.mul_sub]; dsimp [bStar]; omega
  · intro j hjk hjne
    by_cases hj0 : j = 0
    · subst hj0; rw [← he_eq]; omega
    · have h1 := hle j (by omega) hjk
      have hscj : score j = ((e : Int) - (vpNat p (P j).natAbs : Int)) * ((fac / j : Nat) : Int) := by
        dsimp [score]; simp [show 1 ≤ j by omega, hjne]
      rw [hscj, hscM] at h1
      have hcancel := hslope_clear j ((e : Int) - (vpNat p (P j).natAbs : Int)) (by omega) hjk h1
      rw [Int.sub_mul, Int.mul_comm (vpNat p (P j).natAbs : Int), Int.mul_comm (e : Int)] at hcancel
      omega
  · intro j hjgt hjk hjne
    have h1 := hlt j hjgt hjk
    have hscj : score j = ((e : Int) - (vpNat p (P j).natAbs : Int)) * ((fac / j : Nat) : Int) := by
      dsimp [score]; simp [show 1 ≤ j by omega, hjne]
    rw [hscj, hscM] at h1
    have hcancel := hslope_clear_lt j ((e : Int) - (vpNat p (P j).natAbs : Int)) (by omega) hjk h1
    rw [Int.sub_mul, Int.mul_comm (vpNat p (P j).natAbs : Int), Int.mul_comm (e : Int)] at hcancel
    omega

/-- **CROWN JEWEL OF S234**: The p-Adic Newton Polygon Window Lemma! -/
theorem newton_window_lemma (p k : Nat) (hp : IsPrime p) (hk : 1 ≤ k)
    (P : Nat → Int) (hP0_ne : P 0 ≠ 0) (he_pos : 1 ≤ vpNat p (P 0).natAbs)
    (hprim : ∃ j0, 1 ≤ j0 ∧ j0 ≤ k ∧ P j0 ≠ 0 ∧ vpNat p (P j0).natAbs = 0)
    (s : Nat → Rat) (hs0_ne : s 0 ≠ 0) (hs0_val : vpRat p (s 0) = -(vpNat p (P 0).natAbs : Int))
    (hrec : ∀ m, 1 ≤ m → ratSum (fun j => (P j : Rat) * s (m - j)) (min m k) = 0) :
    ∃ aStar bStar : Nat,
      1 ≤ bStar ∧ bStar ≤ k ∧ 1 ≤ aStar ∧
      bStar * vpNat p (P 0).natAbs ≤ k * aStar ∧
      (∀ m, s m ≠ 0 →
        0 ≤ (bStar : Int) * vpRat p (s m) + (m : Int) * (aStar : Int) + (bStar : Int) * (vpNat p (P 0).natAbs : Int)) ∧
      (∀ M, ∃ m, M ≤ m ∧ m < M + k ∧ s m ≠ 0 ∧
        (bStar : Int) * vpRat p (s m) + (m : Int) * (aStar : Int) + (bStar : Int) * (vpNat p (P 0).natAbs : Int) = 0) := by
  let e := vpNat p (P 0).natAbs
  rcases exists_max_newton_slope p k hk P e rfl he_pos hprim with
    ⟨aStar, bStar, jMax, hb1, hbk, ha1, hslope, hjM1, hjM2, hjM_ne, hjM_eq, hge_all, hgt_above⟩
  have hglobal : ∀ m, s m ≠ 0 →
      0 ≤ (bStar : Int) * vpRat p (s m) + (m : Int) * (aStar : Int) + (bStar : Int) * (e : Int) := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hsm_ne
      by_cases hm0 : m = 0
      · subst hm0; dsimp [e]; rw [hs0_val, Int.mul_neg]; simp; omega
      · exact Classical.byContradiction fun hlt => by
          have hP0_rat : (P 0 : Rat) ≠ 0 := fun h0 => hP0_ne (Rat.intCast_inj.mp h0)
          have ht0_ne : (P 0 : Rat) * s m ≠ 0 := by
            intro h0
            rcases Rat.mul_eq_zero.mp h0 with h1 | h2
            · exact hP0_rat h1
            · exact hsm_ne h2
          have ht0_val : vpRat p ((P 0 : Rat) * s m) = (e : Int) + vpRat p (s m) := by
            rw [vpRat_mul hp hP0_rat hsm_ne, vpRat_intCast hp.1]
          have hdom := ultrametric_unique_min_ne_zero hp
            (fun j => (P j : Rat) * s (m - j)) (min m k) 0 (Nat.zero_le _) (by simpa using ht0_ne)
            (fun j hj hj0 hne => by
              have hPj_ne : P j ≠ 0 := by intro h0; apply hne; rw [h0]; simp
              have hsmj_ne : s (m - j) ≠ 0 := by intro h0; apply hne; rw [h0]; simp
              have hPj_rat : (P j : Rat) ≠ 0 := fun h0 => hPj_ne (Rat.intCast_inj.mp h0)
              rw [vpRat_mul hp hPj_rat hsmj_ne, vpRat_intCast hp.1]
              have h1 := hge_all j (by omega) hPj_ne
              have h2 := ih (m - j) (by omega) hsmj_ne
              have hmj : ((m - j : Nat) : Int) = (m : Int) - (j : Int) := by omega
              rw [hmj, Int.sub_mul] at h2
              simp only [Nat.sub_zero]
              rw [ht0_val]
              have hlt_mul : (bStar : Int) * ((e : Int) + vpRat p (s m)) <
                  (bStar : Int) * ((vpNat p (P j).natAbs : Int) + vpRat p (s (m - j))) := by
                rw [Int.mul_add, Int.mul_add]; omega
              exact Classical.byContradiction fun hbad => by
                have hle_b : ((vpNat p (P j).natAbs : Int) + vpRat p (s (m - j))) ≤ ((e : Int) + vpRat p (s m)) := by omega
                have := Int.mul_le_mul_of_nonneg_left hle_b (Int.natCast_nonneg bStar)
                omega)
          exact hdom.1 (hrec m (by omega))
  have hwindow : ∀ M, ∃ m, M ≤ m ∧ m < M + k ∧ s m ≠ 0 ∧
      (bStar : Int) * vpRat p (s m) + (m : Int) * (aStar : Int) + (bStar : Int) * (e : Int) = 0 := by
    intro M
    induction M using Nat.strongRecOn with
    | ind M ih =>
      by_cases hM0 : M = 0
      · subst hM0
        refine ⟨0, Nat.le_refl 0, by omega, hs0_ne, ?_⟩
        dsimp [e]; rw [hs0_val, Int.mul_neg]; simp; omega
      · exact Classical.byContradiction fun hno => by
          have hprev := ih (M - 1) (by omega)
          rcases hprev with ⟨m0, hm0_ge, hm0_lt, hm0_ne, hm0_eq⟩
          have hm0_is : m0 = M - 1 := Classical.byContradiction fun hne =>
            hno ⟨m0, by omega, by omega, hm0_ne, hm0_eq⟩
          subst hm0_is
          let mT := (M - 1) + jMax
          have hmT_ge1 : 1 ≤ mT := by dsimp [mT]; omega
          have hjM_le_min : jMax ≤ min mT k := by dsimp [mT]; omega
          have hPjM_rat : (P jMax : Rat) ≠ 0 := fun h0 => hjM_ne (Rat.intCast_inj.mp h0)
          have hsub_eq : mT - jMax = M - 1 := by dsimp [mT]; omega
          have htM_ne : (P jMax : Rat) * s (mT - jMax) ≠ 0 := by
            rw [hsub_eq]
            intro h0
            rcases Rat.mul_eq_zero.mp h0 with h1 | h2
            · exact hPjM_rat h1
            · exact hm0_ne h2
          have htM_val : (bStar : Int) * vpRat p ((P jMax : Rat) * s (mT - jMax)) = -((mT : Int) * (aStar : Int)) := by
            rw [hsub_eq, vpRat_mul hp hPjM_rat hm0_ne, vpRat_intCast hp.1, Int.mul_add]
            have hmT_int : (mT : Int) = ((M - 1 : Nat) : Int) + (jMax : Int) := Int.natCast_add (M - 1) jMax
            rw [hmT_int, Int.add_mul]
            omega
          have hdom := ultrametric_unique_min_ne_zero hp
            (fun j => (P j : Rat) * s (mT - j)) (min mT k) jMax hjM_le_min htM_ne
            (fun j hj hjne hne => by
              have hPj_ne : P j ≠ 0 := by intro h0; apply hne; rw [h0]; simp
              have hsmj_ne : s (mT - j) ≠ 0 := by intro h0; apply hne; rw [h0]; simp
              have hPj_rat : (P j : Rat) ≠ 0 := fun h0 => hPj_ne (Rat.intCast_inj.mp h0)
              rw [vpRat_mul hp hPj_rat hsmj_ne, vpRat_intCast hp.1]
              have hmj_int : ((mT - j : Nat) : Int) = (mT : Int) - (j : Int) := by omega
              have hlt_mul : (bStar : Int) * vpRat p ((P jMax : Rat) * s (mT - jMax)) <
                  (bStar : Int) * ((vpNat p (P j).natAbs : Int) + vpRat p (s (mT - j))) := by
                rw [htM_val, Int.mul_add]
                by_cases hjlt : j < jMax
                · have hslack_ge := hglobal (mT - j) hsmj_ne
                  have hslack_ne : (bStar : Int) * vpRat p (s (mT - j)) + ((mT - j : Nat) : Int) * (aStar : Int) + (bStar : Int) * (e : Int) ≠ 0 :=
                    fun hz => hno ⟨mT - j, by dsimp [mT]; omega, by dsimp [mT]; omega, hsmj_ne, hz⟩
                  have hPge := hge_all j (by omega) hPj_ne
                  rw [hmj_int, Int.sub_mul] at hslack_ge hslack_ne
                  omega
                · have hPgt := hgt_above j (by omega) (by omega) hPj_ne
                  have hslack_ge := hglobal (mT - j) hsmj_ne
                  rw [hmj_int, Int.sub_mul] at hslack_ge
                  omega
              exact Classical.byContradiction fun hbad => by
                have hle_b : ((vpNat p (P j).natAbs : Int) + vpRat p (s (mT - j))) ≤ vpRat p ((P jMax : Rat) * s (mT - jMax)) := by omega
                have := Int.mul_le_mul_of_nonneg_left hle_b (Int.natCast_nonneg bStar)
                omega)
          exact hdom.1 (hrec mT hmT_ge1)
  exact ⟨aStar, bStar, hb1, hbk, ha1, hslope, hglobal, hwindow⟩

/-- **S234 Step-Growth Ultrametric Dominance**:
    Forces `M_val - e ≤ C_k` regardless of `beta_k` (even when `theta_k = 0`)! -/
theorem s234_ultrametric_Ck_dominance
    (e c_prev M_val C_k : Int) (v_beta v_Pk_low v_Rk : Int)
    (he0 : 0 ≤ e)
    (hv_Rk : v_Rk ≤ -M_val)
    (h_low_ge : 0 ≤ v_Pk_low)
    (h_lead_int : 0 ≤ C_k + v_beta + e - c_prev)
    (h_coeff_int : (v_beta + v_Pk_low - c_prev > v_Rk → 0 ≤ C_k + v_Rk)) :
    M_val - e ≤ C_k := by
  by_cases hcase : v_beta + v_Pk_low - c_prev > v_Rk
  · have h1 := h_coeff_int hcase; omega
  · omega

end B05Lean
