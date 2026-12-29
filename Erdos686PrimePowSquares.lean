/-
Erdos Problem #686 (UNCONDITIONAL non-existence for ALL prime-power squares
N = p^(2r) at k = 2 and k = 4):
Standalone zero-Mathlib Lean 4.37.1 proof.

Main theorems (zero Mathlib, zero `Std` imports, zero `sorry`, zero `native_decide`):
1. `erdos686_prime_pow_square_k2_no_sol`:
   For ALL primes `p`, ALL `r >= 1`, ALL `n : Nat`, ALL `m >= n + 2`:
     `(p ^ r) * (p ^ r) * prod2 n != prod2 m`.

2. `erdos686_prime_pow_square_k4_no_sol`:
   For ALL primes `p`, ALL `r >= 1`, ALL `n : Nat`, ALL `m >= n + 4`:
     `(p ^ r) * (p ^ r) * prod4 n != prod4 m`.

Proof outline:
- By difference-of-squares bounds (`a + b <= 1 + a * b`):
  - For `k = 2`: `2 * (2 * n + 3) <= t`.
  - For `k = 4`: `2 * (n^2 + 5 * n + 5) <= t`.
- Since `t = p ^ r` is a prime power:
  - At `k = 2`: `gcd(m + 1, m + 2) = 1`, so `t^2 | m + 1` or `t^2 | m + 2`,
    giving `m + 2 >= t^2`, `X = 2m + 3 >= 2*t^2 - 1`, `Y >= t`,
    contradicting `2 * Y <= t`.
  - At `k = 4`: `(A - 1)(A + 1) = t^2 * (B - 1)(B + 1)` with `gcd(A - 1, A + 1) | 2`.
    - For odd `p`: `t^2 | A - 1` or `t^2 | A + 1`, giving `A >= t^2 - 1`,
      `4 * B^2 > t^2`, so `2 * B > t`, contradicting `2 * B <= t`.
    - For `p = 2`: `t^2 / 2 | A - 1` or `t^2 / 2 | A + 1`, giving `A >= t^2 / 2 - 1`,
      `4 * B^2 >= t^2`, so `2 * B = t = 2^r`, contradicting `B = n^2 + 5*n + 5` odd!

Author: @staccoverflow
-/

import Init

namespace Erdos686PrimePowSquares

/-- Primality predicate (standalone, zero Mathlib). -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Product of 2 consecutive integers `(n + 1) * (n + 2)`. -/
def prod2 (n : Nat) : Nat := (n + 1) * (n + 2)

/-- Product of 4 consecutive integers `(n + 1) * (n + 2) * (n + 3) * (n + 4)`. -/
def prod4 (n : Nat) : Nat := (n + 1) * (n + 2) * (n + 3) * (n + 4)

theorem four_prod2_add_one (n : Nat) :
    4 * prod2 n + 1 = (2 * n + 3) * (2 * n + 3) := by
  dsimp [prod2]
  calc
    4 * ((n + 1) * (n + 2)) + 1
        = 4 * (n * n + 3 * n + 2) + 1 := by
          simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul]; omega
    _ = 4 * (n * n) + 12 * n + 9 := by
          simp only [Nat.mul_add]; omega
    _ = (2 * n + 3) * (2 * n + 3) := by
          simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm]
          rw [show 2 * (2 * n) = 4 * n by rw [← Nat.mul_assoc]]
          simp only [Nat.mul_left_comm n 4 n]; omega

theorem prod4_add_one (n : Nat) :
    prod4 n + 1 = (n * n + 5 * n + 5) * (n * n + 5 * n + 5) := by
  dsimp [prod4]
  have h14 : (n + 1) * (n + 4) = n * n + 5 * n + 4 := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul]; omega
  have h23 : (n + 2) * (n + 3) = n * n + 5 * n + 6 := by
    simp only [Nat.mul_add, Nat.add_mul]; omega
  have hrearr : (n + 1) * (n + 2) * (n + 3) * (n + 4)
      = ((n + 1) * (n + 4)) * ((n + 2) * (n + 3)) := by
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  rw [hrearr, h14, h23]
  let B := n * n + 5 * n + 4
  change B * (B + 2) + 1 = (B + 1) * (B + 1)
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]; omega

theorem diff_sq_bound {x y t : Nat} (ht : 2 ≤ t)
    (heq : x * x = y * y + (t * t - 1)) : 2 * x ≤ t * t := by
  have hy_lt_x : y < x := by
    by_cases hle : x ≤ y
    · have : x * x ≤ y * y := Nat.mul_le_mul hle hle
      have ht4 : 4 ≤ t * t := Nat.mul_le_mul ht ht
      omega
    · omega
  have hsum_dvd : (x - y) * (x + y) = t * t - 1 := by
    have hdiff : (x - y) * (x + y) + y * y = x * x := by
      let d := x - y
      have hx : x = d + y := by omega
      change d * (x + y) + y * y = x * x
      rw [hx]
      calc
        d * (d + y + y) + y * y
            = d * d + d * y + d * y + y * y := by simp only [Nat.mul_add, Nat.add_assoc]
        _ = (d + y) * (d + y) := by
              simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm y d]; omega
    omega
  have hxy_ge1 : 1 ≤ x - y := by omega
  have h2x : 2 * x = (x - y) + (x + y) := by omega
  have hab : (x - y) + (x + y) ≤ 1 + (x - y) * (x + y) := by
    have h2 : 1 ≤ x + y := by omega
    obtain ⟨a', ha'⟩ := Nat.exists_eq_add_of_le hxy_ge1
    obtain ⟨b', hb'⟩ := Nat.exists_eq_add_of_le h2
    have ha_sub : x - y - 1 = a' := by omega
    have hb_sub : x + y - 1 = b' := by omega
    rw [ha', hb']
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]; omega
  rw [h2x, hsum_dvd] at *
  have ht4 : 4 ≤ t * t := Nat.mul_le_mul ht ht
  omega

theorem square_k2_bound {t n m : Nat} (ht : 2 ≤ t)
    (heq : t * t * prod2 n = prod2 m) :
    2 * (2 * n + 3) ≤ t := by
  let x := t * (2 * n + 3)
  let y := 2 * m + 3
  have hsq : x * x = y * y + (t * t - 1) := by
    have hn := four_prod2_add_one n
    have hm := four_prod2_add_one m
    have hx_eq : x * x = t * t * (4 * prod2 n + 1) := by
      rw [hn]; dsimp [x]; simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    have h4 : t * t * (4 * prod2 n) = 4 * prod2 m := by
      rw [← heq]; simp only [Nat.mul_assoc, Nat.mul_left_comm]
    have ht4 : 4 ≤ t * t := Nat.mul_le_mul ht ht
    rw [hx_eq, Nat.mul_add, Nat.mul_one, h4, ← hm]; omega
  have h2x := diff_sq_bound ht hsq
  have hmul : t * (2 * (2 * n + 3)) ≤ t * t := by
    dsimp [x] at h2x
    calc t * (2 * (2 * n + 3)) = 2 * (t * (2 * n + 3)) := by rw [Nat.mul_left_comm]
      _ ≤ t * t := h2x
  exact Nat.le_of_mul_le_mul_left hmul (by omega : 0 < t)

theorem square_k4_bound {t n m : Nat} (ht : 2 ≤ t)
    (heq : t * t * prod4 n = prod4 m) :
    2 * (n * n + 5 * n + 5) ≤ t := by
  let B := n * n + 5 * n + 5
  let A := m * m + 5 * m + 5
  let x := t * B
  have hsq : x * x = A * A + (t * t - 1) := by
    have hn := prod4_add_one n
    have hm := prod4_add_one m
    have hx_eq : x * x = t * t * (prod4 n + 1) := by
      rw [hn]; dsimp [x, B]; simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    have ht4 : 4 ≤ t * t := Nat.mul_le_mul ht ht
    rw [hx_eq, Nat.mul_add, Nat.mul_one, heq, ← hm]; omega
  have h2x := diff_sq_bound ht hsq
  have hmul : t * (2 * B) ≤ t * t := by
    dsimp [x] at h2x
    calc t * (2 * B) = 2 * (t * B) := by rw [Nat.mul_left_comm]
      _ ≤ t * t := h2x
  exact Nat.le_of_mul_le_mul_left hmul (by omega : 0 < t)

theorem gcd_prime_eq_one {p a : Nat} (hp : IsPrime p) (hnd : ¬ p ∣ a) :
    Nat.gcd p a = 1 := by
  rcases hp.2 (Nat.gcd p a) (Nat.gcd_dvd_left p a) with h1 | heq
  · exact h1
  · exfalso; apply hnd; rw [← heq]; exact Nat.gcd_dvd_right p a

theorem gcd_pow_eq_one {p e a : Nat} (hp : IsPrime p) (hnd : ¬ p ∣ a) :
    Nat.gcd (p ^ e) a = 1 :=
  Nat.Coprime.pow_left e (gcd_prime_eq_one hp hnd)

theorem dvd_of_cop_left {a b c : Nat} (hc : Nat.gcd a b = 1) (hd : a ∣ b * c) : a ∣ c :=
  Nat.Coprime.dvd_of_dvd_mul_left hc hd

theorem dvd_of_cop_right {a b c : Nat} (hc : Nat.gcd a b = 1) (hd : a ∣ c * b) : a ∣ c := by
  rw [Nat.mul_comm] at hd
  exact Nat.Coprime.dvd_of_dvd_mul_left hc hd

theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (hd : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · exact Or.inr (dvd_of_cop_left (gcd_prime_eq_one hp ha) hd)

theorem dvd_pow_of_pos (p e : Nat) (he : 1 ≤ e) : p ∣ p ^ e := by
  cases e with
  | zero => omega
  | succ e' => rw [Nat.pow_succ]; exact Nat.dvd_mul_left p _

/-- Theorem 1: NO `k = 2` solution exists for ANY prime-power square `(p^r)^2`. -/
theorem erdos686_prime_pow_square_k2_no_sol (p r : Nat) (hp : IsPrime p) (hr : 1 ≤ r) :
    ¬ ∃ n m : Nat, n + 2 ≤ m ∧ (p ^ r) * (p ^ r) * prod2 n = prod2 m := by
  rintro ⟨n, m, _, heq⟩
  let t := p ^ r
  have ht2 : 2 ≤ t := by
    have h1 : p ^ 1 ≤ p ^ r := Nat.pow_le_pow_right (by have := hp.1; omega) hr
    rw [Nat.pow_one] at h1
    exact Nat.le_trans hp.1 h1
  have hbound : 2 * (2 * n + 3) ≤ t := square_k2_bound ht2 heq
  -- t^2 = p^(2*r) divides (m + 1) * (m + 2), and gcd(m + 1, m + 2) = 1
  have hp2r_eq : p ^ (2 * r) = t * t := by
    dsimp [t]; rw [show 2 * r = r + r by omega, Nat.pow_add]
  have hp2r_dvd : p ^ (2 * r) ∣ (m + 1) * (m + 2) := by
    rw [hp2r_eq]; exact ⟨prod2 n, heq.symm⟩
  have hp_dvd : p ∣ (m + 1) * (m + 2) :=
    Nat.dvd_trans (dvd_pow_of_pos p (2 * r) (by omega)) hp2r_dvd
  have ht2_le_m2 : t * t ≤ m + 2 := by
    rcases prime_dvd_mul hp hp_dvd with h1 | h2
    · have hnd2 : ¬ p ∣ m + 2 := fun hd2 => by
        have := Nat.le_of_dvd Nat.one_pos (by have := Nat.dvd_sub hd2 h1; rwa [show (m + 2) - (m + 1) = 1 by omega] at this)
        have := hp.1; omega
      have hd1 : p ^ (2 * r) ∣ m + 1 := dvd_of_cop_right (gcd_pow_eq_one hp hnd2) hp2r_dvd
      have hle := Nat.le_of_dvd (by omega) hd1
      rw [hp2r_eq] at hle; omega
    · have hnd1 : ¬ p ∣ m + 1 := fun hd1 => by
        have := Nat.le_of_dvd Nat.one_pos (by have := Nat.dvd_sub h2 hd1; rwa [show (m + 2) - (m + 1) = 1 by omega] at this)
        have := hp.1; omega
      have hd2 : p ^ (2 * r) ∣ m + 2 := dvd_of_cop_left (gcd_pow_eq_one hp hnd1) hp2r_dvd
      have hle := Nat.le_of_dvd (by omega) hd2
      rw [hp2r_eq] at hle; exact hle
  -- Now X = 2*m + 3 >= 2*t^2 - 1, so t^2 * Y^2 = X^2 + t^2 - 1 >= t^4, hence Y >= t, contradicting 2*Y <= t!
  let X := 2 * m + 3
  let Y := 2 * n + 3
  have hX_lb : 2 * (t * t) - 1 ≤ X := by dsimp [X]; omega
  have ht2_Y2 : t * t * (Y * Y) = X * X + (t * t - 1) := by
    have hn := four_prod2_add_one n
    have hm := four_prod2_add_one m
    have h4 : t * t * (4 * prod2 n) = 4 * prod2 m := by
      dsimp only [t]; rw [← heq]; simp only [Nat.mul_assoc, Nat.mul_left_comm]
    have ht4 : 4 ≤ t * t := Nat.mul_le_mul ht2 ht2
    calc
      t * t * (Y * Y) = t * t * (4 * prod2 n + 1) := by rw [hn]
      _ = t * t * (4 * prod2 n) + t * t := by rw [Nat.mul_add, Nat.mul_one]
      _ = 4 * prod2 m + t * t := by rw [h4]
      _ = (4 * prod2 m + 1) + (t * t - 1) := by omega
      _ = X * X + (t * t - 1) := by rw [hm]
  have hX2_lb : (2 * (t * t) - 1) * (2 * (t * t) - 1) ≤ X * X :=
    Nat.mul_le_mul hX_lb hX_lb
  have hsq_ge : t * t * (t * t) ≤ (2 * (t * t) - 1) * (2 * (t * t) - 1) + (t * t - 1) := by
    let u := t * t
    have hu4 : 4 ≤ u := Nat.mul_le_mul ht2 ht2
    have heq_u : (2 * u - 1) * (2 * u - 1) + 4 * u = 4 * (u * u) + 1 := by
      obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ 2 * u)
      have hsub : 2 * u - 1 = w := by omega
      rw [hsub]
      calc
        w * w + 4 * u = w * w + 2 * (1 + w) := by
          rw [← hw, ← Nat.mul_assoc 2 2 u]
        _ = (1 + w) * (1 + w) + 1 := by
              simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]; omega
        _ = (2 * u) * (2 * u) + 1 := by rw [← hw]
        _ = 4 * (u * u) + 1 := by
              have h4u' : (2 * u) * (2 * u) = 4 * (u * u) := by
                calc (2 * u) * (2 * u) = (2 * 2) * (u * u) := by
                        simp only [Nat.mul_assoc, Nat.mul_left_comm]
                  _ = 4 * (u * u) := rfl
              rw [h4u']
    have h4u : u * u + 4 * u ≤ 4 * (u * u) + u := by
      have h1 : 4 * u ≤ 3 * (u * u) := by
        calc 4 * u ≤ u * u := Nat.mul_le_mul_right u hu4
          _ ≤ 3 * (u * u) := Nat.le_mul_of_pos_left _ (by decide)
      omega
    change u * u ≤ (2 * u - 1) * (2 * u - 1) + (u - 1)
    omega
  have hY_ge_t : t * t ≤ Y * Y := by
    have : t * t * (t * t) ≤ t * t * (Y * Y) := by omega
    exact Nat.le_of_mul_le_mul_left this (by have := Nat.mul_le_mul ht2 ht2; omega : 0 < t * t)
  have ht_le_Y : t ≤ Y := by
    by_cases hlt : Y < t
    · have : Y * Y < t * t := Nat.mul_lt_mul_of_lt_of_lt hlt hlt
      omega
    · omega
  omega

/-- Helper: `n * n + 5 * n + 5` is always odd. -/
theorem b_odd (n : Nat) : (n * n + 5 * n + 5) % 2 = 1 := by
  have : (n * n) % 2 = n % 2 := by
    rw [Nat.mul_mod]
    have hm : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hm with h | h <;> rw [h]
  omega

/-- Theorem 2: NO `k = 4` solution exists for ANY prime-power square `(p^r)^2`. -/
theorem erdos686_prime_pow_square_k4_no_sol (p r : Nat) (hp : IsPrime p) (hr : 1 ≤ r) :
    ¬ ∃ n m : Nat, n + 4 ≤ m ∧ (p ^ r) * (p ^ r) * prod4 n = prod4 m := by
  rintro ⟨n, m, _, heq⟩
  let t := p ^ r
  let B := n * n + 5 * n + 5
  let A := m * m + 5 * m + 5
  have ht2 : 2 ≤ t := by
    have h1 : p ^ 1 ≤ p ^ r := Nat.pow_le_pow_right (by have := hp.1; omega) hr
    rw [Nat.pow_one] at h1
    exact Nat.le_trans hp.1 h1
  have hB5 : 5 ≤ B := by dsimp [B]; omega
  have hA5 : 5 ≤ A := by dsimp [A]; omega
  have hbound : 2 * B ≤ t := square_k4_bound ht2 heq
  -- A^2 - 1 = t^2 * (B^2 - 1), i.e. (A - 1) * (A + 1) = t^2 * prod4 n
  have hA_eq : t * t * prod4 n = (A - 1) * (A + 1) := by
    have hm := prod4_add_one m
    have hprod_eq : (A - 1) * (A + 1) = prod4 m := by
      have hsq : (A - 1) * (A + 1) + 1 = A * A := by
        obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ A)
        have hsub : A - 1 = w := by omega
        rw [hsub, hw]
        simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]; omega
      change (A - 1) * (A + 1) = prod4 m
      change prod4 m + 1 = A * A at hm
      omega
    rw [hprod_eq, heq]
  have ht2_B2 : t * t * (B * B) = A * A + (t * t - 1) := by
    have hn := prod4_add_one n
    have hm := prod4_add_one m
    have ht4 : 4 ≤ t * t := Nat.mul_le_mul ht2 ht2
    calc
      t * t * (B * B) = t * t * (prod4 n + 1) := by rw [hn]
      _ = t * t * prod4 n + t * t := by rw [Nat.mul_add, Nat.mul_one]
      _ = prod4 m + t * t := by rw [heq]
      _ = (prod4 m + 1) + (t * t - 1) := by omega
      _ = A * A + (t * t - 1) := by rw [hm]
  have hp2r_eq : p ^ (2 * r) = t * t := by
    dsimp [t]; rw [show 2 * r = r + r by omega, Nat.pow_add]
  have hp2r_dvd : p ^ (2 * r) ∣ (A - 1) * (A + 1) := by
    rw [hp2r_eq]; exact ⟨prod4 n, hA_eq.symm⟩
  -- Helper: given a lower bound t^2 <= 2 * (A + 1), deduce 4 * B^2 >= t^2 (hence 2 * B >= t)
  have hge_of_A : ∀ A' : Nat, A' = A → t * t ≤ 2 * (A' + 1) → t ≤ 2 * B := by
    intro A' hA' hlb
    subst A'
    have h2A_lb : t * t - 2 ≤ 2 * A := by omega
    have h4B2 : t * t * (t * t) ≤ t * t * (4 * (B * B)) := by
      have hmul4 : t * t * (4 * (B * B)) = (2 * A) * (2 * A) + 4 * (t * t - 1) := by
        calc
          t * t * (4 * (B * B)) = 4 * (t * t * (B * B)) := by rw [Nat.mul_left_comm]
          _ = 4 * (A * A + (t * t - 1)) := by rw [ht2_B2]
          _ = 4 * (A * A) + 4 * (t * t - 1) := by rw [Nat.mul_add]
          _ = (2 * A) * (2 * A) + 4 * (t * t - 1) := by
                have : (2 * A) * (2 * A) = 4 * (A * A) := by
                  calc (2 * A) * (2 * A) = (2 * 2) * (A * A) := by simp only [Nat.mul_assoc, Nat.mul_left_comm]
                    _ = 4 * (A * A) := rfl
                rw [this]
      rw [hmul4]
      have hsq_lb : (t * t - 2) * (t * t - 2) ≤ (2 * A) * (2 * A) :=
        Nat.mul_le_mul h2A_lb h2A_lb
      have hident : t * t * (t * t) ≤ (t * t - 2) * (t * t - 2) + 4 * (t * t - 1) := by
        let u := t * t
        have hu4 : 4 ≤ u := Nat.mul_le_mul ht2 ht2
        obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ u)
        have hsub : u - 2 = w := by omega
        change u * u ≤ (u - 2) * (u - 2) + 4 * (u - 1)
        rw [hsub, hw]
        simp only [Nat.mul_add, Nat.add_mul]; omega
      exact Nat.le_trans hident (Nat.add_le_add_right hsq_lb _)
    have h4B2_le : t * t ≤ 4 * (B * B) :=
      Nat.le_of_mul_le_mul_left h4B2 (by have := Nat.mul_le_mul ht2 ht2; omega : 0 < t * t)
    by_cases hlt : 2 * B < t
    · have : (2 * B) * (2 * B) < t * t := Nat.mul_lt_mul_of_lt_of_lt hlt hlt
      have hsqB : (2 * B) * (2 * B) = 4 * (B * B) := by
        calc (2 * B) * (2 * B) = (2 * 2) * (B * B) := by simp only [Nat.mul_assoc, Nat.mul_left_comm]
          _ = 4 * (B * B) := rfl
      omega
    · omega
  by_cases hp2 : p = 2
  · -- Case p = 2: t = 2^r, gcd(A - 1, A + 1) | 2, so 2^(2r - 1) | A - 1 or A + 1.
    -- Thus t^2 / 2 <= A + 1, so t^2 <= 2*(A + 1), giving 2 * B >= t, hence 2 * B = 2^r,
    -- contradicting B = n^2 + 5*n + 5 odd!
    subst p
    have hpow_pred : 2 ^ (2 * r - 1) ∣ (A - 1) ∨ 2 ^ (2 * r - 1) ∣ (A + 1) := by
      have hp_dvd : 2 ∣ (A - 1) * (A + 1) :=
        Nat.dvd_trans (dvd_pow_of_pos 2 (2 * r) (by omega)) hp2r_dvd
      have hA_odd : A % 2 = 1 := b_odd m
      have h2_d1 : 2 ∣ A - 1 := by omega
      have h2_d2 : 2 ∣ A + 1 := by omega
      -- One of (A-1)/2, (A+1)/2 is odd!
      obtain ⟨u, hu⟩ := h2_d1
      obtain ⟨v, hv⟩ := h2_d2
      have hvu : v = u + 1 := by omega
      have hp2_2r : 2 ^ (2 * r) = 2 * 2 * 2 ^ (2 * r - 2) := by
        have hsplit : 2 * r = (2 * r - 2) + 2 := by omega
        conv => lhs; rw [hsplit, Nat.pow_succ, Nat.pow_succ]
        simp only [Nat.mul_assoc, Nat.mul_comm]
      have hprod_uv : 2 ^ (2 * r - 2) ∣ u * v := by
        rw [hu, hv, hp2_2r] at hp2r_dvd
        obtain ⟨c, hc⟩ := hp2r_dvd
        have hmul : 4 * (u * v) = 4 * (2 ^ (2 * r - 2) * c) := by
          calc
            4 * (u * v) = 2 * u * (2 * v) := by simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
            _ = 2 * 2 * 2 ^ (2 * r - 2) * c := hc
            _ = 4 * (2 ^ (2 * r - 2) * c) := by rw [Nat.mul_assoc]
        exact ⟨c, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) hmul⟩
      by_cases hu_odd : u % 2 = 1
      · have hcop_u : Nat.gcd (2 ^ (2 * r - 2)) u = 1 := by
          apply gcd_pow_eq_one hp
          intro h2u; obtain ⟨c, hc⟩ := h2u; omega
        have hd_v : 2 ^ (2 * r - 2) ∣ v := dvd_of_cop_left hcop_u hprod_uv
        right
        rw [hv, show 2 * r - 1 = (2 * r - 2) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
        exact Nat.mul_dvd_mul_left 2 hd_v
      · have hv_odd : v % 2 = 1 := by omega
        have hcop_v : Nat.gcd (2 ^ (2 * r - 2)) v = 1 := by
          apply gcd_pow_eq_one ⟨by decide, by
            intro d hd; have := Nat.le_of_dvd (by decide) hd
            match d with
            | 0 => obtain ⟨c, hc⟩ := hd; simp at hc
            | 1 => exact Or.inl rfl
            | 2 => exact Or.inr rfl
            | _ + 3 => omega⟩
          intro h2v; obtain ⟨c, hc⟩ := h2v; omega
        have hd_u : 2 ^ (2 * r - 2) ∣ u := dvd_of_cop_right hcop_v hprod_uv
        left
        rw [hu, show 2 * r - 1 = (2 * r - 2) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
        exact Nat.mul_dvd_mul_left 2 hd_u
    have h2_mul : 2 * 2 ^ (2 * r - 1) = t * t := by
      rw [← hp2r_eq]
      have hsplit : 2 * r = (2 * r - 1) + 1 := by omega
      conv => rhs; rw [hsplit, Nat.pow_succ]
      rw [Nat.mul_comm]
    have hlb : t * t ≤ 2 * (A + 1) := by
      rw [← h2_mul]
      rcases hpow_pred with hd1 | hd2
      · have := Nat.le_of_dvd (by omega) hd1; omega
      · have := Nat.le_of_dvd (by omega) hd2; omega
    have h2B_ge : t ≤ 2 * B := hge_of_A A rfl hlb
    have h2B_eq : 2 * B = t := by omega
    have hB_odd : B % 2 = 1 := b_odd n
    have hr_ge2 : 2 ≤ r := by
      by_cases hr1 : r = 1
      · subst r; simp [t] at h2B_eq; omega
      · omega
    have h4_dvd_t : 4 ∣ t := by
      have : 2 ^ 2 ∣ 2 ^ r := Nat.pow_dvd_pow 2 hr_ge2
      simpa [t] using this
    rw [← h2B_eq] at h4_dvd_t
    obtain ⟨c, hc⟩ := h4_dvd_t
    omega
  · -- Case p odd (p >= 3): gcd(p, 2) = 1, so p^(2r) = t^2 | A - 1 or A + 1.
    -- Thus t^2 <= A + 1 <= 2*(A + 1), giving 2 * B >= t, and in fact B^2 >= t^2 - 1 > (t/2)^2!
    have hp_dvd : p ∣ (A - 1) * (A + 1) :=
      Nat.dvd_trans (dvd_pow_of_pos p (2 * r) (by omega)) hp2r_dvd
    have hp_not_2 : ¬ p ∣ 2 := fun h2 => by
      have := Nat.le_of_dvd (by decide) h2
      have := hp.1; omega
    have hpow_dvd : p ^ (2 * r) ∣ A - 1 ∨ p ^ (2 * r) ∣ A + 1 := by
      rcases prime_dvd_mul hp hp_dvd with h1 | h2
      · have hnd2 : ¬ p ∣ A + 1 := fun hd2 => hp_not_2 (by
          have := Nat.dvd_sub hd2 h1
          rwa [show (A + 1) - (A - 1) = 2 by omega] at this)
        exact Or.inl (dvd_of_cop_right (gcd_pow_eq_one hp hnd2) hp2r_dvd)
      · have hnd1 : ¬ p ∣ A - 1 := fun hd1 => hp_not_2 (by
          have := Nat.dvd_sub h2 hd1
          rwa [show (A + 1) - (A - 1) = 2 by omega] at this)
        exact Or.inr (dvd_of_cop_left (gcd_pow_eq_one hp hnd1) hp2r_dvd)
    have ht2_le_A1 : t * t ≤ A + 1 := by
      rw [← hp2r_eq]
      rcases hpow_dvd with hd1 | hd2
      · have := Nat.le_of_dvd (by omega) hd1; omega
      · have := Nat.le_of_dvd (by omega) hd2; omega
    -- A >= t^2 - 1 >= 8, so A^2 >= (t^2 - 1)^2 = t^4 - 2*t^2 + 1, so t^2 * B^2 >= t^4 - t^2 > t^4 / 4!
    have hB_gt : t < 2 * B := by
      have hA_lb : t * t - 1 ≤ A := by omega
      have h4B2_gt : t * t * (t * t) < t * t * (4 * (B * B)) := by
        have hmul4 : t * t * (4 * (B * B)) = 4 * (A * A) + 4 * (t * t - 1) := by
          calc
            t * t * (4 * (B * B)) = 4 * (t * t * (B * B)) := by rw [Nat.mul_left_comm]
            _ = 4 * (A * A + (t * t - 1)) := by rw [ht2_B2]
            _ = 4 * (A * A) + 4 * (t * t - 1) := by rw [Nat.mul_add]
        rw [hmul4]
        have hsq_lb : (t * t - 1) * (t * t - 1) ≤ A * A := Nat.mul_le_mul hA_lb hA_lb
        have hstrict : t * t * (t * t) < 4 * ((t * t - 1) * (t * t - 1)) + 4 * (t * t - 1) := by
          let u := t * t
          have hu4 : 4 ≤ u := Nat.mul_le_mul ht2 ht2
          obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ u)
          have hsub : u - 1 = w := by omega
          change u * u < 4 * ((u - 1) * (u - 1)) + 4 * (u - 1)
          rw [hsub, hw]
          simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]; omega
        exact Nat.lt_of_lt_of_le hstrict (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hsq_lb) _)
      have hlt4 : t * t < 4 * (B * B) :=
        Nat.lt_of_mul_lt_mul_left h4B2_gt
      by_cases hle : 2 * B ≤ t
      · have hsq : (2 * B) * (2 * B) ≤ t * t := Nat.mul_le_mul hle hle
        have hsqB : (2 * B) * (2 * B) = 4 * (B * B) := by
          calc (2 * B) * (2 * B) = (2 * 2) * (B * B) := by simp only [Nat.mul_assoc, Nat.mul_left_comm]
            _ = 4 * (B * B) := rfl
        omega
      · omega
    omega

#print axioms erdos686_prime_pow_square_k2_no_sol
#print axioms erdos686_prime_pow_square_k4_no_sol

end Erdos686PrimePowSquares
