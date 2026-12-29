/-
Erdos Problem #686 (general-k lower bounds and prime-gap obstruction for
adjacent blocks m = n + k):
Standalone zero-Mathlib Lean 4.37.1 proof.

Main theorems (zero Mathlib, zero `Std` imports, zero `sorry`, zero `native_decide`):
1. `erdos686_general_lower_bound`:
   For ALL `N, k, n, m : Nat`, if `n + k <= m` and `N * prod k n = prod k m`,
   then `(n + 2 * k) ^ k <= N * (n + k) ^ k`.

2. `erdos686_four_no_sol_n_le_k`:
   For ALL `k >= 4`, ALL `n <= k`, ALL `m >= n + k`:
     `4 * prod k n != prod k m`.

3. `erdos686_four_no_sol_n0`:
   For ALL `k >= 2`, ALL `m >= k`:
     `4 * prod k 0 != prod k m`.

4. `erdos686_no_adj_prime_in_interval`:
   For ALL `N, k, n : Nat`, if `N * prod k n = prod k (n + k)`, then for every
   prime `p` with `n + k < p <= n + 2 * k`, we must have `p | N`.
   (Corollary `erdos686_pow2_no_adj_odd_prime`: for `N = 2^a`, the interval
   `(n + k, n + 2 * k]` contains NO odd prime!)

Author: @staccoverflow
-/

import Init

namespace Erdos686GeneralBounds

/-- Primality predicate (standalone, zero Mathlib). -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Product of `k` consecutive integers `(n + 1) * (n + 2) * ... * (n + k)`. -/
def prod : Nat → Nat → Nat
  | 0, _ => 1
  | k + 1, n => prod k n * (n + k + 1)

theorem prod_pos (k n : Nat) : 0 < prod k n := by
  induction k with
  | zero => exact Nat.one_pos
  | succ k ih =>
      simp only [prod]
      exact Nat.mul_pos ih (by omega)

theorem prod_mono_right {k n m : Nat} (hnm : n ≤ m) : prod k n ≤ prod k m := by
  induction k with
  | zero => exact Nat.le_refl 1
  | succ k ih =>
      simp only [prod]
      exact Nat.mul_le_mul ih (by omega)

/-- For every `i` with `1 <= i <= k`, `(n + 2*k) * (n + i) <= (n + k) * (n + k + i)`. -/
theorem factor_ratio_lower {n k i : Nat} (hik : i ≤ k) :
    (n + 2 * k) * (n + i) ≤ (n + k) * (n + k + i) := by
  have hl : (n + 2 * k) * (n + i) = n * n + 2 * k * n + n * i + 2 * k * i := by
    simp only [Nat.mul_add, Nat.add_mul]
    omega
  have hr : (n + k) * (n + k + i) = n * n + 2 * k * n + n * i + k * i + k * k := by
    simp only [Nat.mul_add, Nat.add_mul]
    rw [show 2 * k * n = k * n + k * n by rw [Nat.mul_assoc, Nat.two_mul]]
    rw [show n * k = k * n by rw [Nat.mul_comm]]
    omega
  have hki : k * i ≤ k * k := Nat.mul_le_mul_left k hik
  rw [hl, hr, show 2 * k * i = k * i + k * i by rw [Nat.mul_assoc, Nat.two_mul]]
  omega

/-- General product ratio lower bound: `(n + 2*k)^r * prod r n <= (n + k)^r * prod r (n + k)`
for all `r <= k`. -/
theorem prod_ratio_lower (n k r : Nat) (hrk : r ≤ k) :
    (n + 2 * k) ^ r * prod r n ≤ (n + k) ^ r * prod r (n + k) := by
  induction r with
  | zero => simp [prod]
  | succ r ih =>
      have ih' := ih (by omega)
      have hf := factor_ratio_lower (n := n) (k := k) (i := r + 1) hrk
      simp only [Nat.pow_succ, prod]
      calc
        ((n + 2 * k) ^ r * (n + 2 * k)) * (prod r n * (n + r + 1))
            = ((n + 2 * k) ^ r * prod r n) * ((n + 2 * k) * (n + (r + 1))) := by
              rw [Nat.add_assoc n r 1]; simp only [Nat.mul_assoc, Nat.mul_left_comm]
        _ ≤ ((n + k) ^ r * prod r (n + k)) * ((n + k) * (n + k + (r + 1))) :=
              Nat.mul_le_mul ih' hf
        _ = ((n + k) ^ r * (n + k)) * (prod r (n + k) * (n + k + r + 1)) := by
              rw [← Nat.add_assoc (n + k) r 1]; simp only [Nat.mul_assoc, Nat.mul_left_comm]

/-- Theorem 1: Universal lower bound on `n` for ANY Erdos #686 solution
`N * prod k n = prod k m` with `m >= n + k`. -/
theorem erdos686_general_lower_bound {N k n m : Nat}
    (hm : n + k ≤ m) (heq : N * prod k n = prod k m) :
    (n + 2 * k) ^ k ≤ N * (n + k) ^ k := by
  have h1 := prod_ratio_lower n k k (Nat.le_refl k)
  have h2 : prod k (n + k) ≤ prod k m := prod_mono_right hm
  have h3 : (n + 2 * k) ^ k * prod k n ≤ (N * (n + k) ^ k) * prod k n := by
    calc
      (n + 2 * k) ^ k * prod k n ≤ (n + k) ^ k * prod k (n + k) := h1
      _ ≤ (n + k) ^ k * prod k m := Nat.mul_le_mul_left _ h2
      _ = (n + k) ^ k * (N * prod k n) := by rw [heq]
      _ = (N * (n + k) ^ k) * prod k n := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  exact Nat.le_of_mul_le_mul_right h3 (prod_pos k n)

/-- Helper: `4 * 2^k < 3^k` for all `k >= 4`. -/
theorem four_mul_pow2_lt_pow3 {k : Nat} (hk : 4 ≤ k) :
    4 * 2 ^ k < 3 ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
      by_cases hk4 : k = 3
      · subst k; decide
      · have ih' := ih (by omega)
        rw [Nat.pow_succ, Nat.pow_succ]
        omega

/-- Theorem 2: For ALL `k >= 4`, ALL `n <= k`, ALL `m >= n + k`:
`4 * prod k n != prod k m`. -/
theorem erdos686_four_no_sol_n_le_k {k n m : Nat}
    (hk : 4 ≤ k) (hnk : n ≤ k) (hm : n + k ≤ m) :
    4 * prod k n ≠ prod k m := by
  intro heq
  have hlb := erdos686_general_lower_bound hm heq
  -- Since n <= k, 3 * (n + k) <= 2 * (n + 2 * k), so 3^k * (n+k)^k <= 2^k * (n+2*k)^k
  have h32 : 3 * (n + k) ≤ 2 * (n + 2 * k) := by omega
  have hpow : 3 ^ k * (n + k) ^ k ≤ 2 ^ k * (n + 2 * k) ^ k := by
    have hmul : (3 * (n + k)) ^ k ≤ (2 * (n + 2 * k)) ^ k := Nat.pow_le_pow_left h32 k
    rwa [Nat.mul_pow, Nat.mul_pow] at hmul
  have hpos : 0 < (n + k) ^ k := Nat.pow_pos (by omega : 0 < n + k)
  have hcontra : 3 ^ k * (n + k) ^ k ≤ (4 * 2 ^ k) * (n + k) ^ k := by
    calc
      3 ^ k * (n + k) ^ k ≤ 2 ^ k * (n + 2 * k) ^ k := hpow
      _ ≤ 2 ^ k * (4 * (n + k) ^ k) := Nat.mul_le_mul_left _ hlb
      _ = (4 * 2 ^ k) * (n + k) ^ k := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm]
  have hle := Nat.le_of_mul_le_mul_right hcontra hpos
  have hlt := four_mul_pow2_lt_pow3 hk
  omega

/-- Theorem 3: For ALL `k >= 2`, ALL `m >= k`: `4 * prod k 0 != prod k m`. -/
theorem erdos686_four_no_sol_n0 {k m : Nat} (hk : 2 ≤ k) (hm : k ≤ m) :
    4 * prod k 0 ≠ prod k m := by
  intro heq
  by_cases hk4 : 4 ≤ k
  · exact erdos686_four_no_sol_n_le_k hk4 (by omega) (by omega) heq
  · have hcases : k = 2 ∨ k = 3 := by omega
    rcases hcases with rfl | rfl
    · have hm2 : prod 2 2 ≤ prod 2 m := prod_mono_right hm
      have h8 : prod 2 0 = 2 := by decide
      have h12 : prod 2 2 = 12 := by decide
      omega
    · have hm3 : prod 3 3 ≤ prod 3 m := prod_mono_right hm
      have h6 : prod 3 0 = 6 := by decide
      have h120 : prod 3 3 = 120 := by decide
      omega

theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (hd : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · have hcop : Nat.gcd p a = 1 := by
      rcases hp.2 (Nat.gcd p a) (Nat.gcd_dvd_left p a) with h1 | heq
      · exact h1
      · exfalso; apply ha; rw [← heq]; exact Nat.gcd_dvd_right p a
    exact Or.inr (Nat.Coprime.dvd_of_dvd_mul_left hcop hd)

/-- If `d` lies in `(n, n + k]`, then `d | prod k n`. -/
theorem dvd_prod_of_mem {k n d : Nat} (hlo : n < d) (hhi : d ≤ n + k) :
    d ∣ prod k n := by
  induction k with
  | zero => omega
  | succ k ih =>
      simp only [prod]
      by_cases heq : d = n + k + 1
      · subst d; exact Nat.dvd_mul_left _ _
      · exact Nat.dvd_mul_right_of_dvd (ih (by omega)) _

/-- If `p` is prime and `p > n + k`, then `not (p | prod k n)`. -/
theorem prime_not_dvd_prod_of_gt {k n p : Nat} (hp : IsPrime p) (hgt : n + k < p) :
    ¬ p ∣ prod k n := by
  induction k with
  | zero =>
      simp only [prod]
      intro hd
      have := Nat.le_of_dvd Nat.one_pos hd
      have := hp.1; omega
  | succ k ih =>
      simp only [prod]
      intro hd
      rcases prime_dvd_mul hp hd with h1 | h2
      · exact ih (by omega) h1
      · have := Nat.le_of_dvd (by omega) h2
        omega

/-- Theorem 4: For ALL `N, k, n : Nat`, if `N * prod k n = prod k (n + k)`,
then every prime `p` in `(n + k, n + 2 * k]` must divide `N`. -/
theorem erdos686_no_adj_prime_in_interval {N k n p : Nat}
    (hp : IsPrime p) (hlo : n + k < p) (hhi : p ≤ n + 2 * k)
    (heq : N * prod k n = prod k (n + k)) :
    p ∣ N := by
  have hp_rhs : p ∣ prod k (n + k) := dvd_prod_of_mem hlo (by omega)
  rw [← heq] at hp_rhs
  rcases prime_dvd_mul hp hp_rhs with hN | hprod
  · exact hN
  · exact False.elim (prime_not_dvd_prod_of_gt hp hlo hprod)

/-- Corollary: for `N = 2^a`, an adjacent-block solution `2^a * prod k n = prod k (n + k)`
implies the interval `(n + k, n + 2 * k]` contains NO odd prime. -/
theorem erdos686_pow2_no_adj_odd_prime {a k n p : Nat}
    (hp : IsPrime p) (hp3 : 3 ≤ p) (hlo : n + k < p) (hhi : p ≤ n + 2 * k) :
    2 ^ a * prod k n ≠ prod k (n + k) := by
  intro heq
  have hp_pow : p ∣ 2 ^ a := erdos686_no_adj_prime_in_interval hp hlo hhi heq
  have hnot : ∀ e : Nat, ¬ p ∣ 2 ^ e := by
    intro e
    induction e with
    | zero =>
        simp only [Nat.pow_zero]
        intro hd
        have := Nat.le_of_dvd Nat.one_pos hd
        omega
    | succ e ih =>
        rw [Nat.pow_succ]
        intro hd
        rcases prime_dvd_mul hp hd with h1 | h2
        · exact ih h1
        · have := Nat.le_of_dvd (by decide) h2
          omega
  exact hnot a hp_pow

#print axioms erdos686_general_lower_bound
#print axioms erdos686_four_no_sol_n_le_k
#print axioms erdos686_four_no_sol_n0
#print axioms erdos686_no_adj_prime_in_interval
#print axioms erdos686_pow2_no_adj_odd_prime

end Erdos686GeneralBounds
