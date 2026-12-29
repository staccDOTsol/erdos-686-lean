/-
Erdos Problem #686 (exact square bounds, sharp k = 2 infinite family, and k = 4
non-existence for all squares N = t^2 with 2 <= t <= 9):
Standalone zero-Mathlib Lean 4.37.1 proof.

Context:
Erdos Problem #686 (`google-deepmind/formal-conjectures`, `Erdos686.lean`) asks
whether every integer N >= 2 can be written as
  N = (prod_{i=1..k} (m + i)) / (prod_{i=1..k} (n + i))
for some k >= 2 and m >= n + k. Non-squares are solved at k = 2 via Pell's
equation; squares remain open (specifically N = 4 and N = 25 are open in FC).

Main theorems (zero Mathlib, zero `Std` imports, zero `sorry`, zero `native_decide`):
1. `erdos686_square_k2_bound`:
   For ALL `t >= 2, n >= 0, m >= n + 2`, if `t^2 * prod2 n = prod2 m`,
   then `2 * (2 * n + 3) <= t`.
2. `erdos686_square_k2_no_sol_le5`:
   NO `k = 2` solution exists for any square `t^2` with `2 <= t <= 5`
   (`N = 4, 9, 16, 25`). (Sharp: `t = 6` has `n = 0, m = 7`.)
3. `erdos686_square_k2_family`:
   For ALL `n : Nat`, the square `(4 * n + 6)^2` IS achieved at `k = 2` with
   `m = (2 * n + 3)^2 - 2 >= n + 2`.
4. `erdos686_square_k4_bound`:
   For ALL `t >= 2, n >= 0, m >= n + 4`, if `t^2 * prod4 n = prod4 m`,
   then `2 * (n^2 + 5 * n + 5) <= t`.
5. `erdos686_square_k4_no_sol_le9`:
   NO `k = 4` solution exists for any square `t^2` with `2 <= t <= 9`
   (`N = 4, 9, 16, 25, 36, 49, 64, 81`).
6. Corollaries: `erdos686_four_k4_no_sol`, `erdos686_twentyfive_k2_no_sol`,
   `erdos686_twentyfive_k4_no_sol`.

Author: @staccoverflow
-/

import Init

namespace Erdos686Squares

/-- Product of 2 consecutive integers `(n + 1) * (n + 2)`. -/
def prod2 (n : Nat) : Nat := (n + 1) * (n + 2)

/-- Product of 4 consecutive integers `(n + 1) * (n + 2) * (n + 3) * (n + 4)`. -/
def prod4 (n : Nat) : Nat := (n + 1) * (n + 2) * (n + 3) * (n + 4)

/-- Completing the square for `prod2`: `4 * prod2 n + 1 = (2 * n + 3)^2`. -/
theorem four_prod2_add_one (n : Nat) :
    4 * prod2 n + 1 = (2 * n + 3) * (2 * n + 3) := by
  dsimp [prod2]
  calc
    4 * ((n + 1) * (n + 2)) + 1
        = 4 * (n * n + 3 * n + 2) + 1 := by
          simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul]
          omega
    _ = 4 * (n * n) + 12 * n + 9 := by
          simp only [Nat.mul_add]
          omega
    _ = (2 * n + 3) * (2 * n + 3) := by
          simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm]
          rw [show 2 * (2 * n) = 4 * n by rw [← Nat.mul_assoc]]
          simp only [Nat.mul_left_comm n 4 n]
          omega

/-- Completing the square for `prod4`: `prod4 n + 1 = (n^2 + 5*n + 5)^2`. -/
theorem prod4_add_one (n : Nat) :
    prod4 n + 1 = (n * n + 5 * n + 5) * (n * n + 5 * n + 5) := by
  dsimp [prod4]
  have h14 : (n + 1) * (n + 4) = n * n + 5 * n + 4 := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul]
    omega
  have h23 : (n + 2) * (n + 3) = n * n + 5 * n + 6 := by
    simp only [Nat.mul_add, Nat.add_mul]
    omega
  have hrearr : (n + 1) * (n + 2) * (n + 3) * (n + 4)
      = ((n + 1) * (n + 4)) * ((n + 2) * (n + 3)) := by
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  rw [hrearr, h14, h23]
  let B := n * n + 5 * n + 4
  change B * (B + 2) + 1 = (B + 1) * (B + 1)
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
  omega

/-- Generic difference-of-squares bound: if `x^2 - y^2 = t^2 - 1` with `t >= 2`,
then `2 * x <= t^2`. -/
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
              simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm y d]
              omega
    omega
  have hxy_ge1 : 1 ≤ x - y := by omega
  have hxy_le : x + y ≤ t * t - 1 := by
    calc x + y = 1 * (x + y) := by rw [Nat.one_mul]
      _ ≤ (x - y) * (x + y) := Nat.mul_le_mul_right (x + y) hxy_ge1
      _ = t * t - 1 := hsum_dvd
  have h2x : 2 * x = (x - y) + (x + y) := by omega
  -- Actually (x - y) + (x + y) <= 1 + (t^2 - 1) = t^2 because for a*b = c with 1 <= a <= b, a + b <= 1 + c!
  have hab : (x - y) + (x + y) ≤ 1 + (x - y) * (x + y) := by
    have h1 : 1 ≤ x - y := hxy_ge1
    have h2 : 1 ≤ x + y := by omega
    have hprod : (x - y - 1) * (x + y - 1) ≥ 0 := Nat.zero_le _
    have hexp : (x - y) * (x + y) + 1
        = (x - y) + (x + y) + (x - y - 1) * (x + y - 1) := by
      obtain ⟨a', ha'⟩ := Nat.exists_eq_add_of_le h1
      obtain ⟨b', hb'⟩ := Nat.exists_eq_add_of_le h2
      have ha_sub : x - y - 1 = a' := by omega
      have hb_sub : x + y - 1 = b' := by omega
      rw [ha_sub, hb_sub, ha', hb']
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
      omega
    omega
  rw [h2x, hsum_dvd] at *
  have ht4 : 4 ≤ t * t := Nat.mul_le_mul ht ht
  omega

/-- Theorem 1: Sharp bound for ANY `k = 2` square solution `t^2 * prod2 n = prod2 m`. -/
theorem erdos686_square_k2_bound {t n m : Nat} (ht : 2 ≤ t)
    (heq : t * t * prod2 n = prod2 m) :
    2 * (2 * n + 3) ≤ t := by
  let x := t * (2 * n + 3)
  let y := 2 * m + 3
  have hsq : x * x = y * y + (t * t - 1) := by
    have hn := four_prod2_add_one n
    have hm := four_prod2_add_one m
    have hx_eq : x * x = t * t * (4 * prod2 n + 1) := by
      rw [hn]
      dsimp [x]
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    have hy_eq : y * y = 4 * prod2 m + 1 := hm.symm
    have h4 : t * t * (4 * prod2 n) = 4 * prod2 m := by
      rw [← heq]
      simp only [Nat.mul_assoc, Nat.mul_left_comm]
    have hsplit : t * t * (4 * prod2 n + 1) = t * t * (4 * prod2 n) + t * t := by
      rw [Nat.mul_add, Nat.mul_one]
    have ht4 : 4 ≤ t * t := Nat.mul_le_mul ht ht
    rw [hx_eq, hsplit, h4, hy_eq]
    omega
  have h2x : 2 * x ≤ t * t := diff_sq_bound ht hsq
  have hmul : t * (2 * (2 * n + 3)) ≤ t * t := by
    dsimp [x] at h2x
    calc
      t * (2 * (2 * n + 3)) = 2 * (t * (2 * n + 3)) := by rw [Nat.mul_left_comm]
      _ ≤ t * t := h2x
  exact Nat.le_of_mul_le_mul_left hmul (by omega : 0 < t)

/-- Theorem 2: NO `k = 2` solution exists for any square `t^2` with `2 <= t <= 5`. -/
theorem erdos686_square_k2_no_sol_le5 {t : Nat} (ht2 : 2 ≤ t) (ht5 : t ≤ 5) :
    ¬ ∃ n m : Nat, n + 2 ≤ m ∧ t * t * prod2 n = prod2 m := by
  rintro ⟨n, m, _, heq⟩
  have hb := erdos686_square_k2_bound ht2 heq
  omega

/-- Theorem 3: Sharp infinite family at `k = 2`: for ALL `n : Nat`,
`N = (4 * n + 6)^2` is achieved with `m = (2 * n + 3)^2 - 2 >= n + 2`. -/
theorem erdos686_square_k2_family (n : Nat) :
    let t := 4 * n + 6
    let m := (2 * n + 3) * (2 * n + 3) - 2
    n + 2 ≤ m ∧ t * t * prod2 n = prod2 m := by
  dsimp only
  have hm_ge : n + 2 ≤ (2 * n + 3) * (2 * n + 3) - 2 := by
    have hsq := four_prod2_add_one n
    have hlb : 4 * (n + 2) ≤ (2 * n + 3) * (2 * n + 3) := by
      have h1 : 4 * n + 9 ≤ (2 * n + 3) * (2 * n + 3) := by
        rw [← hsq]; dsimp [prod2]
        have : n * n + 3 * n + 2 = (n + 1) * (n + 2) := by
          simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul]; omega
        rw [← this]; simp only [Nat.mul_add]; omega
      omega
    omega
  refine ⟨hm_ge, ?_⟩
  let u := 2 * n + 3
  have hu3 : 3 ≤ u := by dsimp [u]; omega
  have hu9 : 9 ≤ u * u := Nat.mul_le_mul hu3 hu3
  have h1 : u * u - 2 + 1 = u * u - 1 := by omega
  have h2 : u * u - 2 + 2 = u * u := by omega
  have h4n : 4 * prod2 n = u * u - 1 := by
    have := four_prod2_add_one n
    dsimp [u]; omega
  calc
    (4 * n + 6) * (4 * n + 6) * prod2 n
        = (2 * u) * (2 * u) * prod2 n := by
          have : 4 * n + 6 = 2 * u := by dsimp [u]; omega
          rw [this]
    _ = (4 * prod2 n) * (u * u) := by
          have : (2 * u) * (2 * u) = 4 * (u * u) := by
            calc
              (2 * u) * (2 * u) = (2 * 2) * (u * u) := by
                simp only [Nat.mul_assoc, Nat.mul_left_comm]
              _ = 4 * (u * u) := rfl
          rw [this]
          simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    _ = (u * u - 1) * (u * u) := by rw [h4n]
    _ = prod2 (u * u - 2) := by
          dsimp [prod2]; rw [h1, h2]

/-- Theorem 4: Sharp bound for ANY `k = 4` square solution `t^2 * prod4 n = prod4 m`. -/
theorem erdos686_square_k4_bound {t n m : Nat} (ht : 2 ≤ t)
    (heq : t * t * prod4 n = prod4 m) :
    2 * (n * n + 5 * n + 5) ≤ t := by
  let B := n * n + 5 * n + 5
  let A := m * m + 5 * m + 5
  let x := t * B
  have hsq : x * x = A * A + (t * t - 1) := by
    have hn := prod4_add_one n
    have hm := prod4_add_one m
    have hx_eq : x * x = t * t * (prod4 n + 1) := by
      rw [hn]
      dsimp [x, B]
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    have hsplit : t * t * (prod4 n + 1) = t * t * prod4 n + t * t := by
      rw [Nat.mul_add, Nat.mul_one]
    have ht4 : 4 ≤ t * t := Nat.mul_le_mul ht ht
    rw [hx_eq, hsplit, heq, ← hm]
    omega
  have h2x : 2 * x ≤ t * t := diff_sq_bound ht hsq
  have hmul : t * (2 * B) ≤ t * t := by
    dsimp [x] at h2x
    calc
      t * (2 * B) = 2 * (t * B) := by rw [Nat.mul_left_comm]
      _ ≤ t * t := h2x
  exact Nat.le_of_mul_le_mul_left hmul (by omega : 0 < t)

/-- Theorem 5: NO `k = 4` solution exists for any square `t^2` with `2 <= t <= 9`
(`N = 4, 9, 16, 25, 36, 49, 64, 81`). -/
theorem erdos686_square_k4_no_sol_le9 {t : Nat} (ht2 : 2 ≤ t) (ht9 : t ≤ 9) :
    ¬ ∃ n m : Nat, n + 4 ≤ m ∧ t * t * prod4 n = prod4 m := by
  rintro ⟨n, m, _, heq⟩
  have hb := erdos686_square_k4_bound ht2 heq
  omega

/-- Corollary: `N = 4` has NO `k = 4` solution. -/
theorem erdos686_four_k4_no_sol :
    ¬ ∃ n m : Nat, n + 4 ≤ m ∧ 4 * prod4 n = prod4 m :=
  erdos686_square_k4_no_sol_le9 (t := 2) (by decide) (by decide)

/-- Corollary: `N = 25` has NO `k = 2` solution. -/
theorem erdos686_twentyfive_k2_no_sol :
    ¬ ∃ n m : Nat, n + 2 ≤ m ∧ 25 * prod2 n = prod2 m :=
  erdos686_square_k2_no_sol_le5 (t := 5) (by decide) (by decide)

/-- Corollary: `N = 25` has NO `k = 4` solution. -/
theorem erdos686_twentyfive_k4_no_sol :
    ¬ ∃ n m : Nat, n + 4 ≤ m ∧ 25 * prod4 n = prod4 m :=
  erdos686_square_k4_no_sol_le9 (t := 5) (by decide) (by decide)

#print axioms erdos686_square_k2_bound
#print axioms erdos686_square_k2_no_sol_le5
#print axioms erdos686_square_k2_family
#print axioms erdos686_square_k4_bound
#print axioms erdos686_square_k4_no_sol_le9
#print axioms erdos686_four_k4_no_sol
#print axioms erdos686_twentyfive_k2_no_sol
#print axioms erdos686_twentyfive_k4_no_sol

end Erdos686Squares
