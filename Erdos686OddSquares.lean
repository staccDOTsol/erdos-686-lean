/-
Erdos Problem #686 (second infinite k = 2 family: ODD squares):
Standalone zero-Mathlib Lean 4.37.1 proof.

While `Erdos686.lean` gives the even-square family `t = 4*n + 6` (`N = (4n+6)^2`,
`t == 2 mod 4`) and `Erdos686PrimePowSquares.lean` proves NO prime-power square
`(p^r)^2` has a solution at `k = 2` or `k = 4`, this file proves an explicit
infinite family of ODD squares at `k = 2`:

For ALL `n : Nat`, letting `u = 2*n + 3`, `t = 4*u^2 - 1` (`35, 99, 195, 323, ...`),
and `m = (u * (4*u^2 - 3) - 3) / 2`:
  `n + 2 <= m`  AND  `t * t * prod2 n = prod2 m`.

Algebraic identity:
  `4 * prod2 m + 1 = (2m + 3)^2 = u^2 * (4*u^2 - 3)^2`
  `4 * t^2 * prod2 n + 1 = (4*u^2 - 1)^2 * (u^2 - 1) + 1 = u^2 * (4*u^2 - 3)^2`.

Corollaries:
- `erdos686_odd_square_k2_infinite`: for every `M : Nat`, there exists an odd
  `t > M` and `n, m : Nat` with `n + 2 <= m` and `t * t * prod2 n = prod2 m`.
- `erdos686_witness_1225`: `35^2 * (1 * 2) = 49 * 50`.

Zero Mathlib, zero `Std` imports, zero `sorry`, zero `native_decide`,
standard axioms only.

Author: @staccoverflow
-/

import Init

namespace Erdos686OddSquares

/-- Product of 2 consecutive integers `(n + 1) * (n + 2)`. -/
def prod2 (n : Nat) : Nat := (n + 1) * (n + 2)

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

/-- Polynomial identity in `Nat`:
`((4*v - 1)^2) * (v - 1) + 1 = v * (4*v - 3)^2` for all `v >= 1`. -/
theorem odd_family_poly (v : Nat) (hv : 1 ≤ v) :
    (4 * v - 1) * (4 * v - 1) * (v - 1) + 1 = v * ((4 * v - 3) * (4 * v - 3)) := by
  obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le hv
  have hsub1 : v - 1 = w := by omega
  have h4v1 : 4 * v - 1 = 4 * w + 3 := by omega
  have h4v3 : 4 * v - 3 = 4 * w + 1 := by omega
  rw [hsub1, h4v1, h4v3, hw]
  -- Expand both sides as polynomials in `w`
  have hlhs : (4 * w + 3) * (4 * w + 3) = 16 * (w * w) + 24 * w + 9 := by
    calc
      (4 * w + 3) * (4 * w + 3)
          = (4 * w) * (4 * w) + (4 * w) * 3 + 3 * (4 * w) + 9 := by
            simp only [Nat.mul_add, Nat.add_mul]; omega
      _ = 16 * (w * w) + 24 * w + 9 := by
            have h16 : (4 * w) * (4 * w) = 16 * (w * w) := by
              calc (4 * w) * (4 * w) = (4 * 4) * (w * w) := by
                    simp only [Nat.mul_assoc, Nat.mul_left_comm]
                _ = 16 * (w * w) := rfl
            rw [h16]
            have h12a : (4 * w) * 3 = 12 * w := by
              rw [Nat.mul_comm (4 * w) 3, ← Nat.mul_assoc]
            have h12b : 3 * (4 * w) = 12 * w := by
              rw [← Nat.mul_assoc]
            rw [h12a, h12b]; omega
  have hrhs : (4 * w + 1) * (4 * w + 1) = 16 * (w * w) + 8 * w + 1 := by
    calc
      (4 * w + 1) * (4 * w + 1)
          = (4 * w) * (4 * w) + 4 * w + 4 * w + 1 := by
            simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]; omega
      _ = 16 * (w * w) + 8 * w + 1 := by
            have h16 : (4 * w) * (4 * w) = 16 * (w * w) := by
              calc (4 * w) * (4 * w) = (4 * 4) * (w * w) := by
                    simp only [Nat.mul_assoc, Nat.mul_left_comm]
                _ = 16 * (w * w) := rfl
            rw [h16]; omega
  rw [hlhs, hrhs]
  have h16w : 16 * (w * w) * w = 16 * (w * (w * w)) := by
    rw [Nat.mul_assoc, Nat.mul_assoc]
  have h24w : 24 * w * w = 24 * (w * w) := by rw [Nat.mul_assoc]
  have h8w : w * (8 * w) = 8 * (w * w) := by rw [Nat.mul_left_comm]
  have h16w' : w * (16 * (w * w)) = 16 * (w * (w * w)) := by rw [Nat.mul_left_comm]
  calc
    (16 * (w * w) + 24 * w + 9) * w + 1
        = 16 * (w * w) * w + 24 * w * w + 9 * w + 1 := by
          simp only [Nat.add_mul]
    _ = 16 * (w * (w * w)) + 24 * (w * w) + 9 * w + 1 := by rw [h16w, h24w]
    _ = (16 * (w * w) + 8 * w + 1) + (16 * (w * (w * w)) + 8 * (w * w) + w) := by omega
    _ = (16 * (w * w) + 8 * w + 1) + (w * (16 * (w * w)) + w * (8 * w) + w) := by
          rw [h16w', h8w]
    _ = (1 + w) * (16 * (w * w) + 8 * w + 1) := by
          simp only [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]; omega

/-- Theorem 1: Infinite odd-square family at `k = 2`:
for ALL `n : Nat`, letting `u = 2*n + 3`, `t = 4*u^2 - 1` (odd!),
and `m = (u * (4*u^2 - 3) - 3) / 2`, we have `n + 2 <= m` and
`t * t * prod2 n = prod2 m`. -/
theorem erdos686_odd_square_k2_family (n : Nat) :
    let u := 2 * n + 3
    let t := 4 * (u * u) - 1
    let m := (u * (4 * (u * u) - 3) - 3) / 2
    t % 2 = 1 ∧ n + 2 ≤ m ∧ t * t * prod2 n = prod2 m := by
  dsimp only
  let u := 2 * n + 3
  let v := u * u
  let t := 4 * v - 1
  let m := (u * (4 * v - 3) - 3) / 2
  have hu3 : 3 ≤ u := by dsimp [u]; omega
  have hv9 : 9 ≤ v := Nat.mul_le_mul hu3 hu3
  have ht_odd : t % 2 = 1 := by dsimp [t]; omega
  have hu_odd : u % 2 = 1 := by dsimp [u]; omega
  have h4v3_odd : (4 * v - 3) % 2 = 1 := by omega
  have hprod_odd : (u * (4 * v - 3)) % 2 = 1 := by
    rw [Nat.mul_mod, hu_odd, h4v3_odd]
  have hprod_ge : 3 * 33 ≤ u * (4 * v - 3) :=
    Nat.mul_le_mul hu3 (by omega)
  have h2m3 : 2 * m + 3 = u * (4 * v - 3) := by
    dsimp [m]; omega
  have hm_ge : n + 2 ≤ m := by
    have h1 : 2 * u ≤ u * (4 * v - 3) := by
      calc 2 * u = u * 2 := Nat.mul_comm 2 u
        _ ≤ u * (4 * v - 3) := Nat.mul_le_mul_left u (by omega)
    dsimp [u] at h1
    rw [← h2m3] at h1
    omega
  refine ⟨ht_odd, hm_ge, ?_⟩
  have h4n : 4 * prod2 n = v - 1 := by
    have := four_prod2_add_one n
    dsimp [v, u]; omega
  have h4m : 4 * prod2 m + 1 = v * ((4 * v - 3) * (4 * v - 3)) := by
    have := four_prod2_add_one m
    rw [this, h2m3]
    dsimp [v]
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  have h4eq : 4 * (t * t * prod2 n) + 1 = 4 * prod2 m + 1 := by
    calc
      4 * (t * t * prod2 n) + 1
          = t * t * (4 * prod2 n) + 1 := by rw [Nat.mul_left_comm]
      _ = t * t * (v - 1) + 1 := by rw [h4n]
      _ = v * ((4 * v - 3) * (4 * v - 3)) := odd_family_poly v (by omega)
      _ = 4 * prod2 m + 1 := h4m.symm
  have h4cancel : 4 * (t * t * prod2 n) = 4 * prod2 m := by omega
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) h4cancel

/-- Corollary: for every `M : Nat`, there exists an odd `t > M` and `n, m`
with `n + 2 <= m` and `t * t * prod2 n = prod2 m`. -/
theorem erdos686_odd_square_k2_infinite (M : Nat) :
    ∃ t n m : Nat, M < t ∧ t % 2 = 1 ∧ n + 2 ≤ m ∧ t * t * prod2 n = prod2 m := by
  let n := M
  let u := 2 * n + 3
  let t := 4 * (u * u) - 1
  let m := (u * (4 * (u * u) - 3) - 3) / 2
  have h := erdos686_odd_square_k2_family n
  have hM_lt : M < t := by
    have h1 : u ≤ u * u := Nat.le_mul_self u
    dsimp [t, u, n] at h1 ⊢
    omega
  exact ⟨t, n, m, hM_lt, h.1, h.2.1, h.2.2⟩

/-- Explicit smallest odd-square witness at `k = 2`: `35^2 * (1 * 2) = 49 * 50`. -/
theorem erdos686_witness_1225 : 35 * 35 * prod2 0 = prod2 48 := by decide

#print axioms erdos686_odd_square_k2_family
#print axioms erdos686_odd_square_k2_infinite
#print axioms erdos686_witness_1225

end Erdos686OddSquares
