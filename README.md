> **Support independent research (one-time or monthly):** [Sponsor on GitHub Sponsors](https://github.com/sponsors/staccDOTsol)

# erdos-686-lean

Standalone zero-Mathlib Lean 4.37.1 formalizations for Erdos Problem #686 (representing integers as ratios of equal-length blocks of consecutive integers).

Author: Jarett Dunn (`@staccoverflow`).

## Context and Exact Scope

Erdos Problem #686 asks whether every integer `N >= 2` can be written as

```text
N = (prod_{i=1}^k (m + i)) / (prod_{i=1}^k (n + i))
```

for some `k >= 2` and `m >= n + k`. The full problem (in particular for squares such as `N = 4` and `N = 25`) remains open.

This repository proves unconditional results for squares `N = a^2` at `k = 2` (and explicit witnesses at `k = 3`), with zero Mathlib, zero `Std` imports, zero `sorry`, zero `native_decide`, and standard axioms only:

- `Erdos686.lean`:
  - `erdos686_k2_no_prime_pow_sq`: for all primes `p >= 2`, all `r >= 1`, and all `n, m : Nat`, `p^(2*r) * ((n + 1) * (n + 2)) != (m + 1) * (m + 2)` (eliminates all prime-power squares `4, 9, 16, 25, 49, 64, 81, 121, 169, 256, ...` at `k = 2`).
  - `erdos686_k2_no_four_pow`: corollary for all `4^r` (`r >= 1`).
  - `erdos686_k2_four_t_add_two`: explicit infinite positive family at `k = 2`: for all `t >= 1`, `N = (4*t + 2)^2` is achieved with `n = t - 1` and `m = 4*t^2 + 4*t - 1 >= n + 2`.
  - `erdos686_witness_9`, `erdos686_witness_16`, `erdos686_witness_36`, `erdos686_witness_100`: exact constructive witnesses for `9` (`k = 3`), `16` (`k = 3`), `36` (`k = 2`), and `100` (`k = 2`).

- `Erdos686Squares.lean`:
  - `erdos686_square_k2_bound`: for all `t >= 2`, `t^2 * prod2 n = prod2 m` implies `2 * (2*n + 3) <= t`.
  - `erdos686_square_k2_no_sol_le5`: no `k = 2` solution for any square `t^2` with `2 <= t <= 5` (`N = 4, 9, 16, 25`).
  - `erdos686_square_k2_family`: sharp infinite family `(4*n + 6)^2` at `k = 2` (`m = (2*n + 3)^2 - 2 >= n + 2`).
  - `erdos686_square_k4_bound`: for all `t >= 2`, `t^2 * prod4 n = prod4 m` implies `2 * (n^2 + 5*n + 5) <= t` (via `prod4 n + 1 = (n^2 + 5*n + 5)^2`).
  - `erdos686_square_k4_no_sol_le9`: no `k = 4` solution for any square `t^2` with `2 <= t <= 9` (`N = 4, 9, 16, 25, 36, 49, 64, 81`).
  - Corollaries: `erdos686_four_k4_no_sol`, `erdos686_twentyfive_k2_no_sol`, `erdos686_twentyfive_k4_no_sol`.
- `Erdos686PrimePowSquares.lean`:
  - `erdos686_prime_pow_square_k2_no_sol`: independent proof that no prime-power square `(p^r)^2` (`p` prime, `r >= 1`) has a `k = 2` solution.
  - `erdos686_prime_pow_square_k4_no_sol`: unconditional proof that no prime-power square `(p^r)^2` (`p` prime, `r >= 1`) has a `k = 4` solution (`4, 9, 16, 25, 49, 64, 81, 121, 169, 256, ...`).
- `Erdos686OddSquares.lean`:
  - `erdos686_odd_square_k2_family`: infinite odd-square family at `k = 2`: for all `n : Nat`, `u = 2*n + 3`, `t = 4*u^2 - 1` (`35, 99, 195, 323, ...`, always odd), `m = (u*(4*u^2 - 3) - 3) / 2 >= n + 2`, `t^2 * prod2 n = prod2 m`.
  - `erdos686_odd_square_k2_infinite`: for every `M`, there exists odd `t > M` and `n, m` with `n + 2 <= m` and `t^2 * prod2 n = prod2 m`.
  - `erdos686_witness_1225`: `35^2 * (1 * 2) = 49 * 50`.
- `Erdos686GeneralBounds.lean`:
  - `erdos686_general_lower_bound`: for all `N, k, n, m`, `n + k <= m /\ N * prod k n = prod k m` implies `(n + 2 * k)^k <= N * (n + k)^k`.
  - `erdos686_four_no_sol_n_le_k`: for all `k >= 4`, `n <= k`, `m >= n + k`: `4 * prod k n != prod k m`.
  - `erdos686_four_no_sol_n0`: for all `k >= 2`, `m >= k`: `4 * prod k 0 != prod k m`.
  - `erdos686_no_adj_prime_in_interval`: for all `N, k, n`, `N * prod k n = prod k (n + k)` implies every prime `p in (n + k, n + 2 * k]` divides `N`.
  - `erdos686_pow2_no_adj_odd_prime`: corollary for `N = 2^a` (no odd prime in `(n + k, n + 2 * k]`).

## Proof Outline

Setting `a = p^r`, `A = a * (2n + 3)`, and `B = 2m + 3`, the equation `a^2 * (n + 1)(n + 2) = (m + 1)(m + 2)` becomes `A^2 - B^2 = a^2 - 1`. Letting `u = A - B` and `v = A + B`, we have `u * v = a^2 - 1`, `1 <= u < a`, and `u + v = 2 * a * (2n + 3)`. Elementary coprimality (separating odd primes `p >= 3` and `p = 2`) forces `a | u - 1` or `a | u + 1`, leaving only `u = 1` (`2 * (2n + 3) = a`, impossible) and `u = a - 1` (`2n + 3 = 1`, impossible).

## Verification

Toolchain: Lean `4.37.1`.

```sh
lean -DautoImplicit=false Erdos686.lean
lean -DautoImplicit=false Erdos686Squares.lean
lean -DautoImplicit=false Erdos686PrimePowSquares.lean
lean -DautoImplicit=false Erdos686OddSquares.lean
lean -DautoImplicit=false Erdos686GeneralBounds.lean
shasum -a 256 -c SHA256SUMS.txt
```

Axiom audit output:

- `Erdos686.erdos686_k2_no_prime_pow_sq`: `[propext, Classical.choice, Quot.sound]`
- `Erdos686.erdos686_k2_no_four_pow`: `[propext, Classical.choice, Quot.sound]`
- `Erdos686.erdos686_k2_four_t_add_two`: `[propext, Classical.choice, Quot.sound]`
- `Erdos686.erdos686_witness_9`: no axioms
- `Erdos686.erdos686_witness_16`: no axioms
- `Erdos686.erdos686_witness_36`: no axioms
- `Erdos686.erdos686_witness_100`: no axioms
- `Erdos686Squares.erdos686_square_k2_bound`: `[propext, Classical.choice, Quot.sound]`
- `Erdos686Squares.erdos686_square_k2_no_sol_le5`: `[propext, Classical.choice, Quot.sound]`
- `Erdos686Squares.erdos686_square_k2_family`: `[propext, Classical.choice, Quot.sound]`
- `Erdos686Squares.erdos686_square_k4_bound`: `[propext, Classical.choice, Quot.sound]`
- `Erdos686Squares.erdos686_square_k4_no_sol_le9`: `[propext, Classical.choice, Quot.sound]`
- `Erdos686Squares.erdos686_four_k4_no_sol`: `[propext, Classical.choice, Quot.sound]`
- `Erdos686Squares.erdos686_twentyfive_k2_no_sol`: `[propext, Classical.choice, Quot.sound]`
- `Erdos686Squares.erdos686_twentyfive_k4_no_sol`: `[propext, Classical.choice, Quot.sound]`
- `Erdos686PrimePowSquares.erdos686_prime_pow_square_k2_no_sol`: `[propext, Classical.choice, Quot.sound]`
- `Erdos686PrimePowSquares.erdos686_prime_pow_square_k4_no_sol`: `[propext, Classical.choice, Quot.sound]`
- `Erdos686OddSquares.erdos686_odd_square_k2_family`: `[propext, Classical.choice, Quot.sound]`
- `Erdos686OddSquares.erdos686_odd_square_k2_infinite`: `[propext, Classical.choice, Quot.sound]`
- `Erdos686OddSquares.erdos686_witness_1225`: no axioms
- `Erdos686GeneralBounds.erdos686_general_lower_bound`: `[propext, Classical.choice, Quot.sound]`
- `Erdos686GeneralBounds.erdos686_four_no_sol_n_le_k`: `[propext, Classical.choice, Quot.sound]`
- `Erdos686GeneralBounds.erdos686_four_no_sol_n0`: `[propext, Classical.choice, Quot.sound]`
- `Erdos686GeneralBounds.erdos686_no_adj_prime_in_interval`: `[propext, Classical.choice, Quot.sound]`
- `Erdos686GeneralBounds.erdos686_pow2_no_adj_odd_prime`: `[propext, Classical.choice, Quot.sound]`

No `sorry`, no `native_decide`, no custom axioms, no Mathlib, and no warnings.

## License

MIT. See [LICENSE](LICENSE).
