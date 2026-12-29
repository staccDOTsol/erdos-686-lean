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

## Proof Outline

Setting `a = p^r`, `A = a * (2n + 3)`, and `B = 2m + 3`, the equation `a^2 * (n + 1)(n + 2) = (m + 1)(m + 2)` becomes `A^2 - B^2 = a^2 - 1`. Letting `u = A - B` and `v = A + B`, we have `u * v = a^2 - 1`, `1 <= u < a`, and `u + v = 2 * a * (2n + 3)`. Elementary coprimality (separating odd primes `p >= 3` and `p = 2`) forces `a | u - 1` or `a | u + 1`, leaving only `u = 1` (`2 * (2n + 3) = a`, impossible) and `u = a - 1` (`2n + 3 = 1`, impossible).

## Verification

Toolchain: Lean `4.37.1`.

```sh
lean -DautoImplicit=false Erdos686.lean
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

No `sorry`, no `native_decide`, no custom axioms, no Mathlib, and no warnings.

## License

MIT. See [LICENSE](LICENSE).
