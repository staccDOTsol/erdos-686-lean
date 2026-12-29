/-
Erdos #686 (k = 2, ALL prime-power squares N = p^(2*r)):
Standalone Lean 4.37.1 formalization (zero Mathlib, zero Std import,
zero sorry, zero native_decide, zero warnings, std-3 axioms only,
compiled with -DautoImplicit=false).

Main Theorem (Erdos686.erdos686_k2_no_prime_pow_sq):
  For ALL primes p >= 2, ALL r >= 1, and ALL n, m : Nat:
    p^(2*r) * ((n + 1) * (n + 2)) != (m + 1) * (m + 2).
  (In particular, none of 4, 9, 16, 25, 49, 64, 81, 121, 169, 256, ...
   can be written as (m+1)(m+2) / ((n+1)(n+2)).)

Proof (pure elementary arithmetic, zero Pell, zero Mathlib):
  Set a = p^r, A = a * (2n + 3), B = 2m + 3.
  Then A^2 - B^2 = a^2 - 1, so for u = A - B, v = A + B:
    u * v = a^2 - 1  and  u + v = 2 * A = 2 * a * (2n + 3).
  Since u < v and u * v < a^2, we have 1 <= u < a.
  From a | u + v we get a | u^2 + u * v = u^2 + a^2 - 1, hence a | u^2 - 1 = (u - 1)(u + 1).
  - If p is odd prime: gcd(u - 1, u + 1) | 2 is coprime to p, so p^r | u - 1 \/ p^r | u + 1.
  - If p = 2: u is odd, so 2^(r+1) | u + v = 2^(r+1)*(2n+3), giving 2^(r+1) | (u - 1)(u + 1),
    and since gcd(u - 1, u + 1) = 2, again 2^r | u - 1 \/ 2^r | u + 1.
  With 1 <= u < a, this forces either:
    - u = 1, v = a^2 - 1, hence 2 * (2n + 3) = a (impossible: for odd p, even != odd;
      for p = 2, 2n + 3 = 2^(r-1) fails for r >= 2 by parity and for r = 1 since 2n + 3 >= 3).
    - u = a - 1, v = a + 1, hence 2n + 3 = 1 (impossible since 2n + 3 >= 3).

Also included: the explicit polynomial infinite family solving k = 2 for ALL
N = (4*t + 2)^2 (t >= 1, via n = t - 1, m = 4*t^2 + 4*t - 1), plus exact
constructive witnesses for N = 9 (k=3), N = 16 (k=3), N = 36 (k=2), and N = 100 (k=2).
-/

namespace Erdos686

/-! ### Section 1: Minimal prime and prime-power theory (zero Mathlib) -/

def IsPrime (p : Nat) : Prop :=
  2 <= p ∧ ∀ d, d ∣ p -> d = 1 ∨ d = p

theorem dvd_prime_or_coprime {p a : Nat} (hp : IsPrime p) :
    p ∣ a ∨ Nat.gcd p a = 1 := by
  have hd : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  rcases hp.2 _ hd with h1 | h2
  · exact Or.inr h1
  · exact Or.inl (h2 ▸ Nat.gcd_dvd_right p a)

theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  rcases dvd_prime_or_coprime hp (a := a) with ha | hcop
  · exact Or.inl ha
  · exact Or.inr (Nat.Coprime.dvd_of_dvd_mul_left hcop h)

theorem prime_dvd_pow {p a k : Nat} (hp : IsPrime p) (h : p ∣ a ^ k) : p ∣ a := by
  induction k with
  | zero =>
    simp at h
    have := hp.1
    omega
  | succ k ih =>
    rw [Nat.pow_succ] at h
    rcases prime_dvd_mul hp h with h1 | h2
    · exact ih h1
    · exact h2

theorem exists_prime_dvd : ∀ n : Nat, 2 <= n -> ∃ p, IsPrime p ∧ p ∣ n := by
  intro n hn
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hprim : ∀ d, d ∣ n -> d = 1 ∨ d = n
    · exact ⟨n, ⟨hn, hprim⟩, Nat.dvd_refl n⟩
    · have hex : ∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := by
        apply Classical.byContradiction
        intro hno
        apply hprim
        intro d hd
        by_cases h1 : d = 1
        · exact Or.inl h1
        · by_cases h2 : d = n
          · exact Or.inr h2
          · exact absurd ⟨d, hd, h1, h2⟩ hno
      rcases hex with ⟨d, hd, hne1, hnen⟩
      have hd_ge2 : 2 <= d := by
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
        omega
      have hd_lt : d < n := Nat.lt_of_le_of_ne (Nat.le_of_dvd (by omega) hd) hnen
      rcases ih d hd_lt hd_ge2 with ⟨p, hp, hpd⟩
      exact ⟨p, hp, Nat.dvd_trans hpd hd⟩

theorem gcd_prime_pow_eq_one {p e a : Nat} (hp : IsPrime p) (hnd : ¬ p ∣ a) :
    Nat.gcd (p ^ e) a = 1 := by
  by_cases h1 : Nat.gcd (p ^ e) a = 1
  · exact h1
  · have hpos : 0 < Nat.gcd (p ^ e) a :=
      Nat.gcd_pos_of_pos_left a (Nat.pow_pos (by have := hp.1; omega : 0 < p))
    have hge2 : 2 <= Nat.gcd (p ^ e) a := by omega
    rcases exists_prime_dvd _ hge2 with ⟨q, hq, hqg⟩
    have hqp : q ∣ p := prime_dvd_pow hq (Nat.dvd_trans hqg (Nat.gcd_dvd_left _ _))
    have hqa : q ∣ a := Nat.dvd_trans hqg (Nat.gcd_dvd_right _ _)
    rcases hp.2 q hqp with hq1 | hqeq
    · have := hq.1; omega
    · rw [hqeq] at hqa; exact absurd hqa hnd

theorem prime_pow_dvd_of_dvd_mul_left {p e a b : Nat} (hp : IsPrime p)
    (h : p ^ e ∣ a * b) (hnd : ¬ p ∣ b) : p ^ e ∣ a :=
  Nat.Coprime.dvd_of_dvd_mul_right (gcd_prime_pow_eq_one hp hnd) h

theorem prime_pow_dvd_of_dvd_mul_right {p e a b : Nat} (hp : IsPrime p)
    (h : p ^ e ∣ a * b) (hnd : ¬ p ∣ a) : p ^ e ∣ b :=
  Nat.Coprime.dvd_of_dvd_mul_left (gcd_prime_pow_eq_one hp hnd) h

theorem sq_sub_one_eq (u : Nat) (hu : 1 <= u) : (u - 1) * (u + 1) = u * u - 1 := by
  have hu2 : u <= u * u := by
    calc
      u = u * 1 := (Nat.mul_one u).symm
      _ <= u * u := Nat.mul_le_mul_left u hu
  calc
    (u - 1) * (u + 1)
        = (u - 1) * u + (u - 1) := by rw [Nat.mul_add, Nat.mul_one]
    _ = (u * u - u) + (u - 1) := by rw [Nat.sub_mul, Nat.one_mul]
    _ = u * u - 1 := by omega

theorem diff_of_squares (A B : Nat) (hBA : B <= A) : (A - B) * (A + B) = A * A - B * B := by
  have h1 : B * A <= A * A := Nat.mul_le_mul_right A hBA
  have h2 : B * B <= B * A := Nat.mul_le_mul_left B hBA
  calc
    (A - B) * (A + B)
        = (A - B) * A + (A - B) * B := Nat.mul_add _ _ _
    _ = (A * A - B * A) + (A * B - B * B) := by rw [Nat.sub_mul, Nat.sub_mul]
    _ = (A * A - B * A) + (B * A - B * B) := by rw [Nat.mul_comm A B]
    _ = A * A - B * B := by omega

theorem odd_pow_mod2 {p r : Nat} (hp : p % 2 = 1) : p ^ r % 2 = 1 := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Nat.pow_succ, Nat.mul_mod, ih, hp]

theorem even_pow_dvd2 {r : Nat} (hr : 1 <= r) : 2 ^ r % 2 = 0 := by
  have h : 2 ^ r = 2 * 2 ^ (r - 1) := by
    have : r = 1 + (r - 1) := by omega
    conv => lhs; rw [this, Nat.pow_add]; simp
  omega

/-- Key algebraic identity: if `a^2 * (n+1)(n+2) = (m+1)(m+2)`, then
    `(a*(2n+3))^2 - (2m+3)^2 = a^2 - 1`. -/
theorem k2_sq_identity {a n m : Nat}
    (h : a * a * ((n + 1) * (n + 2)) = (m + 1) * (m + 2)) :
    (a * (2 * n + 3)) * (a * (2 * n + 3)) - (2 * m + 3) * (2 * m + 3) = a * a - 1 := by
  have hl : (2 * m + 3) * (2 * m + 3) = 4 * ((m + 1) * (m + 2)) + 1 := by
    simp [Nat.add_mul, Nat.mul_add]
    have h4 : (2 * m) * (2 * m) = 4 * (m * m) := by ac_rfl
    omega
  have hr : (2 * n + 3) * (2 * n + 3) = 4 * ((n + 1) * (n + 2)) + 1 := by
    simp [Nat.add_mul, Nat.mul_add]
    have h4 : (2 * n) * (2 * n) = 4 * (n * n) := by ac_rfl
    omega
  have hA : (a * (2 * n + 3)) * (a * (2 * n + 3)) =
      a * a * (4 * ((n + 1) * (n + 2)) + 1) := by
    calc
      (a * (2 * n + 3)) * (a * (2 * n + 3))
          = (a * a) * ((2 * n + 3) * (2 * n + 3)) := by ac_rfl
      _ = a * a * (4 * ((n + 1) * (n + 2)) + 1) := by rw [hr]
  rw [hA, hl, Nat.mul_add, Nat.mul_one]
  have heq4 : a * a * (4 * ((n + 1) * (n + 2))) = 4 * ((m + 1) * (m + 2)) := by
    calc
      a * a * (4 * ((n + 1) * (n + 2)))
          = 4 * (a * a * ((n + 1) * (n + 2))) := by ac_rfl
      _ = 4 * ((m + 1) * (m + 2)) := by rw [h]
  omega

/-! ### Section 2: Main Theorem (ALL prime-power squares `p^(2*r)`) -/

/-- **Main Theorem (Erdos #686, `k = 2`, ALL prime-power squares):**
    For ALL primes `p >= 2`, ALL `r >= 1`, and ALL `n, m : Nat`:
      `p^(2*r) * ((n + 1) * (n + 2)) != (m + 1) * (m + 2)`. -/
theorem erdos686_k2_no_prime_pow_sq {p r n m : Nat}
    (hp : IsPrime p) (hr : 1 <= r) :
    p ^ (2 * r) * ((n + 1) * (n + 2)) ≠ (m + 1) * (m + 2) := by
  intro heq
  let a := p ^ r
  have ha_sq : p ^ (2 * r) = a * a := by
    change p ^ (2 * r) = p ^ r * p ^ r
    rw [<- Nat.pow_add]; congr 1; omega
  rw [ha_sq] at heq
  have ha_ge2 : 2 <= a := by
    have : p <= p ^ r := by
      calc p = p ^ 1 := (Nat.pow_one p).symm
      _ <= p ^ r := Nat.pow_le_pow_right (by have := hp.1; omega) hr
    have := hp.1; omega
  let A := a * (2 * n + 3)
  let B := 2 * m + 3
  have hsq : A * A - B * B = a * a - 1 := k2_sq_identity heq
  have hBA_lt : B < A := by
    have ha2_ge4 : 4 <= a * a := Nat.mul_le_mul ha_ge2 ha_ge2
    have hlt_sq : B * B < A * A := by omega
    apply Classical.byContradiction
    intro hle
    have hAB : A <= B := by omega
    have := Nat.mul_le_mul hAB hAB
    omega
  let u := A - B
  let v := A + B
  have huv : u * v = a * a - 1 := by
    rw [diff_of_squares A B (by omega), hsq]
  have hu_pos : 1 <= u := by omega
  have hu_lt_a : u < a := by
    have hu_lt_v : u < v := by omega
    have hu_sq_lt : u * u < a * a := by
      have : u * u < u * v := Nat.mul_lt_mul_of_pos_left hu_lt_v (by omega)
      omega
    apply Classical.byContradiction
    intro hle
    have ha_le_u : a <= u := by omega
    have := Nat.mul_le_mul ha_le_u ha_le_u
    omega
  have hsum : u + v = 2 * A := by omega
  have ha2_ge4 : 4 <= a * a := Nat.mul_le_mul ha_ge2 ha_ge2
  -- Helper: show `a ∣ u - 1 ∨ a ∣ u + 1`.
  have hdiv_pm : a ∣ u - 1 ∨ a ∣ u + 1 := by
    by_cases hp2 : p = 2
    · -- Even prime `p = 2`: `u` is odd, `2^(r+1) ∣ u + v`, so `2^(r+1) ∣ (u - 1)(u + 1)`.
      subst hp2
      have hu_odd : u % 2 = 1 := by
        have hA_ev : A % 2 = 0 := by
          change (2 ^ r * (2 * n + 3)) % 2 = 0
          rw [Nat.mul_mod, even_pow_dvd2 hr]; simp
        omega
      have h2r1_sum : 2 ^ (r + 1) ∣ u + v := by
        refine ⟨2 * n + 3, ?_⟩
        rw [hsum, show 2 ^ (r + 1) = 2 * 2 ^ r by rw [Nat.pow_succ]; ac_rfl]
        change 2 * (2 ^ r * (2 * n + 3)) = 2 * 2 ^ r * (2 * n + 3)
        ac_rfl
      have h2r1_sq : 2 ^ (r + 1) ∣ u * u - 1 := by
        have h_eq : u * (u + v) = u * u + (a * a - 1) := by
          rw [Nat.mul_add, huv]
        have h1 : 2 ^ (r + 1) ∣ u * (u + v) := Nat.dvd_trans h2r1_sum (Nat.dvd_mul_left _ u)
        have h2r1_a2 : 2 ^ (r + 1) ∣ a * a := by
          change 2 ^ (r + 1) ∣ 2 ^ r * 2 ^ r
          rw [<- Nat.pow_add]
          refine ⟨2 ^ (r - 1), ?_⟩
          rw [<- Nat.pow_add]; congr 1; omega
        have h_re : u * u - 1 + a * a = u * (u + v) := by
          have : 1 <= u * u := Nat.mul_le_mul hu_pos hu_pos
          omega
        have h3 : 2 ^ (r + 1) ∣ u * u - 1 + a * a := by rw [h_re]; exact h1
        simpa [Nat.add_sub_cancel] using Nat.dvd_sub h3 h2r1_a2
      rw [<- sq_sub_one_eq u hu_pos] at h2r1_sq
      -- One of `u - 1` and `u + 1` is `2 mod 4`, so the other is divisible by `2^r`.
      by_cases h4 : 4 ∣ u - 1
      · left
        have h_not4 : ¬ 4 ∣ u + 1 := by rintro ⟨t, ht⟩; rcases h4 with ⟨s, hs⟩; omega
        have h_eq2 : u + 1 = 2 * ((u + 1) / 2) := by omega
        have h_odd2 : ((u + 1) / 2) % 2 = 1 := by omega
        have h_re : (u - 1) * ((u + 1) / 2) * 2 = (u - 1) * (u + 1) := by
          conv => rhs; rw [h_eq2]
          ac_rfl
        have h_div2 : 2 ^ r ∣ (u - 1) * ((u + 1) / 2) := by
          rw [<- h_re] at h2r1_sq
          rw [Nat.pow_succ] at h2r1_sq
          rcases h2r1_sq with ⟨k, hk⟩
          exact ⟨k, by
            have := Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) (by
              calc (u - 1) * ((u + 1) / 2) * 2 = 2 ^ r * 2 * k := hk
                _ = (2 ^ r * k) * 2 := by ac_rfl)
            exact this⟩
        have hnd2 : ¬ 2 ∣ (u + 1) / 2 := by rintro ⟨t, ht⟩; omega
        exact prime_pow_dvd_of_dvd_mul_left hp h_div2 hnd2
      · right
        have h_eq2 : u - 1 = 2 * ((u - 1) / 2) := by omega
        have h_odd2 : ((u - 1) / 2) % 2 = 1 := by omega
        have h_re : ((u - 1) / 2) * (u + 1) * 2 = (u - 1) * (u + 1) := by
          conv => rhs; rw [h_eq2]
          ac_rfl
        have h_div2 : 2 ^ r ∣ ((u - 1) / 2) * (u + 1) := by
          rw [<- h_re] at h2r1_sq
          rw [Nat.pow_succ] at h2r1_sq
          rcases h2r1_sq with ⟨k, hk⟩
          exact ⟨k, by
            have := Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) (by
              calc ((u - 1) / 2) * (u + 1) * 2 = 2 ^ r * 2 * k := hk
                _ = (2 ^ r * k) * 2 := by ac_rfl)
            exact this⟩
        have hnd2 : ¬ 2 ∣ (u - 1) / 2 := by rintro ⟨t, ht⟩; omega
        exact prime_pow_dvd_of_dvd_mul_right hp h_div2 hnd2
    · -- Odd prime `p >= 3`: `p^r ∣ u + v`, so `p^r ∣ (u - 1)(u + 1)`.
      have hp3 : 3 <= p := by have := hp.1; omega
      have h_sum_dvd : a ∣ u + v := ⟨2 * (2 * n + 3), by rw [hsum]; change 2 * (a * (2 * n + 3)) = _; ac_rfl⟩
      have h1 : a ∣ u * (u + v) := Nat.dvd_trans h_sum_dvd (Nat.dvd_mul_left _ u)
      have h_re : u * u - 1 + a * a = u * (u + v) := by
        have : 1 <= u * u := Nat.mul_le_mul hu_pos hu_pos
        have : u * (u + v) = u * u + (a * a - 1) := by rw [Nat.mul_add, huv]
        omega
      have h_sq_dvd : a ∣ u * u - 1 := by
        have h3 : a ∣ u * u - 1 + a * a := by rw [h_re]; exact h1
        simpa [Nat.add_sub_cancel] using Nat.dvd_sub h3 (Nat.dvd_mul_right a a)
      rw [<- sq_sub_one_eq u hu_pos] at h_sq_dvd
      by_cases hpu : p ∣ u - 1
      · left
        have hnd : ¬ p ∣ u + 1 := by
          intro hpu1
          have hdiff : p ∣ (u + 1) - (u - 1) := Nat.dvd_sub hpu1 hpu
          rw [show (u + 1) - (u - 1) = 2 by omega] at hdiff
          have := Nat.le_of_dvd (by decide : 0 < 2) hdiff; omega
        exact prime_pow_dvd_of_dvd_mul_left hp h_sq_dvd hnd
      · right
        exact prime_pow_dvd_of_dvd_mul_right hp h_sq_dvd hpu
  rcases hdiv_pm with hdm | hdp
  · -- `a ∣ u - 1` with `0 <= u - 1 < a` forces `u = 1`, `v = a^2 - 1`, `2*(2n+3) = a`.
    have hu1 : u = 1 := by
      rcases hdm with ⟨c, hc⟩
      by_cases h0 : c = 0
      · rw [h0] at hc; simp at hc; omega
      · have : a * 1 <= a * c := Nat.mul_le_mul_left a (by omega)
        omega
    rw [hu1, Nat.one_mul] at huv
    have h2A : 2 * A = a * a := by omega
    have heq_a : 2 * (2 * n + 3) = a := by
      have hmul : a * (2 * (2 * n + 3)) = a * a := by
        calc a * (2 * (2 * n + 3)) = 2 * (a * (2 * n + 3)) := by ac_rfl
          _ = 2 * A := rfl
          _ = a * a := h2A
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < a) hmul
    by_cases hp2 : p = 2
    · subst hp2
      by_cases hr1 : r = 1
      · subst hr1; simp [a] at heq_a; omega
      · have : 2 ^ r = 4 * 2 ^ (r - 2) := by
          have : r = 2 + (r - 2) := by omega
          conv => lhs; rw [this, Nat.pow_add]; simp
        change 2 * (2 * n + 3) = 2 ^ r at heq_a
        omega
    · have hp_odd : p % 2 = 1 := by
        by_cases hev : p % 2 = 0
        · rcases hp.2 2 ⟨p / 2, by omega⟩ with h | h <;> omega
        · omega
      have ha_odd : a % 2 = 1 := odd_pow_mod2 hp_odd
      omega
  · -- `a ∣ u + 1` with `2 <= u + 1 <= a` forces `u = a - 1`, `v = a + 1`, `2n + 3 = 1`.
    have hua : u = a - 1 := by
      rcases hdp with ⟨c, hc⟩
      have hc1 : 1 <= c := by by_cases h0 : c = 0; rw [h0] at hc; simp at hc; omega
      have hcle1 : c <= 1 := by
        by_cases hc2 : 2 <= c
        · have : a * 2 <= a * c := Nat.mul_le_mul_left a hc2
          omega
        · omega
      have : c = 1 := by omega
      rw [this] at hc; omega
    have hv_eq : v = a + 1 := by
      rw [hua] at huv
      have : (a - 1) * v = (a - 1) * (a + 1) := by
        rw [huv, sq_sub_one_eq a (by omega)]
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < a - 1) this
    have h2A : 2 * A = 2 * a := by omega
    have h_eq : A = a := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h2A
    have : a * (2 * n + 3) = a * 1 := by simpa [A] using h_eq
    have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < a) this
    omega

/-- Corollary: none of `4^r` (`r >= 1`: `4, 16, 64, 256, ...`) has a `k = 2` representation. -/
theorem erdos686_k2_no_four_pow {r n m : Nat} (hr : 1 <= r) :
    4 ^ r * ((n + 1) * (n + 2)) ≠ (m + 1) * (m + 2) := by
  have h4 : 4 ^ r = 2 ^ (2 * r) := by
    rw [show (4 : Nat) = 2 ^ 2 from rfl, <- Nat.pow_mul]
  rw [h4]
  have hp2 : IsPrime 2 := ⟨by decide, fun d hd => by
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    rcases hd with ⟨k, hk⟩
    have : d = 0 ∨ d = 1 ∨ d = 2 := by omega
    rcases this with rfl | rfl | rfl <;> omega⟩
  exact erdos686_k2_no_prime_pow_sq hp2 hr

/-! ### Section 3: Explicit infinite family `N = (4*t + 2)^2` and small witnesses -/

/-- **Infinite positive family (`k = 2`, ALL `N = (4*t + 2)^2`, `t >= 1`):**
    With `n = t - 1` and `m = 4*t^2 + 4*t - 1` (so `m >= n + 2`),
    `(4*t + 2)^2 * ((n + 1) * (n + 2)) = (m + 1) * (m + 2)`. -/
theorem erdos686_k2_four_t_add_two (t : Nat) (ht : 1 <= t) :
    let n := t - 1
    let m := 4 * t * t + 4 * t - 1
    n + 2 <= m ∧ (4 * t + 2) * (4 * t + 2) * ((n + 1) * (n + 2)) = (m + 1) * (m + 2) := by
  refine ⟨?_, ?_⟩
  · have ht2 : t <= t * t := by
      calc t = t * 1 := (Nat.mul_one t).symm
        _ <= t * t := Nat.mul_le_mul_left t ht
    omega
  · have hn1 : t - 1 + 1 = t := Nat.sub_add_cancel ht
    have hn2 : t - 1 + 2 = t + 1 := by omega
    have hm1 : 4 * t * t + 4 * t - 1 + 1 = 4 * (t * (t + 1)) := by
      have : 4 * t * t + 4 * t = 4 * (t * (t + 1)) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.mul_add]; ac_rfl
      omega
    have hm2 : 4 * t * t + 4 * t - 1 + 2 = (2 * t + 1) * (2 * t + 1) := by
      have : (2 * t + 1) * (2 * t + 1) = 4 * t * t + 4 * t + 1 := by
        simp [Nat.add_mul, Nat.mul_add]
        have h4 : (2 * t) * (2 * t) = 4 * (t * t) := by ac_rfl
        have ha : 4 * (t * t) = 4 * t * t := (Nat.mul_assoc 4 t t).symm
        omega
      have ht2 : 1 <= t * t := Nat.mul_le_mul ht ht
      omega
    rw [hn1, hn2, hm1, hm2]
    have h4 : (4 * t + 2) * (4 * t + 2) = 4 * ((2 * t + 1) * (2 * t + 1)) := by
      have : 4 * t + 2 = 2 * (2 * t + 1) := by omega
      rw [this, show (4 : Nat) = 2 * 2 from rfl]; ac_rfl
    rw [h4]; ac_rfl

/-- `9 = (26 * 27 * 28) / (12 * 13 * 14)` (`k = 3, n = 11, m = 25`). -/
theorem erdos686_witness_9 : 9 * (12 * 13 * 14) = 26 * 27 * 28 := by decide

/-- `16 = (14 * 15 * 16) / (5 * 6 * 7)` (`k = 3, n = 4, m = 13`). -/
theorem erdos686_witness_16 : 16 * (5 * 6 * 7) = 14 * 15 * 16 := by decide

/-- `36 = (8 * 9) / (1 * 2)` (`k = 2, n = 0, m = 7`). -/
theorem erdos686_witness_36 : 36 * (1 * 2) = 8 * 9 := by decide

/-- `100 = (24 * 25) / (2 * 3)` (`k = 2, n = 1, m = 23`). -/
theorem erdos686_witness_100 : 100 * (2 * 3) = 24 * 25 := by decide

end Erdos686

/-! ### Axiom audit -/

#print axioms Erdos686.erdos686_k2_no_prime_pow_sq
#print axioms Erdos686.erdos686_k2_no_four_pow
#print axioms Erdos686.erdos686_k2_four_t_add_two
#print axioms Erdos686.erdos686_witness_9
#print axioms Erdos686.erdos686_witness_16
#print axioms Erdos686.erdos686_witness_36
#print axioms Erdos686.erdos686_witness_100
