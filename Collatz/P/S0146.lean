import Collatz.S.S0146
import Collatz.P.S0039
import Collatz.P.S0081

open Collatz Collatz.P.S0039Aux in
theorem Collatz.P.S0146 : Collatz.S.S0146 := by
  intro hdip m k e hodd hm _ _ hcoeff htight
  have hk : 1 ≤ k := by
    by_contra! h
    have hk0 : k = 0 := by omega
    simp [hk0, oddCount] at hcoeff htight
    have htwo : (2 : ℕ) ^ 1 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_one] at htwo
    have hmul := Nat.mul_le_mul_left (3 * m) htwo
    omega
  let n := 2 ^ e * m
  obtain ⟨hstep, hzeros⟩ := iter_two_pow_mul m e
  change T^[e] n = m at hstep
  change oddCount T n e = 0 at hzeros
  have hcount : oddCount T n (k + e) = oddCount T m k := by
    rw [Nat.add_comm k e, oddCount_add, hzeros, hstep, zero_add]
  have hrise : n ≤ T^[k + e] n := by
    rw [Function.iterate_add_apply, hstep]
    apply Nat.le_of_mul_le_mul_left (c := 3 * 2 ^ k) _ (by positivity)
    calc
      (3 * 2 ^ k) * n = 3 * m * 2 ^ (k + e) := by
        dsimp [n]
        rw [pow_add]
        ring
      _ ≤ (3 * m + 1) * 3 ^ oddCount T m k := htight
      _ ≤ 3 * (2 ^ k * T^[k] m) := odd_lower_bound hodd k hk
      _ = (3 * 2 ^ k) * T^[k] m := by ring
  obtain ⟨i, hi, hiodd, hidip⟩ := hdip m e (k + e) hodd hm (by rwa [hcount]) hrise
  have hie : e ≤ i := by
    by_contra! h
    have hprefix := Collatz.P.S0081Aux.iterate_T_two_pow_mul_lt m e i h
    rw [hprefix] at hiodd
    have heven : 2 ∣ 2 ^ (e - i) * m :=
      dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) m
    omega
  refine ⟨i - e, by omega, ?_⟩
  change T^[i] n < m at hidip
  conv at hidip => lhs; rw [show i = (i - e) + e by omega, Function.iterate_add_apply, hstep]
  exact hidip
