import Collatz.S.S0147
import Collatz.P.S0142

open Collatz Collatz.P.S0039Aux Collatz.P.S0142Aux in
theorem Collatz.P.S0147 : Collatz.S.S0147 := by
  intro m hm hmin
  rcases tight_or_short m hm with ⟨k, hk, hgap⟩ | ⟨k, e, hk, hbound, hgap, htight⟩
  · exact ⟨0, k, Nat.zero_le _, hk, by simpa using hgap, by simpa using hmin k hk⟩
  · have hodd : m % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one m with heven | hodd
      · have h := hmin 1 (by omega)
        simp [T, heven] at h
        omega
      · exact hodd
    let n := 2 ^ e * m
    obtain ⟨hstep, hzero⟩ := iter_two_pow_mul m e
    change T^[e] n = m at hstep
    change oddCount T n e = 0 at hzero
    have hcount : oddCount T n (k + e) = oddCount T m k := by
      rw [Nat.add_comm k e, oddCount_add, hzero, hstep, zero_add]
    refine ⟨e, k + e, by omega, hbound, by rwa [hcount], ?_⟩
    change n ≤ T^[k + e] n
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
