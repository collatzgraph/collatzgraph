import Collatz.S.S0152
import Collatz.P.S0081

open Collatz Collatz.P.S0081Aux in
theorem Collatz.P.S0152 : Collatz.S.S0152 := by
  intro hconstruct hdip n hn
  by_contra! hmin
  have hnpos : 0 < n := by omega
  have hodd : n % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one n with heven | hodd
    · have hbound : 1 ≤ (4 * n) ^ 20 := Nat.one_le_pow 20 _ (by omega)
      have h := hmin 1 hbound
      simp [T, heven] at h
      omega
    · exact hodd
  obtain ⟨e, j, _, hj, hcoeff, hrise⟩ := hconstruct n hnpos hmin
  obtain ⟨i, hi, hiodd, hidip⟩ := hdip n e j hodd hn hj hcoeff hrise
  have hie : e ≤ i := by
    by_contra! h
    rw [iterate_T_two_pow_mul_lt n e i h] at hiodd
    have heven : 2 ∣ 2 ^ (e - i) * n :=
      dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) n
    omega
  have hstep : T^[i] (2 ^ e * n) = T^[i - e] n := by
    conv_lhs => rw [show i = (i - e) + e by omega, Function.iterate_add_apply,
      iterate_T_two_pow_mul]
  rw [hstep] at hidip
  exact (hmin (i - e) (by omega)).not_gt hidip
