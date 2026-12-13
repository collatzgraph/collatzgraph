import Collatz.S.S0264

open Collatz in
theorem Collatz.P.S0264 : Collatz.S.S0264 := by
  intro dichotomy dip verified aff n hn
  by_contra fail
  have heavy (i : ℕ) : 2^i ≤ 3^oddCount T n i :=
    not_lt.mp (fun h => fail ⟨i,h⟩)
  have stay (i : ℕ) : n ≤ T^[i] n := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^i)
    rw [aff.1 n i]
    exact (Nat.mul_le_mul_right n (heavy i)).trans (Nat.le_add_right _ _)
  have big : 1500000000 < n := by
    by_contra! small
    obtain ⟨i,h⟩ := verified n (by omega) small
    have := stay i
    omega
  have odd : n % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · have u := stay 1
      rw [Function.iterate_one,T,if_pos h] at u
      omega
    exact h
  rcases dichotomy n (by omega) stay with ⟨k,_,c⟩ | ⟨k,e,_,bound,lo,hi⟩
  · exact (heavy k).not_gt c
  obtain ⟨i,_,d⟩ := dip n k e odd big (fun i _ => heavy i) bound lo hi
  exact (stay i).not_gt d
