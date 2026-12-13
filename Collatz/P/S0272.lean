import Collatz.S.S0272

open Collatz in
theorem Collatz.P.S0272 : Collatz.S.S0272 := by
  intro poly verified aff n hn
  by_cases small : n ≤ 1500000000
  · obtain ⟨k,hk⟩ := verified n (by omega) small
    have dip : T^[k] n < n := by omega
    have h := Nat.mul_lt_mul_of_pos_left dip (by positivity : 0 < 2^k)
    rw [aff.1 n k] at h
    exact ⟨k,Nat.lt_of_mul_lt_mul_right ((Nat.le_add_right _ _).trans_lt h)⟩
  rcases Nat.mod_two_eq_zero_or_one n with even | odd
  · exact ⟨1,by simp [oddCount,even]⟩
  obtain ⟨k,_,h⟩ := poly n odd (by omega)
  exact ⟨k,h⟩
