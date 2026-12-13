import Collatz.S.S0270

open Collatz in
theorem Collatz.P.S0270 : Collatz.S.S0270 := by
  intro cst poly n large
  rcases Nat.mod_two_eq_zero_or_one n with even | odd
  · refine ⟨1, show 0 < (4*n)^20 by positivity, ?_⟩
    rw [Function.iterate_one,T,if_pos even]
    omega
  obtain ⟨k,hk,fall⟩ := poly n odd large
  obtain ⟨i,hi,dip⟩ := cst n k (by omega) fall
  exact ⟨i,hi.trans hk,dip⟩
