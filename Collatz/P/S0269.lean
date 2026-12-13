import Collatz.S.S0269

open Collatz in
theorem Collatz.P.S0269 : Collatz.S.S0269 := by
  intro dichotomy dip aff m odd large
  rcases dichotomy m (by omega) with h | ⟨k,e,_,bound,lo,hi⟩
  · exact h
  by_contra fail
  have heavy (i : ℕ) (h : i ≤ k) : 2^i ≤ 3^oddCount T m i :=
    not_lt.mp (fun c => fail ⟨i,by omega,c⟩)
  obtain ⟨i,hi,fall⟩ := dip m k e odd large heavy bound lo hi
  have h := Nat.mul_lt_mul_of_pos_left fall (by positivity : 0 < 2^i)
  rw [aff.1 m i] at h
  exact (heavy i hi.le).not_gt (Nat.lt_of_mul_lt_mul_right ((Nat.le_add_right _ _).trans_lt h))
