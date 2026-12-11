import Collatz.S.S0150
import Collatz.P.S0076

open Collatz Collatz.P.S0076Aux in
theorem Collatz.P.S0150 : Collatz.S.S0150 := by
  intro hverified hdrop n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases hsmall : n ≤ 1500000000
    · exact hverified n hn hsmall
    · obtain ⟨i, _, hi⟩ := hdrop n (Nat.lt_of_not_ge hsmall)
      exact reaches_of_iterate (ih _ hi (iterate_T_pos hn i))
