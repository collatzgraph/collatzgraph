import Collatz.S.S0076
import Collatz.Known.Sol1

theorem Collatz.P.S0076 : Collatz.S.S0076 := by
  intro descent verified finite n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases small : n ≤ 1
    · exact verified n hn (by omega)
    by_contra never
    obtain ⟨k, hk⟩ := finite n (by omega)
    obtain ⟨j, _, hj⟩ := descent verified n k (by omega) never hk
    obtain ⟨t, ht⟩ := ih _ hj (Collatz.iter_pos hn j)
    exact never ⟨t + j, by rw [Function.iterate_add_apply, ht]⟩
