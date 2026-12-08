import Collatz.S.S0045
import Collatz.P.S0022
import Collatz.Known.Sol.T003

namespace Collatz.P.S0045Aux

private theorem above_start {n j : ℕ} (prior : 2^j ≤ 3^oddCount T n j) : n ≤ T^[j] n := by
  have slope := Nat.mul_le_mul_right n prior
  have affine := Collatz.Loop.T003_affine n j
  exact Nat.le_of_mul_le_mul_left (by omega : 2^j*n ≤ 2^j*T^[j] n) (by positivity)

end Collatz.P.S0045Aux

open Collatz.P.S0045Aux in
theorem Collatz.P.S0045 : Collatz.S.S0045 := by
  intro n k hn hk cross prior last
  obtain ⟨j,le,drop⟩ := Collatz.P.S0022 n k hn hk cross
  rcases eq_or_lt_of_le le with rfl|lt
  · exact (drop.not_ge last).elim
  · exact (drop.not_ge (above_start (prior j lt))).elim
