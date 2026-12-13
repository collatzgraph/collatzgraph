import Collatz.S.S0271

namespace Collatz.P.S0271Aux

/-- A genuine drop forces a strict coefficient drop at the very same time. -/
theorem crossing (aff : Loop.T003_statement) {n i : ℕ} (dip : T^[i] n < n) :
    3^oddCount T n i < 2^i := by
  have h := Nat.mul_lt_mul_of_pos_left dip (by positivity : 0 < 2^i)
  rw [aff.1 n i] at h
  exact Nat.lt_of_mul_lt_mul_right ((Nat.le_add_right _ _).trans_lt h)

end Collatz.P.S0271Aux

theorem Collatz.P.S0271 : Collatz.S.S0271 := by
  intro stops aff m _ big
  obtain ⟨i,bound,dip⟩ := stops m big
  exact ⟨i,bound,Collatz.P.S0271Aux.crossing aff dip⟩
