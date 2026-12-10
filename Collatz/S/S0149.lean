import Collatz.Defs

namespace Collatz.S

/-- Polynomial stopping time above `1.5e9`: every `n > 1500000000` goes strictly below itself
within `(4n)^20` steps of `T`. -/
def S0149 : Prop :=
  ∀ n : ℕ, 1500000000 < n → ∃ i, i ≤ (4 * n) ^ 20 ∧ T^[i] n < n

end Collatz.S
