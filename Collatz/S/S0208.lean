import Collatz.Defs

namespace Collatz.S

/-- The Legendre regime of `S0113` cannot be pushed much below `n ≈ k²` by Diophantine
arguments alone: for arbitrarily large `k` there are `a` and `n` with `k² ≤ 6n`, `3^a < 2^k`
and `2^k · n^a ≤ (3n+1)^a`. That is, the conclusion of `S0007` together with `3^a < 2^k` is
satisfiable with `n ≥ k²/6` (witnesses: upper convergents `k/a = p_i/q_i` of `log₂ 3`). -/
def S0208 : Prop :=
  ∀ N : ℕ, ∃ n k a : ℕ, N ≤ k ∧ k ^ 2 ≤ 6 * n ∧ 3 ^ a < 2 ^ k ∧
    2 ^ k * n ^ a ≤ (3 * n + 1) ^ a

end Collatz.S
