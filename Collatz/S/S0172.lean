import Collatz.Defs

namespace Collatz.S

/-- Effective converse of `S0048` (quantitative `S0093`): if `m ≥ 2` and every orbit value
`T^[j] m` is at most `B`, then the coefficient of `m` drops below 1 within `4 · B^3` steps:
some `k ≤ 4 B^3` has `3^(a_k) < 2^k`, where `a_k = oddCount T m k`.
(Route: the orbit enters a cycle by time `B`, of period `p ≤ B`; on a cycle with minimum-side
value `y ≤ B`, `2^p / 3^a ≥ 1 + 1/(3B)`; the coefficient at entry is at most `B / m`.) -/
def S0172 : Prop :=
  ∀ m B : ℕ, 2 ≤ m → (∀ j, T^[j] m ≤ B) →
    ∃ k, k ≤ 4 * B ^ 3 ∧ 3 ^ (oddCount T m k) < 2 ^ k

end Collatz.S
