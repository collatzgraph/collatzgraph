import Collatz.Defs

namespace Collatz.S

/-- Infinitely many slow coefficient stoppers: for every `N` there is `n ≥ max N 2` with a
finite coefficient stopping time `k` (first `k` with `3^a < 2^k`, `a` = odd values among
`n, …, T^[k-1] n`) satisfying `n^2 ≤ 2^k`, i.e. `k ≥ 2 · log₂ n`. (Free choice of the
parity vector only gives `k ≥ log₂ 3 · log₂ n`.) -/
def S0154 : Prop :=
  ∀ N : ℕ, ∃ n k : ℕ, N ≤ n ∧ 2 ≤ n ∧ 3 ^ (oddCount T n k) < 2 ^ k ∧
    (∀ j, j < k → 2 ^ j ≤ 3 ^ (oddCount T n j)) ∧ n ^ 2 ≤ 2 ^ k

end Collatz.S
