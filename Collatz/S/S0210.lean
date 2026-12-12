import Collatz.Defs

namespace Collatz.S

/-- Eliahou's cycle-length bound transferred to CST failures: if `n ≥ 2^40`, `3^a < 2^k`
(`a` = number of odd values among `n, …, T^[k-1] n`) and the orbit does not go below `n`
within `k` steps (`n ≤ T^[j] n` for all `j ≤ k`), then `k ≥ 17087915`.
(Route: `S0007` gives `3^a < 2^k ≤ (3 + 1/n)^a ≤ (3 + 2^-40)^a`, the same window as in `K018`.) -/
def S0210 : Prop :=
  ∀ n k : ℕ, 2 ^ 40 ≤ n → 3 ^ (oddCount T n k) < 2 ^ k →
    (∀ j, j ≤ k → n ≤ T^[j] n) → 17087915 ≤ k

end Collatz.S
