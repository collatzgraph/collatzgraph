import Collatz.Defs

namespace Collatz.S

/-- Legendre-regime CST failures are near-returns: if `n ≥ 2`, `2k² ≤ n`, `3^a < 2^k`
(`a` = number of odd values among `n, …, T^[k-1] n`) and the orbit does not go below `n`
within `k` steps, then `T^[k] n` lies in `[n, n + a/3]`, i.e. `3 · (T^[k] n - n) ≤ a`.
(The subtraction is not truncated in effect, since `n ≤ T^[k] n` by hypothesis.) -/
def S0209 : Prop :=
  ∀ n k : ℕ, 2 ≤ n → 2 * k ^ 2 ≤ n → 3 ^ (oddCount T n k) < 2 ^ k →
    (∀ j, j ≤ k → n ≤ T^[j] n) → 3 * (T^[k] n - n) ≤ oddCount T n k

end Collatz.S
