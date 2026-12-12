import Collatz.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log

namespace Collatz.S

/-- CST failures have nearly linear run count: there is a constant `C` such that whenever
`n ≥ 2`, `3^a < 2^k` (`a` = number of odd values among `n, …, T^[k-1] n`) and the orbit does
not go below `n` within `k` steps (`n ≤ T^[j] n` for all `j ≤ k`), then
`k ≤ C · (m+1) · (⌊log₂ k⌋ + 1)`, where `m` counts the indices `i < k` with `T^[i] n` even
and `T^[i+1] n` odd. (Compare `S0115`, which only gives `k ≤ C^(m+1)`.) -/
def S0205 : Prop :=
  ∃ C : ℕ, ∀ n k : ℕ, 2 ≤ n → 3 ^ (oddCount T n k) < 2 ^ k →
    (∀ j, j ≤ k → n ≤ T^[j] n) →
    k ≤ C * (((Finset.range k).filter
      (fun i => T^[i] n % 2 = 0 ∧ T^[i + 1] n % 2 = 1)).card + 1) * (Nat.log 2 k + 1)

end Collatz.S
