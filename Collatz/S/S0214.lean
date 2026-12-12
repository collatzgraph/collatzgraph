import Collatz.Defs
import Mathlib.Data.Finset.Card

namespace Collatz.S

/-- Linear run density of paradoxical segments: whenever `n > 0`, `3^q < 2^j`
(`q` = number of odd values among `n, …, T^[j-1] n`) and `T^[j] n ≥ n`, the length satisfies
`j ≤ 8 · (m + 1)`, where `m` counts the indices `i < j` with `T^[i] n` even and
`T^[i+1] n` odd (the same count as in `S0117`). -/
def S0214 : Prop :=
  ∀ n j : ℕ, 0 < n → 3 ^ (oddCount T n j) < 2 ^ j → n ≤ T^[j] n →
    j ≤ 8 * (((Finset.range j).filter
      (fun i => T^[i] n % 2 = 0 ∧ T^[i + 1] n % 2 = 1)).card + 1)

end Collatz.S
