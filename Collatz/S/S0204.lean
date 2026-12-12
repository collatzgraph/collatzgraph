import Collatz.Defs
import Mathlib.Data.Finset.Card

namespace Collatz.S

/-- Linear telescoping conjecture (single-exponential strengthening of `S0114`): for every `n`
and every prefix length `k`, the number `a` of odd values among `n, …, T^[k-1] n` satisfies
`2^a ≤ (n+1)^(m+1)`, i.e. `a ≤ (m+1) · log₂(n+1)`, where `m` counts the indices `i < k` with
`T^[i] n` even and `T^[i+1] n` odd (same count as in `S0114`). -/
def S0204 : Prop :=
  ∀ n k : ℕ,
    2 ^ (oddCount T n k) ≤
      (n + 1) ^ (((Finset.range k).filter
        (fun i => T^[i] n % 2 = 0 ∧ T^[i + 1] n % 2 = 1)).card + 1)

end Collatz.S
