import Collatz.Defs

namespace Collatz.S

/-- Record lows of divergent orbits have infinite coefficient stopping time: if `n ≥ 2` has an
unbounded orbit and the orbit never goes below `n` (`n ≤ T^[j] n` for every `j`), then
`2^k ≤ 3^a` for every `k` (`a` = number of odd values among `n, …, T^[k-1] n`). -/
def S0175 : Prop :=
  ∀ n : ℕ, 2 ≤ n → (∀ B : ℕ, ∃ j, B < T^[j] n) → (∀ j, n ≤ T^[j] n) →
    ∀ k, 2 ^ k ≤ 3 ^ (oddCount T n k)

end Collatz.S
