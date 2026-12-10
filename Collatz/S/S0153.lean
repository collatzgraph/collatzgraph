import Collatz.Defs

namespace Collatz.S

/-- Slow backward paths from every node: for every `m ≥ 3` with `3 ∤ m` and every `K`,
there are `n` and `k ≥ K` with `T^[k] n = m` such that at least about 14/29 of the `k` steps
are odd: `14 · k ≤ 29 · oddCount T n k + 86`. (The Applegate–Lagarias phenomenon rooted at an
arbitrary node instead of at 1.) -/
def S0153 : Prop :=
  ∀ m : ℕ, 3 ≤ m → m % 3 ≠ 0 → ∀ K : ℕ, ∃ n k : ℕ,
    K ≤ k ∧ T^[k] n = m ∧ 14 * k ≤ 29 * oddCount T n k + 86

end Collatz.S
