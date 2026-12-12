import Collatz.Defs

namespace Collatz.S

/-- Divergence by an explicit parity threshold: for `n > 0`, the orbit of `n` is unbounded
if and only if `2^t ≤ 2^693 · n · 3^(a_t)` for every `t` (`a_t` = number of odd values among
`n, …, T^[t-1] n`). So `n` diverges exactly when its parity walk `a_t log 3 - t log 2` never goes
below `-log n - 693 log 2`. This is a closed condition on the parity vector with a threshold that
depends only on `n`. -/
def S0225 : Prop :=
  ∀ n : ℕ, 0 < n →
    ((∀ B : ℕ, ∃ j, B < T^[j] n) ↔ ∀ t : ℕ, 2 ^ t ≤ 2 ^ 693 * n * 3 ^ (oddCount T n t))

end Collatz.S
