import Collatz.Defs

namespace Collatz.S

/-- Infinite-coefficient-stopping-time points shadow the future minimum of a divergent orbit:
if the orbit of `n > 0` is unbounded, then for every `r ≥ 1` there is `t0` such that for every
`t ≥ t0` some later orbit point `T^[s] n` (`s ≥ t`) has infinite coefficient stopping time
(`2^k ≤ 3^(oddCount T (T^[s] n) k)` for all `k`) and is at most `(1 + 1/r)` times every orbit
value from time `t` on: `r · T^[s] n ≤ (r + 1) · T^[t'] n` for all `t' ≥ t`.
(Route: the argmin argument of `P/S0098`, started at the time of the future minimum of the
orbit after `t` instead of at the last visit below a level `X`.) -/
def S0193 : Prop :=
  ∀ n : ℕ, 0 < n → (∀ B : ℕ, ∃ j, B < T^[j] n) →
    ∀ r : ℕ, 0 < r → ∃ t0 : ℕ, ∀ t : ℕ, t0 ≤ t →
      ∃ s : ℕ, t ≤ s ∧ (∀ k : ℕ, 2 ^ k ≤ 3 ^ (oddCount T (T^[s] n) k)) ∧
        ∀ t' : ℕ, t ≤ t' → r * T^[s] n ≤ (r + 1) * T^[t'] n

end Collatz.S
