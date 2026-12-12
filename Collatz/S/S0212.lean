import Collatz.Defs
import Collatz.D.ThreeXPlusD

namespace Collatz.S

open Collatz.D

/-- The residual CST wall `S0023` fails for rationals with odd denominator: for every bound `B`
there are `d` (odd, not divisible by 3), `x` and `k > B` such that, under the `3x+d` map
`T3d d` (i.e. the Collatz map on the rational `x/d`), `x/d ≥ 2`, `x/d < k^15`, `k` is the
coefficient stopping time of `x` (`3^(a_k) < 2^k` and `2^j ≤ 3^(a_j)` for all `j < k`, where
`a_j` counts odd values among `x, …, (T3d d)^[j-1] x`), and the orbit does not go below `x`
within `k` steps. So these are arbitrarily long CST failures with polynomially small `x/d`. -/
def S0212 : Prop :=
  ∀ B : ℕ, ∃ d x k : ℕ, d % 2 = 1 ∧ d % 3 ≠ 0 ∧ B < k ∧ 2 * d ≤ x ∧ x < d * k ^ 15 ∧
    3 ^ (oddCount (T3d d) x k) < 2 ^ k ∧
    (∀ j, j < k → 2 ^ j ≤ 3 ^ (oddCount (T3d d) x j)) ∧
    (∀ j, j ≤ k → x ≤ (T3d d)^[j] x)

end Collatz.S
