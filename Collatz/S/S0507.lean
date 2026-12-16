import Collatz.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals

namespace Collatz.S

open BigOperators

/-- Low-level harmonic mass of margin windows (mass form of the margin dip S0252).
For every `r ≥ 1` and all `x j : ℕ`: if the window `x, T x, …, T^[j] x` has pairwise distinct
values, does not drop (`x ≤ T^[j] x`) and has coefficient below `r/(r+1)`
(`(r+1) · 3^q < r · 2^j`, `q = oddCount T x j`), then the reciprocals of its odd values
`T^[t] x` (`t < j`) that lie below `M(r) = 2^600 · r^80` sum to at least `1/r`.
So the slack of such a window is paid by harmonic mass at bounded height, not just by one
low visit, however often the window climbs above `M(r)` and comes back. -/
def S0507 : Prop :=
  ∀ r : ℕ, 0 < r → ∀ x j : ℕ,
    (∀ i i' : ℕ, i < i' → i' ≤ j → T^[i] x ≠ T^[i'] x) →
    x ≤ T^[j] x →
    (r + 1) * 3 ^ (oddCount T x j) < r * 2 ^ j →
    (1 : ℝ) / (r : ℝ) ≤
      ∑ t ∈ (Finset.range j).filter
          (fun t => T^[t] x % 2 = 1 ∧ T^[t] x < 2 ^ 600 * r ^ 80),
        (1 : ℝ) / (T^[t] x : ℝ)

end Collatz.S
