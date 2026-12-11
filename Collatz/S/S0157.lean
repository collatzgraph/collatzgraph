import Collatz.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Nat

namespace Collatz.S

open Classical in
/-- Every fibre of the orbit minimum above 1 is logarithmically thin: for each `m ≥ 2`, the set
of `n` whose `T`-orbit hits `m` and never goes below `m` (i.e. `Col_min(n) = m`) has
logarithmic density 0, stated as its `1/n`-weighted share of `[1, x]` tending to 0.
(Such a fibre is nonempty only if `m` is a counterexample to the Goal that never drops
below itself.) -/
def S0157 : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ ε : ℝ, 0 < ε → ∃ X : ℕ, ∀ x, X ≤ x →
    (∑ n ∈ Finset.Icc 1 x,
        (if (Reaches T n m ∧ ∀ k, m ≤ T^[k] n) then (1 : ℝ) / n else 0))
      ≤ ε * ∑ n ∈ Finset.Icc 1 x, (1 : ℝ) / n

end Collatz.S
