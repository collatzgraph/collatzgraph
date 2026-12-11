import Collatz.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Nat

namespace Collatz.S

open Classical in
/-- Logarithmically almost all positive integers reach 1: for every `ε > 0`, eventually the
`1/n`-weighted share of those `n ∈ [1, x]` whose `T`-orbit never hits 1 is at most `ε`. -/
def S0156 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ X : ℕ, ∀ x, X ≤ x →
    (∑ n ∈ Finset.Icc 1 x, (if ¬ Reaches T n 1 then (1 : ℝ) / n else 0))
      ≤ ε * ∑ n ∈ Finset.Icc 1 x, (1 : ℝ) / n

end Collatz.S
