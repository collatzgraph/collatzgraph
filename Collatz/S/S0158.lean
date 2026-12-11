import Collatz.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Nat

namespace Collatz.S

open Classical in
/-- Every `T`-invariant set of positive integers has a logarithmic density: if `A` satisfies
`A n ↔ A (T n)` for all `n > 0`, then the ratio
`(∑_{n ∈ [1,x], A n} 1/n) / (∑_{n ∈ [1,x]} 1/n)` converges to some real `d` as `x → ∞`
(stated in ε-form, with the ratio cleared of its positive denominator). -/
def S0158 : Prop :=
  ∀ A : ℕ → Prop, (∀ n, 0 < n → (A n ↔ A (T n))) →
    ∃ d : ℝ, ∀ ε : ℝ, 0 < ε → ∃ X : ℕ, ∀ x, X ≤ x →
      |(∑ n ∈ Finset.Icc 1 x, (if A n then (1 : ℝ) / n else 0))
          - d * ∑ n ∈ Finset.Icc 1 x, (1 : ℝ) / n|
        ≤ ε * ∑ n ∈ Finset.Icc 1 x, (1 : ℝ) / n

end Collatz.S
