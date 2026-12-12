import Collatz.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Collatz.S

/-- Brox (2000), "Collatz cycles with few descents": only finitely many cycles have fewer than
`2 ln K` descents. Stated as: there is a bound `B` such that every `x ≥ 3` lying on a cycle of
*minimal* period `p > 0` with `K` odd steps per period and `m` local minima per period
(indices `i < p` with `T^i x` even and `T^(i+1) x` odd; these are exactly Brox's descents of
the odd-to-odd map) satisfies `x ≤ B` whenever `m < 2 · ln K` (natural logarithm).
Unconditional. -/
def S0218 : Prop :=
  ∃ B : ℕ, ∀ x p : ℕ, 3 ≤ x → 0 < p → T^[p] x = x →
    (∀ i, 0 < i → i < p → T^[i] x ≠ x) →
    ((((Finset.range p).filter
        (fun i => T^[i] x % 2 = 0 ∧ T^[i + 1] x % 2 = 1)).card : ℕ) : ℝ) <
      2 * Real.log (oddCount T x p : ℝ) →
    x ≤ B

end Collatz.S
