import Collatz.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals

namespace Collatz.S

open BigOperators

/-- Harmonic bound for every repetition-free orbit segment (no divergence hypothesis).
For all `n m N : ℕ`: if the values `T^[t] n` for `t < N` are pairwise distinct and all at
least `32^m`, then `∑_{t<N} 1 / T^[t] n ≤ 1440 · (15/16)^m`.
(Same shell argument as `P/S0131`; the low-odd-count injection `j ↦ j + 5k` may leave the
segment for at most `5k` indices of shell `k`, and `2·27^k + 5k + 30^k ≤ 3·30^k` for `k ≥ 1`.) -/
def S0223 : Prop :=
  ∀ n m N : ℕ, (∀ i j : ℕ, i < j → j < N → T^[i] n ≠ T^[j] n) →
    (∀ t : ℕ, t < N → 32 ^ m ≤ T^[t] n) →
      ∑ t ∈ Finset.range N, (1 : ℝ) / (T^[t] n : ℝ) ≤ 1440 * (15 / 16 : ℝ) ^ m

end Collatz.S
