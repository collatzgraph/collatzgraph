import Collatz.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace Collatz.S

/-- Sharp telescoping lemma (Hercher's closed form, base `δ = log₂ 3` instead of `2`):
every element `x ≥ 3` of a cycle of period `p > 0` with `K` odd steps and `m` local minima over
that period (indices `i < p` with `T^i x` even and `T^(i+1) x` odd, as in `S0020`/`S0108`)
satisfies `(δ - 1) · K ≤ (δ^m - 1) · log₂ (x + 1)`. Unconditional; sharpens `S0108`
(`2^K ≤ (x+1)^(2^m)`). -/
def S0219 : Prop :=
  ∀ x p : ℕ, 3 ≤ x → 0 < p → T^[p] x = x →
    (Real.logb 2 3 - 1) * (oddCount T x p : ℝ) ≤
      (Real.logb 2 3 ^ ((Finset.range p).filter
          (fun i => T^[i] x % 2 = 0 ∧ T^[i + 1] x % 2 = 1)).card - 1) *
        Real.logb 2 ((x : ℝ) + 1)

end Collatz.S
