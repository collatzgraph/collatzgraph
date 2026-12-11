import Collatz.Defs
import Mathlib.Data.Set.Card

namespace Collatz.S

/-- Divergent starting points are either absent or polynomially many: if some `n0 > 0` has an
unbounded `T`-orbit, then there is `C > 0` such that for every `x ≥ n0`,
`x ≤ C · D(x)^3`, where `D(x)` is the number of `n` with `0 < n ≤ x` whose orbit is unbounded.
(Route: every `n` reaching a point of a divergent orbit diverges; run the backward-tree count of
`K015`/`T015` from an odd orbit point `a ≢ 0 mod 3`, `a ≥ 5`, using that a divergent orbit has
no periodic points in place of "reaches 1".) -/
def S0171 : Prop :=
  ∀ n0 : ℕ, 0 < n0 → (∀ B : ℕ, ∃ j, B < T^[j] n0) →
    ∃ C : ℕ, 0 < C ∧ ∀ x : ℕ, n0 ≤ x →
      x ≤ C * (Set.ncard {n : ℕ | 0 < n ∧ n ≤ x ∧ ∀ B : ℕ, ∃ j, B < T^[j] n}) ^ 3

end Collatz.S
