import Collatz.Defs
import Mathlib.Data.Finset.Card

namespace Collatz.S

/-- Explicit, unconditional run-count bound for every nontrivial cycle, stated in terms of the
period: if `x ≥ 3`, `T^[p] x = x` and `p > 0`, and `m` is the number of local minima over that
period (indices `i < p` with `T^i x` even and `T^(i+1) x` odd, as in `S0020`/`S0108`/`S0122`),
then `2^(5p) ≤ p^(120 · 2^m)`, i.e. `5p ≤ 120 · 2^m · log₂ p`. (Expected route: `S0108` at the
cycle minimum `y`, `y < p^15` from `S0183`, `8K > 5p` from `S0004`, and invariance of `m`
under rotation of the cycle.) -/
def S0221 : Prop :=
  ∀ x p : ℕ, 3 ≤ x → 0 < p → T^[p] x = x →
    2 ^ (5 * p) ≤
      p ^ (120 * 2 ^ ((Finset.range p).filter
        (fun i => T^[i] x % 2 = 0 ∧ T^[i + 1] x % 2 = 1)).card)

end Collatz.S
