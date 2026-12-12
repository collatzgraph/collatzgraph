import Collatz.Defs
import Collatz.D.ThreeXPlusD
import Mathlib.Data.Finset.Card

namespace Collatz.S

open Collatz.D

/-- The effective m-cycle bound `S0109` fails uniformly over rationals: for every bound `B`
there are `d` (odd, not divisible by 3), `x` with `x ≥ 2d` (i.e. the rational `x/d ≥ 2`) and a
period `p > 0` with `(T3d d)^[p] x = x` such that the cycle has more than `B` odd steps per
period but exactly one local minimum (exactly one index `i < p` with `(T3d d)^[i] x` even and
`(T3d d)^[i+1] x` odd). Witness family: `d = 2^p - 3^K`, `x = 3^K - 2^K`, `p = ⌈K log₂ 3⌉`. -/
def S0217 : Prop :=
  ∀ B : ℕ, ∃ d x p : ℕ, d % 2 = 1 ∧ d % 3 ≠ 0 ∧ 2 * d ≤ x ∧ 0 < p ∧
    (T3d d)^[p] x = x ∧ B < oddCount (T3d d) x p ∧
    ((Finset.range p).filter
      (fun i => (T3d d)^[i] x % 2 = 0 ∧ (T3d d)^[i + 1] x % 2 = 1)).card = 1

end Collatz.S
