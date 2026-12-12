import Collatz.Defs

namespace Collatz.S

/-- Every nontrivial cycle is long compared to its minimum: if `m > 0` is periodic
(`T^[p] m = m`, `p > 0`) and `m` is the minimum of its orbit (`m ≤ T^[j] m` for all `j`),
then either `m = 1` or the period satisfies `100000 < p` and `m < p^15`.
(Unconditional corollary of the S0095 argument with S0022 and S0008 in place of S0001.) -/
def S0183 : Prop :=
  ∀ m p : ℕ, 0 < m → 0 < p → T^[p] m = m → (∀ j, m ≤ T^[j] m) →
    m = 1 ∨ (100000 < p ∧ m < p ^ 15)

end Collatz.S
