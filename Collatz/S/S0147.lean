import Collatz.Defs

namespace Collatz.S

/-- Finite-horizon quantitative Rozier–Terracol construction: if `m > 0` does not go below
itself during the first `(4m)^20` steps (`m ≤ T^[i] m` for all `i ≤ (4m)^20`), then some
`2^e · m` with `e ≤ j` starts a paradoxical segment of length `j ≤ (4m)^20`:
`3^q < 2^j` (`q` = number of odd values among the first `j` terms of the orbit of `2^e · m`)
and `T^[j] (2^e · m) ≥ 2^e · m`. -/
def S0147 : Prop :=
  ∀ m : ℕ, 0 < m → (∀ i, i ≤ (4 * m) ^ 20 → m ≤ T^[i] m) →
    ∃ e j : ℕ, e ≤ j ∧ j ≤ (4 * m) ^ 20 ∧
      3 ^ (oddCount T (2 ^ e * m) j) < 2 ^ j ∧ 2 ^ e * m ≤ T^[j] (2 ^ e * m)

end Collatz.S
