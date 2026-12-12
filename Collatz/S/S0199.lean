import Collatz.Defs

namespace Collatz.S

/-- Finitely many non-dipping paradoxical heads: there is a bound `B` such that for every odd `m > B` and all
`e j`, if the segment of length `j` starting at `2^e · m` is paradoxical (`3^q < 2^j`, where
`q` = number of odd values among its first `j` terms, and `T^[j] (2^e m) ≥ 2^e m`), then some
odd term `T^[i] (2^e m)` with `i < j` is strictly smaller than `m`.
(The head-minimal dip `S0105` with an unspecified threshold instead of `1.5·10^9`.) -/
def S0199 : Prop :=
  ∃ B : ℕ, ∀ m e j : ℕ, m % 2 = 1 → B < m →
    3 ^ (oddCount T (2 ^ e * m) j) < 2 ^ j → 2 ^ e * m ≤ T^[j] (2 ^ e * m) →
    ∃ i, i < j ∧ T^[i] (2 ^ e * m) % 2 = 1 ∧ T^[i] (2 ^ e * m) < m

end Collatz.S
