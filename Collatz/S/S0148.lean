import Collatz.Defs

namespace Collatz.S

/-- Bounded head-minimal dip: for every odd `m > 1500000000` and all `e j` with
`j ≤ (4m)^20`, if the segment of length `j` starting at `2^e · m` is paradoxical
(`3^q < 2^j`, `q` = number of odd values among its first `j` terms, and
`T^[j] (2^e m) ≥ 2^e m`), then some odd term `T^[i] (2^e m)` with `i < j` is `< m`.
(This is `S0105` restricted to lengths `j ≤ (4m)^20`.) -/
def S0148 : Prop :=
  ∀ m e j : ℕ, m % 2 = 1 → 1500000000 < m → j ≤ (4 * m) ^ 20 →
    3 ^ (oddCount T (2 ^ e * m) j) < 2 ^ j → 2 ^ e * m ≤ T^[j] (2 ^ e * m) →
    ∃ i, i < j ∧ T^[i] (2 ^ e * m) % 2 = 1 ∧ T^[i] (2 ^ e * m) < m

end Collatz.S
