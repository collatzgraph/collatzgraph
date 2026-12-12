import Collatz.Defs

namespace Collatz.S

/-- No positive orbit halves only at values `≡ 6 (mod 8)`: for every `n > 0` some iterate
`T^k(n)` is even and not `≡ 6 (mod 8)` (i.e. `≡ 0, 2` or `4 (mod 8)`). -/
def S0196 : Prop :=
  ∀ n : ℕ, 0 < n → ∃ k : ℕ, T^[k] n % 2 = 0 ∧ T^[k] n % 8 ≠ 6

end Collatz.S
