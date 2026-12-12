import Collatz.Defs

namespace Collatz.S

/-- Parity certificate of a repeat: for every `n > 0` and every `t`, if
`2^693 · n · 3^(a_t) < 2^t` (with `a_t` the number of odd values among `n, …, T^[t-1] n`),
then the orbit of `n` has already repeated a value by time `t`: `T^[i] n = T^[j] n` for some
`i < j ≤ t`. (If not, the segment is repetition-free, the correction product
`∏ (1 + 1/(3 T^[i] n)) = 2^t T^[t] n / (3^(a_t) n)` is at most `exp(1440/3) < 2^693`, and
`T^[t] n ≥ 1`.) -/
def S0224 : Prop :=
  ∀ n t : ℕ, 0 < n → 2 ^ 693 * n * 3 ^ (oddCount T n t) < 2 ^ t →
    ∃ i j : ℕ, i < j ∧ j ≤ t ∧ T^[i] n = T^[j] n

end Collatz.S
