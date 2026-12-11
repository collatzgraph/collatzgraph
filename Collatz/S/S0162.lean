import Collatz.Defs

namespace Collatz.S

/-- Glide growth bound: if `n ≥ 2` first goes below itself at step `k` of `T`
(`T^[k] n < n` and `n ≤ T^[j] n` for all `j < k`, i.e. the stopping time / glide of `n` is `k`),
then `k ≤ 100000` or `k^15 ≤ n`. Long glides occur only from polynomially large starts.
(Does not assert that the orbit drops at all.) -/
def S0162 : Prop :=
  ∀ n k : ℕ, 2 ≤ n → T^[k] n < n → (∀ j, j < k → n ≤ T^[j] n) →
    k ≤ 100000 ∨ k ^ 15 ≤ n

end Collatz.S
