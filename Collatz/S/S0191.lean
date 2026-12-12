import Collatz.Defs

namespace Collatz.S

/-- Zero-one law for integers of infinite coefficient stopping time (uniform `S0097`): there is
a constant `C` such that for every `r ≥ 1`, every `m ≥ max 2 (C · r^60)` with infinite coefficient
stopping time (`2^k ≤ 3^(oddCount T m k)` for all `k`), and EVERY `X ≥ m` (not only large `X`),
the scale `[X, (3/2)(1 + 1/r) X]` contains an orbit point `T^[s] m` that again has infinite
coefficient stopping time. So above the threshold, such integers either do not exist or occur in
every near-3/2 scale from the first one on. Contrapositive: a single scale
`[X, (3/2)(1 + 1/r) X]` in which every integer has finite coefficient stopping time rules out
infinite coefficient stopping time for every integer in `[C · r^60, X]`. -/
def S0191 : Prop :=
  ∃ C : ℕ, ∀ r : ℕ, 0 < r → ∀ m : ℕ, 2 ≤ m → C * r ^ 60 ≤ m →
    (∀ k, 2 ^ k ≤ 3 ^ (oddCount T m k)) →
      ∀ X : ℕ, m ≤ X →
        ∃ s : ℕ, X ≤ T^[s] m ∧ 2 * r * T^[s] m ≤ 3 * (r + 1) * X ∧
          ∀ k : ℕ, 2 ^ k ≤ 3 ^ (oddCount T (T^[s] m) k)

end Collatz.S
