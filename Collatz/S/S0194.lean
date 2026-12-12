import Collatz.Defs

namespace Collatz.S

/-- Approximate form of `S0175`, uniform in the starting point: there is a constant `C` such
that for every `r ≥ 1` and every `ρ ≥ max 2 (C · r^60)` whose orbit is unbounded and never goes
below `ρ` (`ρ ≤ T^[j] ρ` for all `j`), some orbit point `T^[s] ρ` has infinite coefficient
stopping time (`2^k ≤ 3^(oddCount T (T^[s] ρ) k)` for all `k`) and satisfies
`r · T^[s] ρ ≤ (r + 1) · ρ`, i.e. lies in `[ρ, (1 + 1/r) ρ]`.
(Route: `S0131` with floor `ρ` bounds the correction product `2^t T^[t] ρ / (3^(a_t) ρ)` by
`exp(480 (15/16)^m) ≤ 1 + 1/r` where `32^m ≤ ρ`; take `s` = argmin over all `t` of
`3^(a_t) / 2^t`, which exists because the orbit tends to infinity.) -/
def S0194 : Prop :=
  ∃ C : ℕ, ∀ r : ℕ, 0 < r → ∀ ρ : ℕ, 2 ≤ ρ → C * r ^ 60 ≤ ρ →
    (∀ B : ℕ, ∃ j, B < T^[j] ρ) → (∀ j, ρ ≤ T^[j] ρ) →
      ∃ s : ℕ, r * T^[s] ρ ≤ (r + 1) * ρ ∧ ∀ k : ℕ, 2 ^ k ≤ 3 ^ (oddCount T (T^[s] ρ) k)

end Collatz.S
