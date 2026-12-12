import Collatz.Defs

namespace Collatz.S

/-- Large integers of infinite coefficient stopping time have near-linear orbits, uniformly:
there is a constant `C` such that for every `r ≥ 1` and every `m ≥ max 2 (C · r^60)` whose
coefficient never drops below 1 (`2^k ≤ 3^(oddCount T m k)` for all `k`), the whole orbit of `m`
stays within a factor `1 + 1/r` of its linear model: `r · 2^t · T^[t] m ≤ (r + 1) · 3^(a_t) · m`
for every `t`, where `a_t = oddCount T m t`.
(Route: such `m` diverges (`S0093`), so its orbit is injective and never goes below `m`; the
visit-count lemma of `P/S0048` then bounds `∑ 1/T^[i] m` by `1440 · (15/16)^M` with `32^M ≤ m`,
and the correction product `∏ (1 + 1/(3 T^[i] m))` by `exp(480 · (15/16)^M)`.) -/
def S0190 : Prop :=
  ∃ C : ℕ, ∀ r : ℕ, 0 < r → ∀ m : ℕ, 2 ≤ m → C * r ^ 60 ≤ m →
    (∀ k, 2 ^ k ≤ 3 ^ (oddCount T m k)) →
      ∀ t : ℕ, r * (2 ^ t * T^[t] m) ≤ (r + 1) * (3 ^ (oddCount T m t) * m)

end Collatz.S
