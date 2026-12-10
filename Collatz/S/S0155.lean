import Collatz.Defs
import Mathlib.Data.Set.Card

namespace Collatz.S

/-- Polynomially many Applegate–Lagarias slow descenders: there are `C > 0` and `D` such that
for every `x`, `x ≤ C · S(x)^D`, where `S(x)` counts the `n` with `0 < n ≤ x` that reach 1 and
satisfy `n^29 · 3^(14k) ≤ 2^(29k)` for every `k` with `T^[k] n = 1`. -/
def S0155 : Prop :=
  ∃ C D : ℕ, 0 < C ∧ ∀ x : ℕ,
    x ≤ C * (Set.ncard {n : ℕ | 0 < n ∧ n ≤ x ∧ Reaches T n 1 ∧
      ∀ k, T^[k] n = 1 → n ^ 29 * 3 ^ (14 * k) ≤ 2 ^ (29 * k)}) ^ D

end Collatz.S
