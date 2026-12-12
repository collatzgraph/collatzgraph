import Collatz.Defs

namespace Collatz.S

/-- If every even value in the orbit of `n > 0` is `≡ 6 (mod 8)`, then the orbit is unbounded.
(So such an orbit cannot be a cycle; false over ℤ because of the cycle -5 → -7 → -10 → -5.) -/
def S0197 : Prop :=
  ∀ n : ℕ, 0 < n → (∀ k : ℕ, T^[k] n % 2 = 0 → T^[k] n % 8 = 6) →
    ∀ B : ℕ, ∃ k : ℕ, B < T^[k] n

end Collatz.S
