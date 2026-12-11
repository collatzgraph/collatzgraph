import Collatz.Defs

namespace Collatz.S

/-- Weak (finiteness) form of Terras's Coefficient Stopping Time Conjecture: for every `n ≥ 2`,
`n` has a finite coefficient stopping time (some `k` with `3^a < 2^k`, `a` = number of odd values
among `n, …, T^[k-1] n`) if and only if its orbit eventually drops below `n`. Unlike `S0001` it
does not require the drop to happen by step `k`. (The direction "drop → finite coefficient
stopping time" is elementary: coefficient `≥ 1` up to `k` forces `T^[k] n ≥ n`.) -/
def S0173 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ((∃ k, 3 ^ (oddCount T n k) < 2 ^ k) ↔ ∃ j, T^[j] n < n)

end Collatz.S
