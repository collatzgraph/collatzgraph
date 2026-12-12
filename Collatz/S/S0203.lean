import Collatz.Defs
import Mathlib.Data.Finset.Card

namespace Collatz.S

/-- Explicit, unconditional CST for prefixes with few odd runs (a CST analogue of Steiner /
Simons–de Weger): if `n ≥ 2`, `3^a < 2^k` (`a` = number of odd values among
`n, …, T^[k-1] n`) and the prefix has at most 6 even-to-odd switches (indices `i < k` with
`T^[i] n` even and `T^[i+1] n` odd), then the orbit goes below `n` at some step `j ≤ k`. -/
def S0203 : Prop :=
  ∀ n k : ℕ, 2 ≤ n → 3 ^ (oddCount T n k) < 2 ^ k →
    ((Finset.range k).filter
      (fun i => T^[i] n % 2 = 0 ∧ T^[i + 1] n % 2 = 1)).card ≤ 6 →
    ∃ j, j ≤ k ∧ T^[j] n < n

end Collatz.S
