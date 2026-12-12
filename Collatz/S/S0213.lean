import Collatz.Defs
import Mathlib.Data.Finset.Card

namespace Collatz.S

/-- Explicit few-run case of the all-length dip `S0069`: if `n > 0`, `3^q < 2^j`
(`q` = number of odd values among `n, …, T^[j-1] n`), `T^[j] n ≥ n`, and the segment has at
most 5 even-to-odd switches (indices `i < j` with `T^[i] n` even and `T^[i+1] n` odd, the same
count as in `S0117`), then some `T^[i] n` with `i < j` is odd and at most `1500000000`. -/
def S0213 : Prop :=
  ∀ n j : ℕ, 0 < n → 3 ^ (oddCount T n j) < 2 ^ j → n ≤ T^[j] n →
    ((Finset.range j).filter
      (fun i => T^[i] n % 2 = 0 ∧ T^[i + 1] n % 2 = 1)).card ≤ 5 →
    ∃ i, i < j ∧ T^[i] n % 2 = 1 ∧ T^[i] n ≤ 1500000000

end Collatz.S
