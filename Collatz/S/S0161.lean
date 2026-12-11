import Collatz.Defs
import Collatz.D.DropsWithin

namespace Collatz.S

/-- Drop certificates never cover a full residue system: if `N ≥ 3` and every `2 ≤ n ≤ N`
drops below itself within `L` steps of `T` (`DropsWithin N L`), then `N < 2^L`.
(Witness: `n = 2^m - 1 ≤ N` with `m ≥ 2` satisfies `T^[i] n = 3^i 2^(m-i) - 1 ≥ n` for `i ≤ m`,
so it needs more than `m` steps.) -/
def S0161 : Prop :=
  ∀ N L : ℕ, 3 ≤ N → DropsWithin N L → N < 2 ^ L

end Collatz.S
