import Collatz.Defs
import Collatz.D.DropsWithin
import Collatz.S.S0001
import Collatz.S.S0023
import Collatz.S.S0162

namespace Collatz.S

/-- Under the glide-record import `DropsWithin 1500000000 400` (every `2 ≤ n ≤ 1.5·10^9` goes
below itself within 400 steps of `T`), the long-`τ` growth bound `S0023` is equivalent to
Terras's CST `S0001` together with the glide growth bound `S0162`. So `S0023` is exactly
"CST plus a bound on genuine glides"; it is not weaker than CST. -/
def S0163 : Prop :=
  DropsWithin 1500000000 400 → (S0023 ↔ (S0001 ∧ S0162))

end Collatz.S
