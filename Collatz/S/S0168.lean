import Collatz.Goal
import Collatz.S.S0149
import Collatz.S.S0150
import Collatz.S.S0166

namespace Collatz.S

/-- Bridge: Kernel VU makes the polynomial-stopping-time route unconditional -/
def S0168 : Prop := Collatz.S.S0166 → Collatz.S.S0150 → Collatz.S.S0149 → Collatz.S.Goal

end Collatz.S
