import Collatz.Goal
import Collatz.S.S0073
import Collatz.S.S0143
import Collatz.S.S0144
import Collatz.S.S0166

namespace Collatz.S

/-- Bridge: Kernel VU makes the tight RT route unconditional -/
def S0169 : Prop := Collatz.S.S0166 → Collatz.S.S0144 → Collatz.S.S0073 → Collatz.S.S0143 → Collatz.S.Goal

end Collatz.S
