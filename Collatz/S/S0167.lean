import Collatz.Goal
import Collatz.S.S0078
import Collatz.S.S0079
import Collatz.S.S0166

namespace Collatz.S

/-- Bridge: Kernel VU makes the polynomial-dip route unconditional -/
def S0167 : Prop := Collatz.S.S0166 → Collatz.S.S0079 → Collatz.S.S0078 → Collatz.S.Goal

end Collatz.S
