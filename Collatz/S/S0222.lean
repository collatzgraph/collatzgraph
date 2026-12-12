import Collatz.S.S0004
import Collatz.S.S0108
import Collatz.S.S0183
import Collatz.S.S0221

namespace Collatz.S

/-- Bridge: Telescoping at the cycle minimum + minimum < p^15 + odd density give the explicit run-count bound -/
def S0222 : Prop := Collatz.S.S0108 → Collatz.S.S0183 → Collatz.S.S0004 → Collatz.S.S0221

end Collatz.S
