import Collatz.Goal
import Collatz.S.S0182
import Collatz.S.S0199

namespace Collatz.S

/-- Bridge: Bad-head finiteness plus no cycles gives Collatz -/
def S0201 : Prop := Collatz.S.S0199 → Collatz.S.S0182 → Collatz.S.Goal

end Collatz.S
