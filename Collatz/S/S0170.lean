import Collatz.Goal
import Collatz.S.S0002
import Collatz.S.S0074
import Collatz.S.S0166

namespace Collatz.S

/-- Bridge: Kernel VU: finite coefficient stopping time plus S0074 give G -/
def S0170 : Prop := Collatz.S.S0166 → Collatz.S.S0074 → Collatz.S.S0002 → Collatz.S.Goal

end Collatz.S
