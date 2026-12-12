import Collatz.Known.Tasks.T010
import Collatz.S.S0224
import Collatz.S.S0225

namespace Collatz.S

/-- Bridge: Repeat certificate plus K010 give the explicit-threshold divergence criterion -/
def S0228 : Prop := Collatz.S.S0224 → Collatz.Loop.T010_statement → Collatz.S.S0225

end Collatz.S
