import Collatz.Goal
import Collatz.Known.Tasks.T001
import Collatz.S.S0002
import Collatz.S.S0173

namespace Collatz.S

/-- Bridge: Weak CST plus finite coefficient stopping time give G -/
def S0176 : Prop := Collatz.S.S0173 → Collatz.S.S0002 → Collatz.Loop.T001_statement → Collatz.S.Goal

end Collatz.S
