import Collatz.Goal
import Collatz.Known.Tasks.T001
import Collatz.S.S0002
import Collatz.S.S0094
import Collatz.S.S0182

namespace Collatz.S

/-- Bridge: No cycles plus finite coefficient stopping time give G -/
def S0185 : Prop := Collatz.S.S0182 → Collatz.S.S0002 → Collatz.S.S0094 → Collatz.Loop.T001_statement → Collatz.S.Goal

end Collatz.S
