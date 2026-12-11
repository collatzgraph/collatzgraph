import Collatz.Known.Tasks.T001
import Collatz.S.S0074
import Collatz.S.S0094
import Collatz.S.S0166
import Collatz.S.S0174

namespace Collatz.S

/-- Bridge: S0074 with kernel VU is exactly no-divergence-implies-no-cycle -/
def S0179 : Prop := Collatz.S.S0074 → Collatz.S.S0166 → Collatz.S.S0094 → Collatz.Loop.T001_statement → Collatz.S.S0174

end Collatz.S
