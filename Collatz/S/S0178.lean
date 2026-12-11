import Collatz.Known.Tasks.T001
import Collatz.S.S0074
import Collatz.S.S0094
import Collatz.S.S0174

namespace Collatz.S

/-- Bridge: No-divergence-implies-no-cycle gives S0074 -/
def S0178 : Prop := Collatz.S.S0174 → Collatz.S.S0094 → Collatz.Loop.T001_statement → Collatz.S.S0074

end Collatz.S
