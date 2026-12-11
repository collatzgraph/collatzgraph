import Collatz.Known.Tasks.T003
import Collatz.S.S0173
import Collatz.S.S0174

namespace Collatz.S

/-- Bridge: Weak CST implies the S0074 cross-implication -/
def S0181 : Prop := Collatz.S.S0173 → Collatz.Loop.T003_statement → Collatz.S.S0174

end Collatz.S
