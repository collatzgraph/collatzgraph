import Collatz.S.S0007
import Collatz.S.S0008
import Collatz.S.S0204
import Collatz.S.S0205

namespace Collatz.S

/-- Bridge: Linear telescoping + large-n CST + odd-heavy prefixes give near-linear run count for CST failures -/
def S0207 : Prop := Collatz.S.S0204 → Collatz.S.S0008 → Collatz.S.S0007 → Collatz.S.S0205

end Collatz.S
