import Collatz.S.S0007
import Collatz.S.S0008
import Collatz.S.S0022
import Collatz.S.S0114
import Collatz.S.S0203

namespace Collatz.S

/-- Bridge: Prefix telescoping + large-n CST + odd-heavy prefixes + short-k CST exclude CST failures with <= 6 switches -/
def S0206 : Prop := Collatz.S.S0114 → Collatz.S.S0008 → Collatz.S.S0007 → Collatz.S.S0022 → Collatz.S.S0203

end Collatz.S
