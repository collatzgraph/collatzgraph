import Collatz.S.S0008
import Collatz.S.S0022
import Collatz.S.S0183

namespace Collatz.S

/-- Bridge: Short-k and large-n CST give the cycle-length bound -/
def S0188 : Prop := Collatz.S.S0022 → Collatz.S.S0008 → Collatz.S.S0183

end Collatz.S
