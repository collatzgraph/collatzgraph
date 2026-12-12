import Collatz.S.S0004
import Collatz.S.S0035
import Collatz.S.S0218
import Collatz.S.S0219

namespace Collatz.S

/-- Bridge: Sharp telescoping + Rhin + odd density give Brox's uniform finiteness -/
def S0220 : Prop := Collatz.S.S0219 → Collatz.S.S0035 → Collatz.S.S0004 → Collatz.S.S0218

end Collatz.S
