import Collatz.S.S0001
import Collatz.S.S0023
import Collatz.S.S0162

namespace Collatz.S

/-- Bridge: CST plus glide growth bound give S0023 -/
def S0164 : Prop := Collatz.S.S0001 → Collatz.S.S0162 → Collatz.S.S0023

end Collatz.S
