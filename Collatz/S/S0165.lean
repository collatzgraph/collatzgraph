import Collatz.S.S0001
import Collatz.S.S0023
import Collatz.S.S0162

namespace Collatz.S

/-- Bridge: S0023 plus CST give the glide growth bound -/
def S0165 : Prop := Collatz.S.S0001 → Collatz.S.S0023 → Collatz.S.S0162

end Collatz.S
