import Collatz.S.S0174
import Collatz.S.S0182

namespace Collatz.S

/-- Bridge: No cycles makes S0174 trivially true -/
def S0187 : Prop := Collatz.S.S0182 → Collatz.S.S0174

end Collatz.S
