import Collatz.S.S0173
import Collatz.S.S0175
import Collatz.S.S0182

namespace Collatz.S

/-- Bridge: No cycles plus the divergent-record-low statement give weak CST -/
def S0186 : Prop := Collatz.S.S0182 → Collatz.S.S0175 → Collatz.S.S0173

end Collatz.S
