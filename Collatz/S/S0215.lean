import Collatz.S.S0052
import Collatz.S.S0070
import Collatz.S.S0114
import Collatz.S.S0213

namespace Collatz.S

/-- Bridge: Short-segment dip + all-length dip + prefix telescoping exclude few-run paradoxical counterexamples -/
def S0215 : Prop := Collatz.S.S0052 → Collatz.S.S0070 → Collatz.S.S0114 → Collatz.S.S0213

end Collatz.S
