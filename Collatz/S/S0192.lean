import Collatz.S.S0093
import Collatz.S.S0190
import Collatz.S.S0191

namespace Collatz.S

/-- Bridge: Uniform near-linearity plus infinite-tau-diverges give the uniform zero-one law -/
def S0192 : Prop := Collatz.S.S0190 → Collatz.S.S0093 → Collatz.S.S0191

end Collatz.S
