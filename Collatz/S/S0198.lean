import Collatz.S.S0066
import Collatz.S.S0196

namespace Collatz.S

/-- Bridge: Isolated-halving termination gives the 6 mod 8 core -/
def S0198 : Prop := Collatz.S.S0066 → Collatz.S.S0196

end Collatz.S
