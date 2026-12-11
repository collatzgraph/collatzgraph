import Collatz.Defs

namespace Collatz.S

/-- Kernel-checked verification range: every `1 ≤ n ≤ 1500000000` reaches 1 under `T`.
(Follows from the kernel certificate `Collatz.P.S0022Aux.drops_1500000000_400 :
DropsWithin 1500000000 400` in `Collatz.P.S0022` together with `S0091`.) -/
def S0166 : Prop := VerifiedUpTo 1500000000

end Collatz.S
