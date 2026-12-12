import Collatz.Defs
import Collatz.Known.Defs.Dichotomy

namespace Collatz.S

/-- The cycle half of the Collatz conjecture (one half of `K001`): the only periodic positive
integers of `T` are 1 and 2, i.e. `T` has no nontrivial cycle. -/
def S0182 : Prop := Collatz.Loop.NoNontrivialCycle

end Collatz.S
