import Collatz.Defs
import Collatz.Known.Defs.Dichotomy

namespace Collatz.S

/-- No divergent orbits implies no nontrivial cycles: if every positive integer has a bounded
`T`-orbit, then the only periodic positive integers are 1 and 2. (By `S0094`, `S0166` and `K001`
this is equivalent to `S0074`.) -/
def S0174 : Prop := Collatz.Loop.NoDivergent → Collatz.Loop.NoNontrivialCycle

end Collatz.S
