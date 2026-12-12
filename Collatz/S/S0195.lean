import Collatz.D.MixedSRS

namespace Collatz.S

open Collatz.D.MixedSRS

/-- Mirror of S0101: halving allowed only for values `≡ 6 (mod 8)`, via the rule
`ttf⊳ → tt⊳`, together with the 3x-1 odd rule `t⊳ → 1⊳` (the 3x-1 twin world).
This twin system `𝒜 ∪ ℬ ∪ {ttf⊳ → tt⊳, t⊳ → 1⊳}` is terminating: in the 3x-1 world
a halved value `E/2 ≡ 3 (mod 4)` takes exactly one odd step, so the next even value is
`(3E-2)/4 < E`. -/
def S0195 : Prop :=
  Terminating (rulesA ++ rulesB ++
      [([Sym.t, Sym.t, Sym.f, Sym.R], [Sym.t, Sym.t, Sym.R]), ([Sym.t, Sym.R], [Sym.d1, Sym.R])])

end Collatz.S
