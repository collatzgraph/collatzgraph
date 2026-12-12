import Collatz.Defs

namespace Collatz.D

/-- The `3x+d` shortcut map (Lagarias's `3x+k` family): `n/2` for even `n`, `(3n+d)/2` for odd
`n`. For odd `d` coprime to 3, its integer orbits are exactly the orbits of the rationals
`n/d` under the ordinary Collatz map `T`, so it models `T` on rationals with odd denominator. -/
def T3d (d n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + d) / 2

end Collatz.D
