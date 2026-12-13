import Collatz.S.S0267
import Collatz.P.S0142

/-- The proof of S0142 already constructs the dichotomy before imposing
the non-dropping condition on the head. -/
theorem Collatz.P.S0267 : Collatz.S.S0267 :=
  Collatz.P.S0142Aux.tight_or_short
