import Collatz.S.S0185

theorem Collatz.P.S0185 : Collatz.S.S0185 :=
  fun noCycles finite equivalence dichotomy =>
    dichotomy.1.mpr ⟨noCycles, equivalence.mp finite⟩
