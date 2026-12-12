import Collatz.S.S0178

theorem Collatz.P.S0178 : Collatz.S.S0178 := by
  intro noCycles bounded dichotomy _ finiteStopping
  have allBounded := bounded.mp finiteStopping
  exact dichotomy.1.mpr ⟨noCycles allBounded, allBounded⟩
