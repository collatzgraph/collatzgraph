import Collatz.Defs
import Collatz.Goal
import Collatz.S.S0149

namespace Collatz.S

/-- Polynomial stopping time above `1.5e9` plus verification up to `1.5e9` give the Goal:
if every `1 ≤ n ≤ 1500000000` reaches 1 and `S0149` holds, every positive integer reaches 1. -/
def S0150 : Prop :=
  VerifiedUpTo 1500000000 → S0149 → Goal

end Collatz.S
