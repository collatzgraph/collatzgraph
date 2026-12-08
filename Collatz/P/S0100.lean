import Collatz.S.S0100

theorem Collatz.P.S0100 : Collatz.S.S0100 := by
  rintro density ⟨r, hr, clean⟩ n hn
  by_contra! unbounded
  obtain ⟨threshold, dense⟩ := density n hn unbounded r hr
  obtain ⟨X, hX, finiteCross⟩ := clean threshold
  obtain ⟨s, lo, hi, never⟩ := dense X hX
  obtain ⟨k, cross⟩ := finiteCross _ lo hi
  exact (never k).not_gt cross
