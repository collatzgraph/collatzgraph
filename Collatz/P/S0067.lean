import Collatz.S.S0067

theorem Collatz.P.S0067 : Collatz.S.S0067 := by
  intro reaches_one n hn
  obtain ⟨k, hk⟩ := reaches_one n hn
  exact ⟨k, Or.inl hk⟩
