import Collatz.S.S0025

open Collatz

/-- Take the least `k₀ ≤ k` with `3^(a_{k₀}) < 2^{k₀}` (the coefficient stopping time).
By `S0023`, `k₀ ≤ 100000` (use `S0022`) or `k₀^15 ≤ n` (use `S0008`, since `k₀ ≥ 1`). -/
theorem Collatz.P.S0025 : Collatz.S.S0025 := by
  intro h22 h08 h23 n k hn hk
  classical
  have hex : ∃ k', 3 ^ (oddCount T n k') < 2 ^ k' := ⟨k, hk⟩
  set k0 := Nat.find hex with hk0
  have hk0spec : 3 ^ (oddCount T n k0) < 2 ^ k0 := Nat.find_spec hex
  have hk0le : k0 ≤ k := Nat.find_min' hex hk
  have hmin : ∀ j, j < k0 → 2 ^ j ≤ 3 ^ (oddCount T n j) := by
    intro j hj
    exact not_lt.mp (Nat.find_min hex hj)
  have hk0pos : 1 ≤ k0 := by
    rcases Nat.eq_zero_or_pos k0 with h | h
    · rw [h] at hk0spec
      simp [oddCount] at hk0spec
    · exact h
  rcases h23 n k0 hn hk0spec hmin with hsmall | hlarge
  · obtain ⟨j, hj, hjlt⟩ := h22 n k0 hn hsmall hk0spec
    exact ⟨j, le_trans hj hk0le, hjlt⟩
  · obtain ⟨j, hj, hjlt⟩ := h08 n k0 hn hk0pos hlarge hk0spec
    exact ⟨j, le_trans hj hk0le, hjlt⟩
