import Collatz.S.S0151

namespace Collatz.P.S0151Aux

/-- For `m > 1.5e9`, `(4m)^20 < m^25`. -/
theorem pow_gap (m : ℕ) (hm : 1500000000 < m) : (4 * m) ^ 20 < m ^ 25 := by
  have h5 : 4 ^ 20 < m ^ 5 :=
    calc (4 : ℕ) ^ 20 < 1500000000 ^ 5 := by norm_num
      _ < m ^ 5 := Nat.pow_lt_pow_left hm (by norm_num)
  have hpos : 0 < m ^ 20 := by positivity
  calc (4 * m) ^ 20 = 4 ^ 20 * m ^ 20 := by rw [mul_pow]
    _ < m ^ 5 * m ^ 20 := Nat.mul_lt_mul_of_pos_right h5 hpos
    _ = m ^ 25 := by ring

end Collatz.P.S0151Aux

theorem Collatz.P.S0151 : Collatz.S.S0151 := by
  intro h78 m e j _ hbig hj hpar hle
  have hn : 0 < 2 ^ e * m := by positivity
  obtain ⟨i, hi, hodd, hcase⟩ := h78 (2 ^ e * m) j hn hpar hle
  refine ⟨i, hi, hodd, ?_⟩
  rcases hcase with h | h
  · exact lt_of_le_of_lt h hbig
  · by_contra hc'
    have hc := not_lt.mp hc'
    have h1 : m ^ 25 ≤ (Collatz.T^[i] (2 ^ e * m)) ^ 25 := Nat.pow_le_pow_left hc 25
    have h2 := Collatz.P.S0151Aux.pow_gap m hbig
    exact absurd (lt_of_le_of_lt (h1.trans (h.trans hj)) h2) (lt_irrefl _)
