import Collatz.S.S0026

namespace Collatz.P.S0026Aux

/-- The right endpoint of a block of length 750 fits below the exponential
once the block index reaches 20. -/
private theorem block_bound (q : ℕ) (hq : 20 ≤ q) : 750 * (q + 1) ≤ 2 ^ q := by
  induction q, hq using Nat.le_induction with
  | base => decide
  | succ q _ ih =>
    rw [pow_succ]
    omega

theorem power_bound (k : ℕ) (hk : 100000 < k) : k ^ 750 ≤ 2 ^ k := by
  have hblock := block_bound (k / 750) (by omega)
  have hbase : k ≤ 2 ^ (k / 750) := by omega
  calc
    k ^ 750 ≤ (2 ^ (k / 750)) ^ 750 := Nat.pow_le_pow_left hbase 750
    _ = 2 ^ (k / 750 * 750) := (pow_mul ..).symm
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)

end Collatz.P.S0026Aux

theorem Collatz.P.S0026 : Collatz.S.S0026 := by
  intro hlog n k hn hstop hfirst
  by_cases hk : k ≤ 100000
  · exact Or.inl hk
  · right
    apply (Nat.pow_le_pow_iff_left (by decide : 50 ≠ 0)).mp
    calc
      (k ^ 15) ^ 50 = k ^ (15 * 50) := (pow_mul ..).symm
      _ ≤ 2 ^ k := Collatz.P.S0026Aux.power_bound k (by omega)
      _ ≤ n ^ 50 := hlog n k hn hstop hfirst
