import Collatz.S.S0042

namespace Collatz.P.S0042Aux

/-- While `m + a < x`, the factor `m + (a + 1)` absorbs the growth from
replacing each of the `a + 1` factors `x` by `x + 1`. -/
private theorem power_bound (x m a : ℕ) (ha : m + a < x) :
    (x + 1) ^ (a + 1) * m < x ^ (a + 1) * (m + (a + 1)) := by
  induction a with
  | zero =>
    simp only [zero_add, pow_one] at *
    nlinarith
  | succ a ih =>
    have prev := ih (by omega)
    have step : (m + (a + 1)) * (x + 1) ≤ x * (m + (a + 1 + 1)) := by
      nlinarith
    calc
      (x + 1) ^ (a + 1 + 1) * m = ((x + 1) ^ (a + 1) * m) * (x + 1) := by
        rw [pow_succ (x + 1) (a + 1)]
        ac_rfl
      _ < (x ^ (a + 1) * (m + (a + 1))) * (x + 1) :=
        Nat.mul_lt_mul_of_pos_right prev (by omega)
      _ = x ^ (a + 1) * ((m + (a + 1)) * (x + 1)) := Nat.mul_assoc ..
      _ ≤ x ^ (a + 1) * (x * (m + (a + 1 + 1))) := Nat.mul_le_mul_left _ step
      _ = x ^ (a + 1 + 1) * (m + (a + 1 + 1)) := by rw [pow_succ x (a + 1), Nat.mul_assoc]

end Collatz.P.S0042Aux

theorem Collatz.P.S0042 : Collatz.S.S0042 := by
  intro hbound n a k _ hk hpow hfail
  have hak : a ≤ k := by
    by_contra! h
    exact hpow.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) h.le).trans
      (Nat.pow_le_pow_left (by decide : 2 ≤ 3) a))
  by_contra! hn
  cases a with
  | zero => simp_all
  | succ a =>
    have strict := Collatz.P.S0042Aux.power_bound (3 * n) 4400000000 a (by omega)
    have linear := hbound (a + 1) k hk hpow
    apply strict.not_ge
    calc
      (3 * n) ^ (a + 1) * (4400000000 + (a + 1)) =
          (3 ^ (a + 1) * (4400000000 + (a + 1))) * n ^ (a + 1) := by
            rw [mul_pow]
            ac_rfl
      _ ≤ (2 ^ k * 4400000000) * n ^ (a + 1) := Nat.mul_le_mul_right _ linear
      _ = (2 ^ k * n ^ (a + 1)) * 4400000000 := by ac_rfl
      _ ≤ (3 * n + 1) ^ (a + 1) * 4400000000 := Nat.mul_le_mul_right _ hfail
