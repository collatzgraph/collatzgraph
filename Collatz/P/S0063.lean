import Collatz.S.S0063

theorem Collatz.P.S0063 : Collatz.S.S0063 := by
  intro hclosed hgap n a k hn hk hlt hprod
  let d := 2 ^ k - 3 ^ a
  have hd : 0 < d := Nat.sub_pos_of_lt hlt
  have hscaled : (3 * n) * d ≤ (92000 * a) * d := calc
    _ ≤ a * 2 ^ k := hclosed n a k hn hlt hprod
    _ ≤ a * (92000 * d) := Nat.mul_le_mul_left a (hgap k a hk hlt)
    _ = _ := by ac_rfl
  have := Nat.le_of_mul_le_mul_right hscaled hd
  omega
