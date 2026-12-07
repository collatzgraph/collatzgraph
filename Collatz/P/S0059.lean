import Collatz.S.S0059

namespace Collatz.P.S0059Aux

/-- The integer form of (1-1/(x+1))^a ≥ 1-a/(x+1). -/
private theorem bernoulli (x a : ℕ) (ha : a ≤ x + 1) :
    (x + 1) ^ a * (x + 1 - a) ≤ x ^ a * (x + 1) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have prev := ih (by omega)
    let d := x + 1 - (a + 1)
    have hnext : x + 1 - a = d + 1 := by dsimp [d]; omega
    have hd : d ≤ x := by dsimp [d]; omega
    have step : (x + 1) * d ≤ (x + 1 - a) * x := by rw [hnext]; nlinarith
    calc
      _ = (x + 1) ^ a * ((x + 1) * d) := by rw [pow_succ, Nat.mul_assoc]
      _ ≤ (x + 1) ^ a * ((x + 1 - a) * x) := Nat.mul_le_mul_left _ step
      _ = ((x + 1) ^ a * (x + 1 - a)) * x := (Nat.mul_assoc ..).symm
      _ ≤ (x ^ a * (x + 1)) * x := Nat.mul_le_mul_right _ prev
      _ = _ := by rw [pow_succ]; ac_rfl

end Collatz.P.S0059Aux

theorem Collatz.P.S0059 : Collatz.S.S0059 := by
  intro hgap n a k hn hk hcoeff hprod
  by_contra! hnlarge
  let d := 3 * n + 1 - a
  have hbern := Collatz.P.S0059Aux.bernoulli (3 * n) a (by omega)
  have hscaled : (2 ^ k * d) * n ^ a ≤ (3 ^ a * (3 * n + 1)) * n ^ a := calc
    _ = (2 ^ k * n ^ a) * d := by ac_rfl
    _ ≤ (3 * n + 1) ^ a * d := Nat.mul_le_mul_right _ hprod
    _ ≤ (3 * n) ^ a * (3 * n + 1) := hbern
    _ = _ := by rw [mul_pow]; ac_rfl
  have hlin := Nat.le_of_mul_le_mul_right hscaled (pow_pos hn a)
  have hgap' := hgap k a hk hcoeff
  have hratio : 92000 * 3 ^ a ≤ 91999 * 2 ^ k := by omega
  have hfinal : 3 ^ a * (92000 * d) ≤ 3 ^ a * (91999 * (3 * n + 1)) := calc
    _ = (92000 * 3 ^ a) * d := by ac_rfl
    _ ≤ (91999 * 2 ^ k) * d := Nat.mul_le_mul_right _ hratio
    _ = 91999 * (2 ^ k * d) := Nat.mul_assoc ..
    _ ≤ 91999 * (3 ^ a * (3 * n + 1)) := Nat.mul_le_mul_left _ hlin
    _ = _ := by ac_rfl
  have hend := Nat.le_of_mul_le_mul_left hfinal (by positivity)
  dsimp [d] at hend
  omega
