import Collatz.S.S0087

namespace Collatz.P.S0087Aux

private theorem powers_ne {j : ℕ} (hj : 0 < j) (a : ℕ) : 2 ^ j ≠ 3 ^ a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
  intro h
  have hodd : 3 ^ a % 2 = 1 := by rw [Nat.pow_mod]; simp
  rw [← h, pow_succ] at hodd
  omega

private theorem transfer {p q u v y z : ℕ} (hq : 0 < q)
    (hgap : u * q ≤ p * v) (haff : p * y ≤ q * z) : u * y ≤ v * z := by
  apply Nat.le_of_mul_le_mul_left _ hq
  calc
    q * (u * y) = (u * q) * y := by ac_rfl
    _ ≤ (p * v) * y := Nat.mul_le_mul_right _ hgap
    _ = v * (p * y) := by ac_rfl
    _ ≤ v * (q * z) := Nat.mul_le_mul_left _ haff
    _ = q * (v * z) := by ac_rfl

end Collatz.P.S0087Aux

open Collatz.P.S0087Aux in
set_option exponentiation.threshold 75235 in
theorem Collatz.P.S0087 : Collatz.S.S0087 := by
  intro hshort hfarey haff verified n hn hnreach i j hj hbound hrise
  let y := T^[i] n
  let a := oddCount T y j
  have hle : 2 ^ j ≤ 3 ^ a := hshort verified n hn hnreach i j hbound hrise
  have hlt := lt_of_le_of_ne hle (powers_ne hj a)
  have hgap := hfarey 50508 31867 75235 47468 j a (by decide) (by decide)
    (by decide) hlt (by omega)
  have hlinear : 3 ^ a * y ≤ 2 ^ j * T^[j] y := by
    rw [haff.1 y j]
    exact Nat.le_add_right _ _
  exact transfer (by positivity) hgap hlinear
