import Collatz.S.S0061

namespace Collatz.P.S0061Aux

private theorem transfer {p q u v : ℕ} (hv : 0 < v)
    (hr : v * p ≤ q * u) (hend : 92000 * u ≤ 91999 * v) :
    92000 * p ≤ 91999 * q := by
  apply Nat.le_of_mul_le_mul_left _ hv
  calc
    v * (92000 * p) = 92000 * (v * p) := by ac_rfl
    _ ≤ 92000 * (q * u) := Nat.mul_le_mul_left _ hr
    _ = q * (92000 * u) := by ac_rfl
    _ ≤ q * (91999 * v) := Nat.mul_le_mul_left _ hend
    _ = v * (91999 * q) := by ac_rfl

end Collatz.P.S0061Aux

set_option exponentiation.threshold 75235 in
theorem Collatz.P.S0061 : Collatz.S.S0061 := by
  intro hfarey k a hk hlt
  have h := hfarey 50508 31867 75235 47468 k a (by decide) (by decide) (by decide)
    hlt (by omega)
  have hscaled := Collatz.P.S0061Aux.transfer (by positivity) h (by decide)
  clear h
  omega
