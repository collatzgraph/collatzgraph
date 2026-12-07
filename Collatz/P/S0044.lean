import Collatz.S.S0044

namespace Collatz.P.S0044Aux

set_option exponentiation.threshold 75235 in
/-- These adjacent fractions have determinant one. The first lies below
log₂ 3, and the second lies far enough above it to give the desired gap. -/
private theorem lower_endpoint : 2 ^ 50508 ≤ (3 : ℕ) ^ 31867 := by decide

set_option exponentiation.threshold 75235 in
private theorem upper_endpoint :
    92000 * (3 : ℕ) ^ 47468 ≤ 91999 * 2 ^ 75235 := by decide

private def ratio (k a : ℕ) : ℚ := 2 ^ k / 3 ^ a

private theorem ratio_add (k a j b : ℕ) :
    ratio (k + j) (a + b) = ratio k a * ratio j b := by
  simp only [ratio, pow_add, div_mul_div_comm]

private theorem ratio_scale (k a m : ℕ) :
    ratio (k * m) (a * m) = ratio k a ^ m := by
  simp only [ratio, pow_mul, div_pow]

/-- A positive gap forces the lattice coordinate along the upper endpoint
to be positive, by raising the candidate inequality to the power 50508. -/
private theorem upper_coordinate {k a : ℕ} (h : 3 ^ a < 2 ^ k) :
    50508 * a < 31867 * k := by
  by_contra! hcoord
  have hl := Nat.pow_le_pow_left lower_endpoint k
  have hh := Nat.pow_lt_pow_left h (by decide : 50508 ≠ 0)
  simp only [← pow_mul] at hl hh
  rw [Nat.mul_comm a 50508, Nat.mul_comm k 50508] at hh
  exact hh.not_ge (hl.trans (Nat.pow_le_pow_right (by decide) hcoord))

theorem gap {k a : ℕ} (hk : k ≤ 100000) (h : 3 ^ a < 2 ^ k) :
    92000 * 3 ^ a ≤ 91999 * 2 ^ k := by
  have hpos := upper_coordinate h
  -- If both coordinates were positive, k would be at least 75235 + 50508.
  have hside : 75235 * a ≤ 47468 * k := by omega
  let m := 31867 * k - 50508 * a
  let t := 47468 * k - 75235 * a
  have hm : 1 ≤ m := by dsimp [m]; omega
  have ek : k + 50508 * t = 75235 * m := by dsimp [m, t]; omega
  have ea : a + 31867 * t = 47468 * m := by dsimp [m, t]; omega
  have identity : ratio k a * ratio 50508 31867 ^ t = ratio 75235 47468 ^ m := by
    rw [← ratio_scale, ← ratio_add, ek, ea, ratio_scale]
  have hl : ratio 50508 31867 ≤ 1 := by
    apply (div_le_iff₀ (by positivity)).2
    rw [one_mul]
    exact_mod_cast lower_endpoint
  have hu : (92000 : ℚ) / 91999 ≤ ratio 75235 47468 := by
    apply (div_le_div_iff₀ (by norm_num) (by positivity)).2
    rw [mul_comm (2 ^ 75235)]
    exact_mod_cast upper_endpoint
  have hu1 : 1 ≤ ratio 75235 47468 := le_trans (by norm_num) hu
  have estimate : (92000 : ℚ) / 91999 ≤ ratio k a := calc
    _ ≤ ratio 75235 47468 := hu
    _ ≤ ratio 75235 47468 ^ m := by
      simpa only [pow_one] using pow_le_pow_right₀ hu1 hm
    _ = ratio k a * ratio 50508 31867 ^ t := identity.symm
    _ ≤ ratio k a * 1 := by
      apply mul_le_mul_of_nonneg_left (pow_le_one₀ (by unfold ratio; positivity) hl)
      unfold ratio
      positivity
    _ = _ := mul_one _
  have scaled := (div_le_div_iff₀ (by norm_num : (0 : ℚ) < 91999)
    (by positivity : (0 : ℚ) < 3 ^ a)).1 estimate
  rw [mul_comm (2 ^ k)] at scaled
  exact_mod_cast scaled

end Collatz.P.S0044Aux

theorem Collatz.P.S0044 : Collatz.S.S0044 := by
  intro k a hk h
  have := Collatz.P.S0044Aux.gap hk h
  omega
