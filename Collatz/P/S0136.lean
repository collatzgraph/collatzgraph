import Collatz.S.S0136

namespace Collatz.P.S0136Aux

theorem log_gap (rhin : Collatz.S.S0035) {j a : ℕ} (hj : 2 ≤ j) (ha : a ≤ j) :
    1 / (j : ℝ) ^ 14 ≤ |(a : ℝ) * Real.log 3 - (j : ℝ) * Real.log 2| := by
  have height : max |-(j : ℤ)| |(a : ℤ)| = (j : ℤ) := by
    rw [abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    exact max_eq_left (by exact_mod_cast ha)
  have h := rhin 0 (-(j : ℤ)) a (by rw [height]; exact_mod_cast hj)
  simp only [height, Int.cast_natCast, Int.cast_zero, Int.cast_neg, zero_add, neg_mul,
    neg_add_eq_sub] at h
  have mono := Real.rpow_le_rpow_of_exponent_le
    (show (1 : ℝ) ≤ j by exact_mod_cast (show 1 ≤ j by omega))
    (show -(14 : ℝ) ≤ -(133 / 10 : ℝ) by norm_num)
  rw [Real.rpow_neg (by positivity), show (14 : ℝ) = ((14 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast] at mono
  simpa only [one_div] using mono.trans h

theorem count_le (y j : ℕ) : oddCount T y j ≤ j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [oddCount]; have := Nat.mod_lt (T^[j] y) (by decide : 0 < 2); omega

end Collatz.P.S0136Aux

open Collatz.P.S0136Aux in
theorem Collatz.P.S0136 : Collatz.S.S0136 := by
  intro dip rhin affine y j hy hj rise flat
  let a := oddCount T y j
  by_cases contracts : 3 ^ a < 2 ^ j
  · exact dip y j hy contracts rise
  exfalso
  have slope : (2 : ℝ) ^ j ≤ 3 ^ a := by exact_mod_cast (Nat.le_of_not_gt contracts)
  have logs := Real.log_le_log (by positivity) slope
  rw [Real.log_pow, Real.log_pow] at logs
  have lower := log_gap rhin hj (count_le y j)
  change 1 / (j : ℝ) ^ 14 ≤ |(a : ℝ) * Real.log 3 - (j : ℝ) * Real.log 2| at lower
  rw [abs_of_nonneg (sub_nonneg.mpr logs)] at lower
  have hlog := Real.log_le_sub_one_of_pos (show 0 < (3 : ℝ) ^ a / 2 ^ j by positivity)
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog
  have hratio : 1 + 1 / (j : ℝ) ^ 14 ≤ 3 ^ a / 2 ^ j := by linarith
  have jpos : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have scaled : ((j : ℝ)^14 + 1) * 2 ^ j ≤ (j : ℝ) ^ 14 * (3 : ℝ)^a := by
    field_simp at hratio
    linarith only [hratio]
  have gap : (j ^ 14 + 1) * 2 ^ j ≤ j ^ 14 * 3 ^ a := by exact_mod_cast scaled
  have linear : 3 ^ a * y ≤ 2 ^ j * T^[j] y := by
    rw [affine.1 y j]; exact Nat.le_add_right _ _
  have impossible := calc
    2 ^ j * ((j ^ 14 + 1) * y) = ((j ^ 14 + 1) * 2 ^ j) * y := by ac_rfl
    _ ≤ (j ^ 14 * 3 ^ a) * y := Nat.mul_le_mul_right _ gap
    _ = j ^ 14 * (3 ^ a * y) := Nat.mul_assoc _ _ _
    _ ≤ j ^ 14 * (2 ^ j * T^[j] y) := Nat.mul_le_mul_left _ linear
    _ = 2 ^ j * (j ^ 14 * T^[j] y) := by ac_rfl
  exact flat.not_ge (Nat.le_of_mul_le_mul_left impossible (by positivity))
