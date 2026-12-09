import Collatz.S.S0124
import Collatz.P.S0044
import Collatz.Known.Sol1
import Collatz.Known.Sol3
import Collatz.Known.Sol.T003
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Collatz.P.S0124Aux

/-- The log gap is accounted for by the endpoint drop and the odd-step corrections. -/
theorem gap_upper {y z j a m : ℕ} (hy : 0 < y) (hz : 0 < z) (hm : 0 < m)
    (prod : (2 ^ j * m ^ a) * z ≤ y * (3 * m + 1) ^ a) :
    (j : ℝ) * Real.log 2 - a * Real.log 3 ≤ Real.log ((y : ℝ) / z) + a / (3 * m) := by
  have h := Real.log_le_log (by positivity : 0 < ((2 : ℝ)^j * (m : ℝ)^a) * z)
    (show ((2 : ℝ)^j * (m : ℝ)^a) * z ≤ y * (3 * (m : ℝ) + 1)^a by exact_mod_cast prod)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)] at h
  simp only [Real.log_pow] at h
  have e := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (3 * m + 1) / (3 * m : ℝ) by positivity)
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity)] at e
  have hcorr : (3 * (m : ℝ) + 1) / (3 * m) - 1 = 1 / (3 * m) := by field_simp; ring
  rw [hcorr] at e
  rw [Real.log_div (by positivity) (by positivity)]
  have scaled := mul_le_mul_of_nonneg_left e (Nat.cast_nonneg a)
  linarith only [h, scaled, show (a : ℝ) * (1 / (3 * m)) = a / (3 * m) by ring]

private theorem log_lower {j a : ℕ} (hj : j ≤ 100000) (h : 3 ^ a < 2 ^ j) :
    1 / 92000 ≤ (j : ℝ) * Real.log 2 - a * Real.log 3 := by
  have bound : (92000 : ℝ) * 3 ^ a ≤ 91999 * 2 ^ j := by exact_mod_cast S0044Aux.gap hj h
  have ratio : (3 : ℝ) ^ a / 2 ^ j ≤ 91999 / 92000 := by
    apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
    linarith only [bound]
  have hh := Real.log_le_sub_one_of_pos (by positivity : 0 < (3 : ℝ)^a / 2 ^ j)
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hh
  linarith

set_option exponentiation.threshold 75235 in
private theorem lower_farey : 2 ^ 50508 ≤ (3 : ℕ) ^ 31867 := by decide

set_option exponentiation.threshold 75235 in
private theorem upper_farey : (3 : ℕ) ^ 47468 < 2 ^ 75235 := by decide

/-- The upper Farey endpoint gives a gap proportional to the odd count. -/
private theorem scaled_gap {j a : ℕ} (hj : j ≤ 100000) (h : 3 ^ a < 2 ^ j) :
    (a : ℝ) / 92000 ≤ 47468 * ((j : ℝ) * Real.log 2 - a * Real.log 3) := by
  have hpos : 50508 * a < 31867 * j := by
    by_contra! hc
    have hl := Nat.pow_le_pow_left lower_farey j
    have hh := Nat.pow_lt_pow_left h (by decide : 50508 ≠ 0)
    simp only [← pow_mul] at hl hh
    rw [Nat.mul_comm a 50508, Nat.mul_comm j 50508] at hh
    exact hh.not_ge (hl.trans (Nat.pow_le_pow_right (by decide) hc))
  have coord : 75235 * a ≤ 47468 * j := by omega
  have c : 75235 * (a : ℝ) ≤ 47468 * j := by exact_mod_cast coord
  have bound := mul_le_mul_of_nonneg_left (log_lower (by decide) upper_farey) (Nat.cast_nonneg a)
  push_cast at bound
  nlinarith only [bound, mul_le_mul_of_nonneg_right c (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))]

end Collatz.P.S0124Aux

open Collatz.P.S0124Aux in
theorem Collatz.P.S0124 : Collatz.S.S0124 := by
  intro verified n hn misses i j _ hj drop
  let y := T^[i] n
  let z := T^[j] y
  let a := oddCount T y j
  have hy : 0 < y := iter_pos hn i
  have hz : 0 < z := iter_pos hy j
  have large (t : ℕ) : 1500000000 < T^[t] y := by
    by_contra! h
    obtain ⟨s, hs⟩ := verified _ (iter_pos hy t) h
    exact misses ⟨s + t + i, by simpa only [Function.iterate_add_apply, y] using hs⟩
  have hcoeff : 3 ^ a < 2 ^ j := by
    have hlin : 3 ^ a * y ≤ 2 ^ j * z := by
      dsimp [z]; rw [Loop.T003_affine]; exact Nat.le_add_right _ _
    exact Nat.lt_of_mul_lt_mul_right (hlin.trans_lt (Nat.mul_lt_mul_of_pos_left drop (by positivity)))
  have product := mul_pow_oddCount_le 1500000000 y large j
  have pr : (2 ^ j * 1500000001 ^ a) * z ≤ y * (3 * 1500000001 + 1) ^ a := by
    simpa only [a, z, Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using product
  have upper := gap_upper hy hz (by decide : 0 < 1500000001) pr
  push_cast at upper
  have lower := log_lower hj hcoeff
  have scaled := scaled_gap hj hcoeff
  by_contra! bad
  have ratio : (y : ℝ) / z < 5000000 / 4999999 := by
    apply (div_lt_div_iff₀ (by positivity) (by norm_num)).mpr
    have h : 4999999 * (y : ℝ) < 5000000 * (z : ℝ) := by exact_mod_cast bad
    linarith
  have loss := Real.log_le_sub_one_of_pos (show 0 < (y : ℝ) / z by positivity)
  linarith only [upper, lower, scaled, loss, ratio]
