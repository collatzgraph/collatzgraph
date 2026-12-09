import Collatz.S.S0134
import Collatz.P.S0136
import Collatz.P.S0035
import Collatz.Known.Sol1
import Collatz.Known.Sol2
import Collatz.Known.Sol.T003

namespace Collatz.P.S0134Aux

-- The product estimate in the proof of S0051, before imposing a rising endpoint.
private theorem one_step (x m : ℕ) (hodd : x % 2 = 1 → m ≤ x) :
    (2 * T x) * m ^ (x % 2) ≤ x * (3 * m + 1) ^ (x % 2) := by
  rcases Nat.mod_two_eq_zero_or_one x with he | ho
  · simp [he, two_T_even he]
  · have := hodd ho
    rw [two_T_odd ho, ho, pow_one, pow_one]
    nlinarith

private theorem segment (n j m : ℕ)
    (hodd : ∀ i, i < j → T^[i] n % 2 = 1 → m ≤ T^[i] n) :
    (2 ^ j * m ^ oddCount T n j) * T^[j] n ≤ n * (3 * m + 1) ^ oddCount T n j := by
  induction j with
  | zero => simp [oddCount]
  | succ j ih =>
    have hprev := ih (fun i hi => hodd i (by omega))
    let x := T^[j] n
    let a := oddCount T n j
    have hs := one_step x m (hodd j (by omega))
    rw [Function.iterate_succ_apply', oddCount, pow_add m, pow_add (3 * m + 1)]
    change 2 ^ (j + 1) * (m ^ a * m ^ (x % 2)) * T x ≤ _
    calc
      _ = (2 ^ j * m ^ a) * ((2 * T x) * m ^ (x % 2)) := by ring
      _ ≤ (2 ^ j * m ^ a) * (x * (3 * m + 1) ^ (x % 2)) := Nat.mul_le_mul_left _ hs
      _ = ((2 ^ j * m ^ a) * x) * (3 * m + 1) ^ (x % 2) := by ac_rfl
      _ ≤ (n * (3 * m + 1) ^ a) * (3 * m + 1) ^ (x % 2) := Nat.mul_le_mul_right _ hprev
      _ = _ := by rw [Nat.mul_assoc]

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

end Collatz.P.S0134Aux

open Collatz.P.S0134Aux Collatz.P.S0136Aux in
theorem Collatz.P.S0134 : Collatz.S.S0134 := by
  intro y j hy hj drop flat
  by_contra! large
  let a := oddCount T y j
  let z := T^[j] y
  have hz : 0 < z := iter_pos hy j
  have haj : a ≤ j := count_le y j
  have hcoeff : 3 ^ a < 2 ^ j := by
    have hlin : 3 ^ a * y ≤ 2 ^ j * z := by
      dsimp [z]; rw [Loop.T003_affine]; exact Nat.le_add_right _ _
    exact Nat.lt_of_mul_lt_mul_right (hlin.trans_lt (Nat.mul_lt_mul_of_pos_left drop (by positivity)))
  have hlog := Real.log_lt_log (by positivity : (0 : ℝ) < 3 ^ a)
    (show (3 : ℝ) ^ a < 2 ^ j by exact_mod_cast hcoeff)
  rw [Real.log_pow, Real.log_pow] at hlog
  have lo := log_gap Collatz.P.S0035 hj haj
  rw [abs_of_neg (sub_neg.mpr hlog), neg_sub] at lo
  have jpos : 0 < j := by omega
  have up := gap_upper hy hz (pow_pos jpos 16) (segment y j (j ^ 16) large)
  change _ ≤ Real.log ((y : ℝ) / z) + (a : ℝ) / (3 * (j ^ 16 : ℕ)) at up
  push_cast at up
  let d : ℝ := (j : ℝ) ^ 15
  have hdNat : 3 ≤ j ^ 15 := (by decide : 3 ≤ 2 ^ 15).trans (Nat.pow_le_pow_left hj _)
  have hd : 3 ≤ d := by dsimp [d]; exact_mod_cast hdNat
  have flatR : (d - 1) * (y : ℝ) < d * (z : ℝ) := by
    have h : ((j ^ 15 - 1 : ℕ) : ℝ) * y < (j : ℝ)^15 * (z : ℝ) := by exact_mod_cast flat
    simpa [d, Nat.cast_sub (show 1 ≤ j^15 by omega)] using h
  have ratio : (y : ℝ) / z < d / (d - 1) := by
    apply (div_lt_div_iff₀ (by positivity) (by linarith)).mpr
    linarith only [flatR]
  have loss : Real.log ((y : ℝ) / z) < (3 / 2 : ℝ) / d := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < y / (z : ℝ) by positivity)
    have h' : d / (d - 1) ≤ 1 + (3 / 2 : ℝ) / d := by
      apply (div_le_iff₀ (by linarith : 0 < d - 1)).mpr
      field_simp [show 0 < d by linarith]
      nlinarith only [hd]
    linarith
  have corr : (a : ℝ) / (3 * (j : ℝ) ^ 16) ≤ (1 / 3 : ℝ) / d := by
    apply (div_le_div_iff₀ (by positivity) (by linarith)).mpr
    dsimp [d]
    have h := mul_le_mul_of_nonneg_right (show (a : ℝ) ≤ j by exact_mod_cast haj)
      (show 0 ≤ (j : ℝ)^15 by positivity)
    linarith only [h]
  have base : (2 : ℝ) / d ≤ 1 / (j : ℝ)^14 := by
    apply (div_le_div_iff₀ (by linarith) (by positivity)).mpr
    dsimp [d]
    nlinarith only [mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ j by exact_mod_cast hj)
      (show 0 ≤ (j : ℝ)^14 by positivity)]
  have room : (3 / 2 : ℝ) / d + (1 / 3 : ℝ) / d ≤ 2 / d := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) (by linarith)
  linarith only [lo, up, loss, corr, base, room]
