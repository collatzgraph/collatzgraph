import Collatz.S.S0071

namespace Collatz.P.S0071Aux

/-- Rhin's estimate, weakened to an integral exponent. -/
private theorem log_lower (hrhin : Collatz.S.S0035) {k a : ℕ}
    (hk : 2 ≤ k) (ha : a ≤ k) (hgap : 3 ^ a < 2 ^ k) :
    1 / (k : ℝ) ^ 14 ≤ k * Real.log 2 - a * Real.log 3 := by
  have hheight : max |(k : ℤ)| |-(a : ℤ)| = (k : ℤ) := by
    rw [abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    exact max_eq_left (by exact_mod_cast ha)
  have h := hrhin 0 k (-(a : ℤ)) (by rw [hheight]; exact_mod_cast hk)
  have hlog := Real.log_lt_log (by positivity : (0 : ℝ) < 3 ^ a)
    (show (3 : ℝ) ^ a < 2 ^ k by exact_mod_cast hgap)
  rw [Real.log_pow, Real.log_pow] at hlog
  simp only [hheight, Int.cast_natCast, Int.cast_zero, Int.cast_neg, zero_add,
    neg_mul, ← sub_eq_add_neg, abs_of_pos (sub_pos.mpr hlog)] at h
  have hmono := Real.rpow_le_rpow_of_exponent_le
    (show 1 ≤ (k : ℝ) by exact_mod_cast (show 1 ≤ k by omega))
    (show -(14 : ℝ) ≤ -(133 / 10 : ℝ) by norm_num)
  rw [Real.rpow_neg (by positivity), show (14 : ℝ) = ((14 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast] at hmono
  simpa only [one_div] using hmono.trans h

/-- A non-dropping prefix can add at most a/(3n) to the logarithmic gap. -/
private theorem log_upper {n k a : ℕ} (hn : 0 < n)
    (h : 2 ^ k * n ^ a ≤ (3 * n + 1) ^ a) :
    k * Real.log 2 - a * Real.log 3 ≤ (a : ℝ) / (3 * n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hl := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ k * (n : ℝ) ^ a)
    (show (2 : ℝ) ^ k * (n : ℝ) ^ a ≤ (3 * n + 1 : ℝ) ^ a by exact_mod_cast h)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_pow] at hl
  have he := Real.log_le_sub_one_of_pos (by positivity : 0 < (3 * (n : ℝ) + 1) / (3 * n))
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) hn'.ne'] at he
  calc
    _ ≤ (a : ℝ) * (Real.log (3 * n + 1) - Real.log n - Real.log 3) := by linarith
    _ ≤ a * ((3 * (n : ℝ) + 1) / (3 * n) - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by field_simp; ring

end Collatz.P.S0071Aux

open Collatz in
theorem Collatz.P.S0071 : Collatz.S.S0071 := by
  intro hrhin hsegment _ n j hn hgap hrise
  by_contra! hlarge
  let a := oddCount T n j
  change 3^a < 2^j at hgap
  have haj : a < j := by
    by_contra! h
    exact hgap.not_ge ((Nat.pow_le_pow_right (by decide) h).trans
      (Nat.pow_le_pow_left (by decide : 2 ≤ 3) a))
  have hj : 0 < j := by omega
  have hm : 0 < j^15 := by positivity
  have hprod : 2^j * (j^15)^a ≤ (3*(j^15)+1)^a := hsegment n j (j^15) hn hm hrise hlarge
  have ha : a ≠ 0 := by
    intro hz
    simp only [hz,pow_zero,mul_one] at hprod
    exact (Nat.one_lt_pow (by omega : j ≠ 0) (by decide : 1 < (2:ℕ))).not_ge hprod
  have lo := S0071Aux.log_lower hrhin (by omega) haj.le hgap
  have hi := S0071Aux.log_upper hm hprod
  apply (lo.trans hi).not_gt
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  push_cast
  calc
    (a:ℝ)*(j:ℝ)^14 ≤ j*(j:ℝ)^14 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast haj.le) (by positivity)
    _ = (j:ℝ)^15 := by ring
    _ < _ := by nlinarith [show (0:ℝ)<(j:ℝ)^15 by positivity]
