import Collatz.S.S0040
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace Collatz.P.S0040Aux

private theorem log_two_bounds :
    (6931471805599 / 10000000000000 : ℝ) < Real.log 2 ∧
    Real.log 2 < 6931471805600 / 10000000000000 := by
  have hlo := Real.sum_range_le_log_div (x := 1 / 3) (by norm_num) (by norm_num) 15
  have hhi := Real.log_div_le_sum_range_add (x := 1 / 3) (by norm_num) (by norm_num) 15
  norm_num [Finset.sum_range_succ] at hlo hhi
  exact ⟨by linarith, by linarith⟩

private theorem log_three_bounds :
    (10986122886681 / 10000000000000 : ℝ) < Real.log 3 ∧
    Real.log 3 < 10986122886682 / 10000000000000 := by
  have hlo := Real.sum_range_le_log_div (x := 1 / 2) (by norm_num) (by norm_num) 24
  have hhi := Real.log_div_le_sum_range_add (x := 1 / 2) (by norm_num) (by norm_num) 24
  norm_num [Finset.sum_range_succ] at hlo hhi
  exact ⟨by linarith, by linarith⟩

/-- The two fractions have determinant one, so a fraction strictly between them
has numerator at least the sum of their numerators. -/
private theorem numerator_bound (a k : ℕ) (hk : k ≤ 100000)
    (hleft : 50508 * a < 31867 * k) : 75235 * a ≤ 47468 * k := by
  by_contra! hright
  let u := 31867 * k - 50508 * a
  let v := 75235 * a - 47468 * k
  have hu : 0 < u := by dsimp [u]; omega
  have hv : 0 < v := by dsimp [v]; omega
  have hdecomp : k = 75235 * u + 50508 * v := by dsimp [u, v]; omega
  omega

end Collatz.P.S0040Aux

theorem Collatz.P.S0040 : Collatz.S.S0040 := by
  intro a k hk hpow
  have hp : (3 : ℝ) ^ a < (2 : ℝ) ^ k := by exact_mod_cast hpow
  have hlog : (a : ℝ) * Real.log 3 < k * Real.log 2 := by
    simpa only [Real.log_pow] using Real.log_lt_log (by positivity) hp
  have htwo := Collatz.P.S0040Aux.log_two_bounds
  have hthree := Collatz.P.S0040Aux.log_three_bounds
  have htwo_pos : 0 < Real.log 2 := by linarith [htwo.1]
  have hleft : 50508 * Real.log 2 ≤ 31867 * Real.log 3 := by
    linarith [htwo.2, hthree.1]
  have hcross : (50508 * (a : ℝ)) * Real.log 2 < (31867 * (k : ℝ)) * Real.log 2 := by
    have hlo := mul_le_mul_of_nonneg_left hleft (Nat.cast_nonneg a)
    have hhi := mul_lt_mul_of_pos_left hlog (by norm_num : (0 : ℝ) < 31867)
    nlinarith only [hlo, hhi]
  have hleft_nat : 50508 * a < 31867 * k := by
    exact_mod_cast lt_of_mul_lt_mul_right hcross htwo_pos.le
  have hslope : 75235 * (a : ℝ) ≤ 47468 * (k : ℝ) := by
    exact_mod_cast Collatz.P.S0040Aux.numerator_bound a k hk hleft_nat
  have hfixed : (47468 / 4400000000 : ℝ) ≤ 75235 * Real.log 2 - 47468 * Real.log 3 := by
    linarith [htwo.1, hthree.2]
  have hgap : (a : ℝ) / 4400000000 ≤ k * Real.log 2 - a * Real.log 3 := by
    have hconstant := mul_le_mul_of_nonneg_left hfixed (Nat.cast_nonneg a)
    have hslope_log := mul_le_mul_of_nonneg_right hslope htwo_pos.le
    nlinarith only [hconstant, hslope_log]
  have hsum : (0 : ℝ) < 1 + (a : ℝ) / 4400000000 := by positivity
  have hlog_ratio : Real.log (1 + (a : ℝ) / 4400000000) ≤
      Real.log ((2 : ℝ) ^ k / (3 : ℝ) ^ a) := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    exact (Real.log_le_sub_one_of_pos hsum).trans (by linarith only [hgap])
  have hratio := (Real.log_le_log_iff hsum (by positivity)).mp hlog_ratio
  have hmul := (le_div_iff₀ (by positivity : 0 < (3 : ℝ) ^ a)).mp hratio
  have hscaled := mul_le_mul_of_nonneg_right hmul (by norm_num : (0 : ℝ) ≤ 4400000000)
  have hfinal : (3 : ℝ) ^ a * (4400000000 + (a : ℝ)) ≤ (2 : ℝ) ^ k * 4400000000 := by
    nlinarith only [hscaled]
  exact_mod_cast hfinal
