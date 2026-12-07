import Collatz.S.S0085
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Collatz.P.S0085Aux

private noncomputable def gap (k a : ℕ) : ℝ := a * Real.log 3 - k * Real.log 2

end Collatz.P.S0085Aux

open Collatz.P.S0085Aux in
theorem Collatz.P.S0085 : Collatz.S.S0085 := by
  intro k₁ a₁ k₂ a₂ k a hlo hhi hd hbelow hk
  have g₁ : 0 ≤ gap k₁ a₁ := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ k₁)
      (show (2 : ℝ) ^ k₁ ≤ 3 ^ a₁ by exact_mod_cast hlo)
    simpa [gap, Real.log_pow] using sub_nonneg.mpr h
  have g₂ : gap k₂ a₂ < 0 := by
    have h := Real.log_lt_log (by positivity : (0 : ℝ) < 3 ^ a₂)
      (show (3 : ℝ) ^ a₂ < 2 ^ k₂ by exact_mod_cast hhi)
    simpa [gap, Real.log_pow] using sub_neg.mpr h
  have gpos : 0 < gap k a := by
    have h := Real.log_lt_log (by positivity : (0 : ℝ) < 2 ^ k)
      (show (2 : ℝ) ^ k < 3 ^ a by exact_mod_cast hbelow)
    simpa [gap, Real.log_pow] using sub_pos.mpr h
  have apos : 0 < a := by
    by_contra! ha
    have ha₀ : a = 0 := by omega
    rw [ha₀, pow_zero] at hbelow
    have : 0 < (2 : ℕ) ^ k := by positivity
    omega
  -- The determinant is one, so both coordinates of (k,a) are integers.
  let u : ℤ := (k₂ : ℤ) * a - (a₂ : ℤ) * k
  let v : ℤ := (a₁ : ℤ) * k - (k₁ : ℤ) * a
  have det : (k₂ : ℤ) * a₁ = (k₁ : ℤ) * a₂ + 1 := by exact_mod_cast hd
  have ek : (k₁ : ℤ) * u + (k₂ : ℤ) * v = k := by
    dsimp [u, v]
    linear_combination (k : ℤ) * det
  have ea : (a₁ : ℤ) * u + (a₂ : ℤ) * v = a := by
    dsimp [u, v]
    linear_combination (a : ℤ) * det
  have ek' : (k₁ : ℝ) * u + (k₂ : ℝ) * v = k := by exact_mod_cast ek
  have ea' : (a₁ : ℝ) * u + (a₂ : ℝ) * v = a := by exact_mod_cast ea
  have eg : (u : ℝ) * gap k₁ a₁ + (v : ℝ) * gap k₂ a₂ = gap k a := by
    unfold gap
    linear_combination Real.log 3 * ea' - Real.log 2 * ek'
  have hu : 1 ≤ u := by
    by_contra! h
    have hu₀ : u ≤ 0 := by omega
    have hv₀ : 0 ≤ v := by
      by_contra! hv
      have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (a₁ : ℤ) by positivity) hu₀
      have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (a₂ : ℤ) by positivity) hv.le
      omega
    have := mul_nonpos_of_nonpos_of_nonneg (show (u : ℝ) ≤ 0 by exact_mod_cast hu₀) g₁
    have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (v : ℝ) by exact_mod_cast hv₀) g₂.le
    linarith
  have hv : v ≤ 0 := by
    by_contra! h
    have := mul_le_mul_of_nonneg_left hu (show 0 ≤ (k₁ : ℤ) by positivity)
    have := mul_le_mul_of_nonneg_left (show 1 ≤ v by omega) (show 0 ≤ (k₂ : ℤ) by positivity)
    have hk' : (k : ℤ) < (k₁ : ℤ) + k₂ := by exact_mod_cast hk
    linarith
  have bound : gap k₁ a₁ ≤ gap k a := by
    have := mul_le_mul_of_nonneg_right (show 1 ≤ (u : ℝ) by exact_mod_cast hu) g₁
    have := mul_nonneg_of_nonpos_of_nonpos (show (v : ℝ) ≤ 0 by exact_mod_cast hv) g₂.le
    linarith
  suffices h : (3 : ℝ) ^ a₁ * 2 ^ k ≤ 3 ^ a * 2 ^ k₁ by exact_mod_cast h
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  unfold gap at bound
  linarith
