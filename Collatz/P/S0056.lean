import Collatz.S.S0056
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Collatz.P.S0056Aux

private noncomputable def gap (k a : ℕ) : ℝ := k * Real.log 2 - a * Real.log 3

private theorem gap_pos {k a : ℕ} (h : 3 ^ a < 2 ^ k) : 0 < gap k a := by
  have hlog := Real.log_lt_log (by positivity : (0 : ℝ) < 3 ^ a)
    (show (3 : ℝ) ^ a < 2 ^ k by exact_mod_cast h)
  simpa [gap, Real.log_pow] using sub_pos.mpr hlog

private theorem gap_nonpos {k a : ℕ} (h : 2 ^ k ≤ 3 ^ a) : gap k a ≤ 0 := by
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ k)
    (show (2 : ℝ) ^ k ≤ 3 ^ a by exact_mod_cast h)
  simpa [gap, Real.log_pow] using sub_nonpos.mpr hlog

end Collatz.P.S0056Aux

open Collatz.P.S0056Aux in
theorem Collatz.P.S0056 : Collatz.S.S0056 := by
  intro k₁ a₁ k₂ a₂ k a hl hu hdet hg hk
  -- Integer coordinates in the basis formed by the upper and lower endpoints.
  let m : ℤ := (a₁ : ℤ) * k - (k₁ : ℤ) * a
  let t : ℤ := (k₂ : ℤ) * a - (a₂ : ℤ) * k
  have hd : (k₂ : ℤ) * a₁ = (k₁ : ℤ) * a₂ + 1 := by exact_mod_cast hdet
  have ek : (k₂ : ℤ) * m + (k₁ : ℤ) * t = k := by
    dsimp [m, t]
    linear_combination (k : ℤ) * hd
  have ea : (a₂ : ℤ) * m + (a₁ : ℤ) * t = a := by
    dsimp [m, t]
    linear_combination (a : ℤ) * hd
  have ek' : (k₂ : ℝ) * m + (k₁ : ℝ) * t = k := by exact_mod_cast ek
  have ea' : (a₂ : ℝ) * m + (a₁ : ℝ) * t = a := by exact_mod_cast ea
  have es : (m : ℝ) * gap k₂ a₂ + (t : ℝ) * gap k₁ a₁ = gap k a := by
    unfold gap
    linear_combination Real.log 2 * ek' - Real.log 3 * ea'
  have hlo := gap_nonpos hl
  have hup := gap_pos hu
  have hpos := gap_pos hg
  have hkpos : 0 < k := by
    by_contra! h
    have hk0 : k = 0 := by omega
    simp [hk0] at hg
  have hm : 1 ≤ m := by
    by_contra! hm
    have hmn : m ≤ 0 := by omega
    have ht : 0 ≤ t := by
      by_contra! ht
      have e₁ := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (k₂ : ℤ) by positivity) hmn
      have e₂ := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (k₁ : ℤ) by positivity) ht.le
      omega
    have a₀ := mul_nonpos_of_nonpos_of_nonneg (show (m : ℝ) ≤ 0 by exact_mod_cast hmn) hup.le
    have a₁' := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (t : ℝ) by exact_mod_cast ht) hlo
    linarith
  have ht : t ≤ 0 := by
    by_contra! ht
    have e₁ := mul_le_mul_of_nonneg_left hm (show 0 ≤ (k₂ : ℤ) by positivity)
    have e₂ := mul_le_mul_of_nonneg_left (show 1 ≤ t by omega) (show 0 ≤ (k₁ : ℤ) by positivity)
    have hk' : (k : ℤ) < (k₁ : ℤ) + k₂ := by exact_mod_cast hk
    linarith
  have hresult : gap k₂ a₂ ≤ gap k a := by
    have h₁ := mul_le_mul_of_nonneg_right (show 1 ≤ (m : ℝ) by exact_mod_cast hm) hup.le
    have h₂ := mul_nonneg_of_nonpos_of_nonpos (show (t : ℝ) ≤ 0 by exact_mod_cast ht) hlo
    linarith
  suffices h : (2 : ℝ) ^ k₂ * 3 ^ a ≤ 2 ^ k * 3 ^ a₂ by exact_mod_cast h
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  unfold gap at hresult
  linarith
