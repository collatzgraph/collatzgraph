import Collatz.S.S0211
import Collatz.Known.Sol.T018
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace Collatz.P.S0211Aux

open Collatz Collatz.Loop Real

/- As in S0008 use the rapidly converging series for 4/3 and 9/8. -/
set_option maxRecDepth 4096 in
theorem logs :
    69314718055994530941723212 / 10^26 ≤ log 2 ∧
    log 2 ≤ 69314718055994530941723213 / 10^26 ∧
    109861228866810969139524523 / 10^26 ≤ log 3 ∧
    log 3 ≤ 109861228866810969139524524 / 10^26 := by
  have hl₁ := Real.sum_range_le_log_div (x := 1 / 7) (by norm_num) (by norm_num) 17
  have hu₁ := Real.log_div_le_sum_range_add (x := 1 / 7) (by norm_num) (by norm_num) 17
  have hl₂ := Real.sum_range_le_log_div (x := 1 / 17) (by norm_num) (by norm_num) 12
  have hu₂ := Real.log_div_le_sum_range_add (x := 1 / 17) (by norm_num) (by norm_num) 12
  norm_num [Finset.sum_range_succ] at hl₁ hu₁ hl₂ hu₂
  have h₁ : log ((4:ℝ)/3) = 2*log 2-log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (4:ℝ)=2^2 by norm_num, Real.log_pow]
    norm_num
  have h₂ : log ((9:ℝ)/8) = 2*log 3-3*log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (9:ℝ)=3^2 by norm_num,
      show (8:ℝ)=2^3 by norm_num, Real.log_pow, Real.log_pow]
    norm_num
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [hl₁,hu₁,hl₂,hu₂,h₁,h₂]

/-- A bound for the numerical window alone. -/
theorem window {n k a : ℕ} (hn : 984572810981 ≤ n)
    (cross : 3^a < 2^k) (prod : 2^k * n^a ≤ (3*n+1)^a) :
    17087915 ≤ k := by
  obtain ⟨l₂,u₂,l₃,u₃⟩ := logs
  have nr : (984572810981:ℝ) ≤ n := by exact_mod_cast hn
  have np : (0:ℝ) < n := by linarith only [nr]
  have pos := Real.log_lt_log (by positivity : (0:ℝ) < 3^a)
    (show (3:ℝ)^a < 2^k by exact_mod_cast cross)
  rw [log_pow, log_pow] at pos
  have hp := Real.log_le_log (by positivity : (0:ℝ)<2^k*(n:ℝ)^a)
    (show (2:ℝ)^k*n^a ≤ (3*(n:ℝ)+1)^a by exact_mod_cast prod)
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow] at hp
  have d := log_le_sub_one_of_pos (by positivity : 0 < (3*(n:ℝ)+1)/(3*n))
  rw [log_div (by positivity) (by positivity),log_mul (by norm_num) np.ne',
    show (3*(n:ℝ)+1)/(3*n)-1 = 1/(3*n) by field_simp; ring] at d
  have small := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<3*984572810981)
    (show (3:ℝ)*984572810981 ≤ 3*n by linarith only [nr])
  apply lattice_bound k a (log 2) (log 3) (1/(3*984572810981)) (by norm_num) (sub_pos.mpr pos)
  · linarith only [hp,mul_le_mul_of_nonneg_left (d.trans small) (Nat.cast_nonneg a)]
  · linarith only [l₂,u₃]
  · linarith only [u₂,l₃]

/-- Conversely a small positive gap produces a window witness, without
asserting that the specified parity count actually occurs at n. -/
theorem feasible {n k a : ℕ} (hn : 0 < n)
    (lo : 0 < (k:ℝ)*log 2-a*log 3)
    (hi : (k:ℝ)*log 2-a*log 3 ≤ a * (1/(3*(n:ℝ)+1))) :
    3^a < 2^k ∧ 2^k * n^a ≤ (3*n+1)^a := by
  have np : (0:ℝ)<n := by exact_mod_cast hn
  have l := one_sub_inv_le_log_of_pos (by positivity : 0 < (3*(n:ℝ)+1)/(3*n))
  rw [inv_div, show 1-3*(n:ℝ)/(3*n+1) = 1/(3*n+1) by field_simp; ring,
    log_div (by positivity) (by positivity),log_mul (by norm_num) np.ne'] at l
  constructor
  · have e : (3:ℝ)^a < 2^k := by
      apply (log_lt_log_iff (by positivity) (by positivity)).mp
      rw [log_pow,log_pow]
      exact sub_pos.mp lo
    exact_mod_cast e
  · have e : (2:ℝ)^k*n^a ≤ (3*(n:ℝ)+1)^a := by
      apply (log_le_log_iff (by positivity) (by positivity)).mp
      rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow]
      linarith only [hi,mul_le_mul_of_nonneg_left l (Nat.cast_nonneg a)]
    exact_mod_cast e

/-- Sharpness of the cutoff in the two-inequality relaxation. -/
theorem edge :
    ∃ n k a : ℕ, n = 984572810980 ∧ k < 17087915 ∧
      3^a < 2^k ∧ 2^k * n^a ≤ (3*n+1)^a := by
  obtain ⟨l₂,u₂,l₃,u₃⟩ := logs
  refine ⟨984572810980,301994,190537,rfl,by decide,
    feasible (by decide) ?_ ?_⟩
  · norm_num only [Nat.cast_ofNat]; linarith only [l₂,u₃]
  · norm_num only [Nat.cast_ofNat]; linarith only [u₂,l₃]

end Collatz.P.S0211Aux

theorem Collatz.P.S0211 : Collatz.S.S0211 := by
  intro heavy n k hn cross stay
  exact Collatz.P.S0211Aux.window (by omega : 984572810981 ≤ n) cross
    (heavy n k (by omega) stay)
