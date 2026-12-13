import Collatz.S.S0295
import Collatz.P.S0220

/-!
The five supplied bounds in fact exclude 21 switches as well.
The linear-form bound forces at least 10781274 odd steps. Telescoping
from a minimum gives a conflicting upper bound by replacing log p
by its tangent at 2^24. No minimal-period hypothesis is needed.
-/

namespace Collatz.P.S0295Aux

open Collatz Collatz.Loop Real S0220Aux

private theorem lower (cf : Collatz.S.S0293) {p a m : ℕ}
    (pos : 0 < (p:ℝ)*log 2 - a*log 3)
    (cost : (p:ℝ)*log 2 - a*log 3 < (m:ℝ)/1500000000)
    (few : m ≤ 21) : 10781274 ≤ a := by
  by_contra! small
  have dec : log ((3:ℝ)^a) < log ((2:ℝ)^p) := by
    rw [log_pow,log_pow]; exact sub_pos.mp pos
  have lt : 3^a < 2^p := by
    exact_mod_cast (log_lt_log_iff (by positivity) (by positivity)).mp dec
  have q : (3:ℝ)^a / 2^p ≤ 70000000 / 70000001 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num),mul_comm 70000000]
    exact_mod_cast cf a p small lt
  have t := log_le_sub_one_of_pos (show (0:ℝ) < 3^a / 2^p by positivity)
  rw [log_div (by positivity) (by positivity),log_pow,log_pow] at t
  have lim : (m:ℝ) ≤ 21 := by exact_mod_cast few
  linarith only [cost,lim,q,t]

private theorem upper {n p a m : ℕ} (hp : 0 < p) (size : n < p^15)
    (dense : 5*p < 8*a) (few : m ≤ 21)
    (tel : (logb 2 3 - 1) * (a:ℝ) ≤
      (logb 2 3 ^ m - 1) * logb 2 ((n:ℝ)+1)) :
    a < 10781274 := by
  have lp : 0 < log 2 := log_pos (by norm_num)
  have lo : 1.58 ≤ logb 2 3 := (le_div_iff₀ lp).mpr
    (by linarith only [log_three_gt_d9,log_two_lt_d9])
  have hi : logb 2 3 ≤ 1.585 := (div_le_iff₀ lp).mpr
    (by linarith only [log_three_lt_d9,log_two_gt_d9])
  have pow : logb 2 3 ^ m ≤ 16000 := calc
    _ ≤ logb 2 3 ^ 21 := pow_le_pow_right₀ (by linarith only [lo]) few
    _ ≤ (1.585:ℝ)^21 := pow_le_pow_left₀ (by linarith only [lo]) hi _
    _ ≤ _ := by norm_num
  have nn : 0 ≤ logb 2 ((n:ℝ)+1) :=
    div_nonneg (log_nonneg (by simp)) lp.le
  have basic : 0.58 * (a:ℝ) ≤ 16000 * (log ((n:ℝ)+1) / log 2) := by
    change _ ≤ 16000 * logb 2 ((n:ℝ)+1)
    exact (mul_le_mul_of_nonneg_right (by linarith only [lo] : 0.58 ≤ logb 2 3-1)
      (Nat.cast_nonneg a)).trans (tel.trans
        (mul_le_mul_of_nonneg_right (by linarith only [pow]) nn))
  rw [← mul_div_assoc,le_div_iff₀ lp] at basic
  have bound := log_le_log (by positivity : 0 < (n:ℝ)+1)
    (show (n:ℝ)+1 ≤ (p:ℝ)^15 by exact_mod_cast size)
  rw [log_pow] at bound
  have tangent := log_le_sub_one_of_pos (show (0:ℝ) < p / 2^24 by positivity)
  rw [log_div (by positivity) (by positivity),log_pow] at tangent
  norm_num only [Nat.cast_ofNat] at bound tangent
  have ratio : 5*(p:ℝ) < 8*a := by exact_mod_cast dense
  by_contra! big
  have ge : 10781274 ≤ (a:ℝ) := by exact_mod_cast big
  have prod := mul_le_mul_of_nonneg_left (by linarith only [log_two_gt_d9] : 1/2 ≤ log 2)
    (by linarith only [ge] : 0 ≤ 0.58*(a:ℝ)-16000*15*24)
  linarith only [ge,basic,bound,tangent,ratio,prod]

theorem twenty_two (runs : Collatz.S.S0292) (cf : Collatz.S.S0293)
    (tele : Collatz.S.S0219) (length : Collatz.S.S0183) (density : Collatz.S.S0004)
    {x p : ℕ} (hx : 3 ≤ x) (hp : 0 < p) (cycle : T^[p] x = x) :
    22 ≤ turns x p := by
  obtain ⟨n,hn,cy,low,_,same,_⟩ := rotate hx hp cycle
  rw [← same]
  by_contra! short
  have few : turns n p ≤ 21 := by omega
  obtain ⟨pos,cost⟩ := runs n p hn hp cy
  have le := lower cf pos cost few
  have pn : 0 < n := by omega
  have size : n < p^15 := by
    rcases length n p pn hp cy low with h | h
    · omega
    exact h.2
  have freq : 5*p < 8*oddCount T n p := by
    by_contra! sparse
    have := density n p pn hp cy sparse
    omega
  exact le.not_gt (upper hp size freq few (tele n p hn hp cy))

end Collatz.P.S0295Aux

theorem Collatz.P.S0295 : Collatz.S.S0295 := by
  intro runs cf tele length density x p hx hp cy
  exact (by decide : 21 ≤ 22).trans
    (Collatz.P.S0295Aux.twenty_two runs cf tele length density hx hp cy)
