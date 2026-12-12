import Collatz.S.S0190
import Collatz.P.S0131
import Collatz.P.S0172
import Collatz.Known.Sol.T003
import Collatz.Known.Sol1

namespace Collatz.P.S0190Aux

/-- Discounting by a third of the sum of reciprocals already pays for every additive correction.
This estimate needs neither logarithms nor a restriction on the length of the prefix. -/
theorem discounted {n : ℕ} (hn : 0 < n) (t : ℕ) :
    (1 - (∑ j ∈ Finset.range t, (1 : ℝ) / (T^[j] n : ℝ)) / 3) *
      (2 ^ t * (T^[t] n : ℝ)) ≤ 3 ^ oddCount T n t * (n : ℝ) := by
  induction t with
  | zero => simp [oddCount]
  | succ t ih =>
    let x := T^[t] n
    let s := ∑ j ∈ Finset.range t, (1 : ℝ) / (T^[j] n : ℝ)
    have hx : 0 < (x : ℝ) := by exact_mod_cast iter_pos hn t
    have hs : 0 ≤ s := Finset.sum_nonneg fun _ _ => by positivity
    have step : (1 - (s + 1 / (x : ℝ)) / 3) * (2 * (T x : ℝ)) ≤
        3 ^ (x % 2) * ((1 - s / 3) * (x : ℝ)) := by
      rcases Nat.mod_two_eq_zero_or_one x with he | ho
      · have eq : 2 * (T x : ℝ) = (x : ℝ) := by exact_mod_cast Loop.two_T_even' he
        rw [eq, he, pow_zero, one_mul]
        exact mul_le_mul_of_nonneg_right (by linarith [show 0 < 1 / (x : ℝ) by positivity]) hx.le
      · have eq : 2 * (T x : ℝ) = 3 * (x : ℝ) + 1 := by exact_mod_cast Loop.two_T_odd' ho
        rw [eq, ho, pow_one]
        have cancel : 1 / (x : ℝ) * x = 1 := one_div_mul_cancel hx.ne'
        linarith [show 0 < 1 / (x : ℝ) by positivity]
    rw [Finset.sum_range_succ, Function.iterate_succ_apply', oddCount,
      pow_add (3 : ℝ), pow_succ (2 : ℝ)]
    change (1 - (s + 1 / (x : ℝ)) / 3) * (2 ^ t * 2 * (T x : ℝ)) ≤
      3 ^ oddCount T n t * 3 ^ (x % 2) * (n : ℝ)
    calc
      _ = 2 ^ t * ((1 - (s + 1 / (x : ℝ)) / 3) * (2 * (T x : ℝ))) := by ring
      _ ≤ 2 ^ t * (3 ^ (x % 2) * ((1 - s / 3) * (x : ℝ))) :=
        mul_le_mul_of_nonneg_left step (by positivity)
      _ = 3 ^ (x % 2) * ((1 - s / 3) * (2 ^ t * (x : ℝ))) := by ring
      _ ≤ 3 ^ (x % 2) * (3 ^ oddCount T n t * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left ih (by positivity)
      _ = _ := by ring

/-- Use a whole block of 54 shells, whose reciprocal bound shrinks by a factor of 32. -/
theorem shells {r n : ℕ} (hr : 0 < r) (hn : 0 < n)
    (large : 32 * 960 ^ 54 * r ^ 54 ≤ n) :
    ∃ M : ℕ, 32 ^ M ≤ n ∧
      ((r : ℝ) + 1) * (480 * (15 / 16 : ℝ) ^ M) ≤ 1 := by
  let M := Nat.log 32 n
  refine ⟨M, Nat.pow_log_le_self _ hn.ne', ?_⟩
  have scale : (480 * (r + 1)) ^ 54 ≤ 32 ^ M := by
    have lt : n < 32 ^ (M + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 32) n
    rw [pow_succ, Nat.mul_comm] at lt
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 32)
    calc
      _ ≤ 32 * (960 * r) ^ 54 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = 32 * 960 ^ 54 * r ^ 54 := by rw [mul_pow, Nat.mul_assoc]
      _ ≤ _ := large.trans lt.le
  have h : (480 * ((r : ℝ) + 1)) ^ 54 ≤ 32 ^ M := by exact_mod_cast scale
  have shrink : (15 / 16 : ℝ) ^ 54 ≤ 1 / 32 := by norm_num
  have key : (480 * ((r : ℝ) + 1) * (15 / 16 : ℝ) ^ M) ^ 54 ≤ 1 := calc
    _ = (480 * ((r : ℝ) + 1)) ^ 54 * ((15 / 16 : ℝ) ^ 54) ^ M := by
      rw [mul_pow, ← pow_mul, Nat.mul_comm M, pow_mul]
    _ ≤ (32 : ℝ) ^ M * (1 / 32) ^ M := by gcongr
    _ = 1 := by rw [← mul_pow]; norm_num
  rw [mul_left_comm, ← mul_assoc]
  exact le_of_not_gt fun gt => (one_lt_pow₀ gt (by decide : (54 : ℕ) ≠ 0)).not_ge key

/-- The power 54 suffices in place of 60. -/
theorem uniform {r n : ℕ} (hr : 0 < r) (hn : 2 ≤ n) (large : 32 * 960 ^ 54 * r ^ 54 ≤ n)
    (heavy : ∀ k, 2 ^ k ≤ 3 ^ oddCount T n k) (t : ℕ) :
    r * (2 ^ t * T^[t] n) ≤ (r + 1) * (3 ^ oddCount T n t * n) := by
  have pos : 0 < n := by omega
  have div : ∀ B : ℕ, ∃ j, B < T^[j] n := by
    intro B
    by_contra! bounded
    obtain ⟨j, _, cross⟩ := Collatz.P.S0172 n B hn bounded
    exact cross.not_ge (heavy j)
  obtain ⟨M, hM, small⟩ := shells hr pos large
  have floor : ∀ j, 32 ^ M ≤ T^[j] n := by
    intro j
    apply le_trans hM
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2 ^ j)
    rw [Loop.T003_affine]
    exact (Nat.mul_le_mul_right _ (heavy j)).trans (Nat.le_add_right _ _)
  let s := ∑ j ∈ Finset.range t, (1 : ℝ) / (T^[j] n : ℝ)
  have bound : ((r : ℝ) + 1) * s ≤ 3 :=
    (mul_le_mul_of_nonneg_left (Collatz.P.S0131 n pos div M t floor) (by positivity : 0 ≤ (r : ℝ) + 1)).trans (by linarith [small])
  have result : (r : ℝ) * (2 ^ t * (T^[t] n : ℝ)) ≤
      ((r : ℝ) + 1) * (3 ^ oddCount T n t * (n : ℝ)) := calc
    _ ≤ (((r : ℝ) + 1) * (1 - s / 3)) * (2 ^ t * (T^[t] n : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = ((r : ℝ) + 1) * ((1 - s / 3) * (2 ^ t * (T^[t] n : ℝ))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (discounted pos t) (by positivity)
  exact_mod_cast result

end Collatz.P.S0190Aux

theorem Collatz.P.S0190 : Collatz.S.S0190 := by
  refine ⟨32 * 960 ^ 54, ?_⟩
  intro r hr n hn large
  exact Collatz.P.S0190Aux.uniform hr hn
    ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hr (by decide : 54 ≤ 60))).trans large)
