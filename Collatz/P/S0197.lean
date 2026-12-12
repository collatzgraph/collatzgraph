import Collatz.S.S0197
import Collatz.Known.Sol.T003

namespace Collatz.P.S0197Aux

open Collatz.Loop

/-- After an even input congruent to six modulo eight the next two
inputs are odd. The smallest additive constant comes from odd, odd, even. -/
theorem three (x : ℕ) (a : x % 2 = 0 → x % 8 = 6)
    (b : T x % 2 = 0 → T x % 8 = 6) :
    9 * (x + 5) ≤ 8 * (T (T (T x)) + 5) := by
  rcases Nat.mod_two_eq_zero_or_one x with he | ho
  · have := a he
    have e := two_T_even' he
    have o := two_T_odd' (show T x % 2 = 1 by omega)
    have p := two_T_odd' (show T (T x) % 2 = 1 by omega)
    omega
  have o := two_T_odd' ho
  rcases Nat.mod_two_eq_zero_or_one (T x) with he | hp
  · have := b he
    have e := two_T_even' he
    have p := two_T_odd' (show T (T x) % 2 = 1 by omega)
    omega
  have p := two_T_odd' hp
  rcases Nat.mod_two_eq_zero_or_one (T (T x)) with he | hq
  · have e := two_T_even' he
    omega
  · have q := two_T_odd' hq
    omega

/-- The three-step subsequence grows geometrically after a shift by 5. -/
theorem geometric (n : ℕ) (h : ∀ k, T^[k] n % 2 = 0 → T^[k] n % 8 = 6) (m : ℕ) :
    9 ^ m * (n + 5) ≤ 8 ^ m * (T^[3 * m] n + 5) ∧ n + m ≤ T^[3 * m] n := by
  induction m with
  | zero => simp
  | succ m ih =>
    have next := h (3 * m + 1)
    rw [Function.iterate_succ_apply'] at next
    have gain := three _ (h (3 * m)) next
    rw [Nat.mul_succ 3 m, Nat.add_comm (3 * m), Function.iterate_add_apply]
    change _ ≤ 8 ^ (m+1) * (T (T (T (T^[3*m] n))) + 5) ∧
      n + (m+1) ≤ T (T (T (T^[3*m] n)))
    refine ⟨?_, by omega⟩
    rw [pow_succ', pow_succ']
    nlinarith only [Nat.mul_le_mul_left 9 ih.1, Nat.mul_le_mul_left (8 ^ m) gain]

end Collatz.P.S0197Aux

theorem Collatz.P.S0197 : Collatz.S.S0197 := by
  intro n hn h B
  exact ⟨3 * B, (Nat.lt_add_of_pos_left hn).trans_le (Collatz.P.S0197Aux.geometric n h B).2⟩
