import Collatz.S.S0072
import Collatz.Known.Sol1
import Collatz.Known.Sol2

namespace Collatz.P.S0072Aux
open Collatz

theorem first_odd_le (j n : ℕ) (hn : 0 < n) (hj : 0 < j) (hr : n ≤ T^[j] n) :
    ∃ i < j, T^[i] n % 2 = 1 ∧ T^[i] n ≤ n := by
  induction j generalizing n with
  | zero => omega
  | succ k ih =>
    rcases Nat.mod_two_eq_zero_or_one n with he | ho
    · have hh := two_T_even he
      have hlt : T n < n := by omega
      rw [Function.iterate_succ_apply] at hr
      have hk : 0 < k := by
        by_contra! hz
        obtain rfl : k = 0 := by omega
        simp at hr
        omega
      obtain ⟨i,hi,ho,hl⟩ := ih (T n) (T_pos hn) hk (by omega)
      exact ⟨i+1, by omega, by rwa [Function.iterate_succ_apply],
        by rw [Function.iterate_succ_apply]; omega⟩
    · exact ⟨0, by omega, ho, le_rfl⟩

end Collatz.P.S0072Aux

theorem Collatz.P.S0072 : Collatz.S.S0072 := by
  intro h n j hn hc hr
  have hj : 0 < j := by
    by_contra! hz
    obtain rfl : j = 0 := by omega
    simp [Collatz.oddCount] at hc
  obtain ⟨i,hi,ho,hl⟩ := S0072Aux.first_odd_le j n hn hj hr
  have hsmall : n ≤ 4614 := by
    by_cases hb : 2 < n
    · exact h n j hb hc hr
    · omega
  exact ⟨i,hi,ho,by omega⟩
