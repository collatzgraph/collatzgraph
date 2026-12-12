import Collatz.S.S0200
import Collatz.P.S0147
import Collatz.P.S0081
import Collatz.P.S0094
import Collatz.Known.Sol.T004

namespace Collatz.P.S0200Aux

open Collatz Collatz.P.S0081Aux

/-- A bound on bad heads gives polynomial stopping above the same bound. -/
theorem stops (h : S.S0199) :
    ∃ B : ℕ, ∀ m : ℕ, B < m → ∃ i, i ≤ (4 * m)^20 ∧ T^[i] m < m := by
  obtain ⟨B, dip⟩ := h
  refine ⟨B, fun m hm => ?_⟩
  by_contra! floor
  have odd : m % 2 = 1 := by
    by_contra he
    have h1 := floor 1 (Nat.one_le_pow 20 _ (by omega))
    simp [T, show m % 2 = 0 by omega] at h1
    omega
  obtain ⟨e, j, _, hj, fall, rise⟩ := P.S0147 m (by omega) floor
  obtain ⟨i, hi, _, small⟩ := dip m e j odd hm fall rise
  rcases lt_or_ge i e with h | h
  · rw [iterate_T_two_pow_mul_lt m e i h] at small
    exact small.not_ge (Nat.le_mul_of_pos_left m (by positivity))
  · have eq : T^[i] (2 ^ e * m) = T^[i - e] m := by
      conv_lhs => rw [← Nat.sub_add_cancel h, Function.iterate_add_apply,
        iterate_T_two_pow_mul]
    rw [eq] at small
    exact small.not_ge (floor _ (by omega))

end Collatz.P.S0200Aux

open Collatz Collatz.Loop Collatz.P.S0200Aux in
theorem Collatz.P.S0200 : Collatz.S.S0200 := by
  classical
  intro h
  obtain ⟨B, drop⟩ := stops h
  apply P.S0094.mpr
  intro n _
  by_contra unbounded
  obtain ⟨K, large⟩ := eventually_ge n unbounded (B + 1)
  have ex : ∃ m : ℕ, ∃ t, K ≤ t ∧ T^[t] n = m := ⟨_, K, le_rfl, rfl⟩
  obtain ⟨t, ht, eq⟩ := Nat.find_spec ex
  have big := large t ht
  rw [eq] at big
  obtain ⟨i, _, lt⟩ := drop _ big
  exact lt.not_ge (Nat.find_min' ex ⟨i + t, by omega, by rw [Function.iterate_add_apply, eq]⟩)
