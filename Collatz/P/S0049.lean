import Collatz.S.S0049
import Collatz.Known.Sol.T004

open Collatz in
theorem Collatz.P.S0049 : Collatz.S.S0049 := by
  classical
  intro hscale n _
  by_contra hunbounded
  obtain ⟨X, hnX, hdrop⟩ := hscale (n + 1)
  have hex := Loop.eventually_ge n hunbounded X
  let start := Nat.find hex
  have htail : ∀ i, start ≤ i → X ≤ T^[i] n := Nat.find_spec hex
  have hpos : 0 < start := by
    by_contra! h
    have hbound : X ≤ n := by simpa using htail 0 h
    omega
  -- Immediately before the first tail entirely above X, the orbit was below X.
  obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  have hprev : T^[s] n < X := by
    by_contra! h
    apply Nat.find_min hex (show s < start by omega)
    intro i hi
    rcases eq_or_lt_of_le hi with rfl | hlt
    · exact h
    · exact htail i (by omega)
  have hcross : 2 * T^[start] n < 3 * X := by
    rw [hs, Function.iterate_succ_apply']
    have step (v : ℕ) : 2 * T v ≤ 3 * v + 1 := by unfold T; split <;> omega
    have := step (T^[s] n)
    omega
  -- The least value of this tail lies inside the clean interval.
  have hvalues : ∃ m : ℕ, ∃ i, start ≤ i ∧ T^[i] n = m :=
    ⟨T^[start] n, start, le_rfl, rfl⟩
  obtain ⟨i, hi, heq⟩ := Nat.find_spec hvalues
  have hlo : X ≤ Nat.find hvalues := heq ▸ htail i hi
  have hhi := Nat.find_min' hvalues (show ∃ j, start ≤ j ∧ T^[j] n = T^[start] n from
    ⟨start, le_rfl, rfl⟩)
  obtain ⟨k, hk⟩ := hdrop _ hlo (by omega)
  apply hk.not_ge
  apply Nat.find_min' hvalues
  exact ⟨k + i, by omega, by rw [Function.iterate_add_apply, heq]⟩
