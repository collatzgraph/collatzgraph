import Collatz.S.S0145
import Collatz.P.S0076

open Collatz Collatz.P.S0076Aux in
theorem Collatz.P.S0145 : Collatz.S.S0145 := by
  intro hdichotomy hverified hcst hdip n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases hsmall : n ≤ 1500000000
    · exact hverified n hn hsmall
    by_contra hnot
    have hmin (i : ℕ) : n ≤ T^[i] n := by
      by_contra! hi
      exact hnot (reaches_of_iterate (ih _ hi (iterate_T_pos hn i)))
    have hodd : n % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one n with heven | hodd
      · have h := hmin 1
        simp [T, heven] at h
        omega
      · exact hodd
    have hcoeff (i : ℕ) : 2 ^ i ≤ 3 ^ (oddCount T n i) := by
      by_contra! hi
      obtain ⟨j, _, hj⟩ := hcst hverified n i (by omega) hnot hi
      exact (hmin j).not_gt hj
    rcases hdichotomy n hn hmin with ⟨k, _, hshort⟩ | ⟨k, e, _, hbound, htight, hgap⟩
    · exact (hcoeff k).not_gt hshort
    · obtain ⟨i, _, hi⟩ := hdip n k e hodd (by omega) (fun i _ => hcoeff i) hbound htight hgap
      exact (hmin i).not_gt hi
