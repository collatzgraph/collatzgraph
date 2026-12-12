import Collatz.S.S0198

open Collatz in
theorem Collatz.P.S0198 : Collatz.S.S0198 := by
  intro isolated n hn
  obtain ⟨k, hit | four⟩ := isolated n hn
  · refine ⟨k + 1, ?_⟩
    rw [Function.iterate_succ_apply', hit]
    decide
  · exact ⟨k, by omega, by omega⟩
