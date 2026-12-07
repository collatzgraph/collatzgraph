import Collatz.S.S0055
import Collatz.Known.Sol1

open Collatz in
theorem Collatz.P.S0055 : Collatz.S.S0055 := by
  intro hdip hver n hn hnever i j hj hrise
  by_contra! hcoefficient
  obtain ⟨s, _, _, hsmall⟩ := hdip _ j (iter_pos hn i) hj hcoefficient hrise
  obtain ⟨k, hk⟩ := hver _ (iter_pos (iter_pos hn i) s) hsmall
  exact hnever ⟨k + (s + i), by rwa [Function.iterate_add_apply, Function.iterate_add_apply]⟩
