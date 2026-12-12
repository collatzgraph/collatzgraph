import Collatz.S.S0181
import Collatz.Known.Sol.T015

namespace Collatz.P.S0181Aux

open Collatz.Loop

/-- Weak CST already excludes nontrivial cycles, without any global boundedness assumption. -/
theorem no_cycles (weak : Collatz.S.S0173) (affine : T003_statement) :
    NoNontrivialCycle := by
  intro x p hx hp cyc
  apply periodic_reach_one hp cyc
  suffices ∀ y : ℕ, 0 < y → T^[p] y = y → Reaches T y 1 from this x hx cyc
  intro y
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    intro hy hper
    by_cases h : y = 1
    · exact ⟨0, h⟩
    have cross := ((affine.2 y p hy hp).mp hper).1
    obtain ⟨j, drop⟩ := (weak y (by omega)).mp ⟨p, cross⟩
    have next : T^[p] (T^[j] y) = T^[j] y := by
      rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hper]
    obtain ⟨k, hk⟩ := ih _ drop (iter_pos hy j) next
    exact ⟨k + j, by rw [Function.iterate_add_apply, hk]⟩

end Collatz.P.S0181Aux

theorem Collatz.P.S0181 : Collatz.S.S0181 :=
  fun weak affine _ => Collatz.P.S0181Aux.no_cycles weak affine
