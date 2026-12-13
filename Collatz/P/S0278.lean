import Collatz.S.S0278
import Collatz.Known.Sol.T003
import Collatz.Known.Sol.T015
import Collatz.P.S0039

namespace Collatz.P.S0278Aux

/-- A periodic point above the cutoff would have no smaller
value during a period, by applying the hypothesis at its return. -/
theorem minimal (late : Collatz.S.S0276) {x p : ℕ} (big : 4614 < x)
    (pos : 0 < p) (back : T^[p] x = x) (i : ℕ) (le : i ≤ p) :
    x ≤ T^[i] x := by
  have cross := ((Loop.T003_proved.2 x p (by omega) pos).mp back).1
  exact le_of_not_gt fun dip => (late x i p big le dip cross).ne back

end Collatz.P.S0278Aux

open Collatz Collatz.P.S0278Aux in
theorem Collatz.P.S0278 : Collatz.S.S0278 := by
  intro late x p hx hp back
  by_cases small : x ≤ 4614
  · exact Loop.periodic_reach_one hp back (P.S0039Aux.verified_4614 x hx small)
  have low : x ≤ T x := minimal late (by omega) hp back 1 hp
  have high : x < T x := by
    unfold T at low ⊢
    split at low <;> split <;> omega
  have rot : T^[p] (T x) = T x := by
    rw [←Function.iterate_succ_apply,Function.iterate_succ_apply',back]
  have last := minimal late (by omega : 4614 < T x) hp rot (p-1) (by omega)
  rw [←Function.iterate_succ_apply,show (p-1).succ = p by omega,back] at last
  exact (high.not_ge last).elim
