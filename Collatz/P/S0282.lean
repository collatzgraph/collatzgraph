import Collatz.S.S0282
import Collatz.Known.Sol.T015

namespace Collatz.P.S0282Aux

/-- No first-hit condition is needed in a backward construction once
the target is known to reach 1 and lies outside the terminal cycle. -/
theorem first {m n k : ℕ} (hm : 3 ≤ m) (good : Reaches T m 1)
    (arrive : T^[k] n = m) (j : ℕ) (lt : j < k) : T^[j] n ≠ m := by
  intro earlier
  have back : T^[k-j] m = m := by
    conv_lhs => rw [←earlier, ←Function.iterate_add_apply, Nat.sub_add_cancel lt.le]
    exact arrive
  have := Loop.periodic_reach_one (Nat.sub_pos_of_lt lt) back good
  omega

end Collatz.P.S0282Aux

open Collatz.P.S0282Aux in
theorem Collatz.P.S0282 : Collatz.S.S0282 := by
  intro goal slow m hm unit K
  obtain ⟨n,k,hk,arrive,rate⟩ := slow m hm unit K
  exact ⟨n,k,hk,arrive,first hm (goal m (by omega)) arrive,rate⟩
