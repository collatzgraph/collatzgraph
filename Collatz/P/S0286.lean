import Collatz.S.S0286
import Collatz.P.S0285

/-!
A nonempty exceptional set contains all ancestors of an off-cycle
ternary unit at most 16 times the given exception. We obtain a uniform
power 19/25, with no distinction between cycles and escaping orbits.
-/

namespace Collatz.P.S0286Aux

open Loop

private theorem back (n m : ℕ) (r : Reaches T n m) (bad : ¬Reaches T m 1) :
    ¬Reaches T n 1 := by
  obtain ⟨a,ha⟩ := r
  rintro ⟨b,hb⟩
  have e : T^[b] m = T^[a] 1 := by
    rw [←ha, ←Function.iterate_add_apply, Nat.add_comm b a, Function.iterate_add_apply,hb]
  apply bad
  rcases iter_one a with h|h
  · exact ⟨b,e.trans h⟩
  · exact ⟨b+1,by rw [Function.iterate_succ_apply',e,h,T_two]⟩

private theorem head {p : ℕ} (bad : ¬Reaches T p 1) (j : ℕ) :
    ¬Reaches T (T^[j] p) 1 := fun r => bad (reaches_trans ⟨j,rfl⟩ r)

theorem power {p X : ℕ} (hp : 0 < p) (bad : ¬Reaches T p 1) (hx : p ≤ X) :
    X^19 ≤ (45 * (Set.ncard {n : ℕ | 0 < n ∧ n ≤ X ∧ ¬Reaches T n 1}))^25 * (16*p)^19 :=
  S0285Aux.basin (fun n => ¬Reaches T n 1) back hp (head bad) hx

theorem count {p X : ℕ} (hp : 0 < p) (bad : ¬Reaches T p 1) (hx : p ≤ X) :
    X ≤ 32400*p * (Set.ncard {n : ℕ | 0 < n ∧ n ≤ X ∧ ¬Reaches T n 1})^3 :=
  S0285Aux.cube (fun n => ¬Reaches T n 1) back hp (head bad) hx

end Collatz.P.S0286Aux

theorem Collatz.P.S0286 : Collatz.S.S0286 := by
  intro p hp bad
  exact ⟨32400*p,by positivity,fun _ hx => Collatz.P.S0286Aux.count hp bad hx⟩
