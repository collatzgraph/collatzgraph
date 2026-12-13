import Collatz.S.S0279
import Collatz.Known.Sol.T003
import Collatz.P.S0039

/-! With no coefficient drop, the unscaled orbit cannot supply
the paradoxical segment. Every positive padding already supplies
the earlier strict drop needed by the late-paradox hypothesis. -/

open Collatz in
theorem Collatz.P.S0279 : Collatz.S.S0279 := by
  intro late rt n hn
  by_contra fail
  have heavy (j : ℕ) : 2^j ≤ 3^oddCount T n j :=
    not_lt.mp (fun c => fail ⟨j,c⟩)
  have floor (j : ℕ) : n ≤ T^[j] n := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<2^j)
    rw [Loop.T003_proved.1]
    exact (Nat.mul_le_mul_right n (heavy j)).trans (Nat.le_add_right _ _)
  have big : 4614 < n := by
    by_contra! low
    obtain ⟨k,h⟩ := P.S0039Aux.verified_4614 n (by omega) low
    have := floor k
    omega
  obtain ⟨e,j,_,cross,up⟩ := rt n (by omega) floor
  cases e with
  | zero =>
    simp only [pow_zero,one_mul] at cross
    exact (heavy j).not_gt cross
  | succ e =>
    rw [pow_succ',mul_assoc] at cross up
    have b : n ≤ 2^e*n := Nat.le_mul_of_pos_left _ (by positivity)
    have p : 1 ≤ j := by
      by_contra! h
      rw [show j=0 by omega,pow_zero] at cross
      exact cross.not_ge (Nat.one_le_pow _ _ (by decide))
    apply up.not_gt
    apply late _ 1 j (by omega) p _ cross
    rw [Function.iterate_one,T,ite_eq_left (by omega)]
    omega
