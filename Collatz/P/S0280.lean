import Collatz.S.S0280
import Collatz.P.S0153
import Collatz.P.S0004
import Collatz.Known.Sol.T003

/-!
At the first odd point x on a least period, replace x by the other
preimage 3x+1 of T x. This leaves the cycle and loses exactly one odd
step. The odd density on the period pays for that step. Extend the new
off-cycle point with the usual slow ancestry theorem.
-/

namespace Collatz.P.S0280Aux

open S0021Aux

private theorem first_odd (m p : ℕ) (h : 0 < oddCount T m p) :
    ∃ t k, p = t + (k+1) ∧ oddCount T m t = 0 ∧ T^[t] m % 2 = 1 := by
  induction p with
  | zero => simp [oddCount] at h
  | succ p ih =>
    by_cases z : oddCount T m p = 0
    · rw [oddCount,z] at h
      exact ⟨p,0,rfl,z,by omega⟩
    obtain ⟨t,k,r,u,v⟩ := ih (by omega)
    exact ⟨t,k+1,by omega,u,v⟩

private theorem credit {a p : ℕ} (hp : 0<p) (heavy : 5*p < 8*a)
    (small : 3^a < 2^p) : 14*p + 29 ≤ 29*a := by
  by_contra! bad
  have ta : a ≤ 3 := by omega
  have lim : p ≤ 3 := by by_cases h : a = 3 <;> omega
  have low : 1 ≤ p := hp
  interval_cases p
  · have := Nat.pow_le_pow_right (show 0<3 by decide) (by omega : 1 ≤ a)
    norm_num at small this
    omega
  · have := Nat.pow_le_pow_right (show 0<3 by decide) (by omega : 2 ≤ a)
    norm_num at small this
    omega
  · have := Nat.pow_le_pow_right (show 0<3 by decide) (by omega : 2 ≤ a)
    norm_num at small this
    omega

theorem strict (slow : S.S0153) : S.S0280 := by
  classical
  intro m hm unit K
  by_cases cyc : ∃ p, 0 < p ∧ T^[p] m = m
  · let p := Nat.find cyc
    obtain ⟨hp,back⟩ : 0<p ∧ T^[p] m = m := Nat.find_spec cyc
    have heavy : 5*p < 8*oddCount T m p := by
      by_contra! weak
      have := S0004 m p (by omega) hp back weak
      omega
    have room := credit hp heavy (((Loop.T003_proved.2 m p (by omega) hp).mp back).1)
    obtain ⟨t,d,eq,z,odd⟩ := first_odd m p (by omega)
    let x := T^[t] m
    let y := 3*x+1
    have ox : x%2=1 := odd
    have ey : y%2=0 := by dsimp [y]; omega
    have pair : T y = T x := by
      unfold T
      rw [ite_eq_left ey,ite_eq_right (by omega)]
    have away : T^[p] y ≠ y := by
      have rot : T^[p] x = x := by
        dsimp [x]
        rw [←Function.iterate_add_apply,add_comm,Function.iterate_add_apply,back]
      have same : T^[p] y = T^[p] x := by
        obtain ⟨q,r⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
        rw [r, Function.iterate_succ_apply, pair, Function.iterate_succ_apply]
      exact fun h => by have : y=x := h.symm.trans (same.trans rot); omega
    have tail : T^[d+1] y = m := by
      rw [Function.iterate_succ_apply,pair,←Function.iterate_succ_apply]
      change T^[d+1] (T^[t] m) = m
      rw [←Function.iterate_add_apply,add_comm,←eq,back]
    have bill : 14*(d+1) ≤ 29*oddCount T y (d+1) := by
      have cost : oddCount T m p = 1+oddCount T y (d+1) := by
        rw [eq,ocAdd,z,zero_add,ocSL,ocSL y,ey,pair,odd]
        simp [x]
      omega
    obtain ⟨n,k,hk,v,rate⟩ := slow y (by dsimp [y]; omega) (by dsimp [y]; omega) K
    refine ⟨n,k+(d+1),by omega,?_,?_,?_⟩
    · rw [add_comm,Function.iterate_add_apply,v,tail]
    · intro j lt early
      by_cases le : j ≤ k
      · have reach : T^[k-j] m = y := by
          rw [←early, ←Function.iterate_add_apply,Nat.sub_add_cancel le,v]
        apply away
        rw [←reach,←Function.iterate_add_apply,add_comm,Function.iterate_add_apply,back]
      · apply Nat.find_min cyc (show k+(d+1)-j < p by omega)
        refine ⟨by omega,?_⟩
        conv_lhs => rw [←early,←Function.iterate_add_apply,Nat.sub_add_cancel lt.le]
        rw [add_comm,Function.iterate_add_apply,v,tail]
    · rw [ocAdd,v]; omega
  · obtain ⟨n,k,hk,v,rate⟩ := slow m hm unit K
    refine ⟨n,k,hk,v,?_,rate⟩
    intro j lt early
    apply cyc
    refine ⟨k-j,by omega,?_⟩
    conv_lhs => rw [←early,←Function.iterate_add_apply,Nat.sub_add_cancel lt.le]
    exact v

end Collatz.P.S0280Aux

theorem Collatz.P.S0280 : Collatz.S.S0280 :=
  Collatz.P.S0280Aux.strict Collatz.P.S0153
