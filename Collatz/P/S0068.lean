import Collatz.S.S0068
import Collatz.P.S0039
import Collatz.Known.Sol1
import Collatz.Known.Sol2

namespace Collatz.P.S0068Aux
open Collatz

theorem reaches_at_iff (n i : ℕ) : Reaches T (T^[i] n) 1 ↔ Reaches T n 1 := by
  constructor
  · rintro ⟨k,h⟩
    exact ⟨k+i,by rwa [Function.iterate_add_apply]⟩
  · rintro ⟨k,h⟩
    have ht : T^[k] (T^[i] n) = T^[i] 1 := by
      rw [← Function.iterate_add_apply,Nat.add_comm,Function.iterate_add_apply,h]
    rcases iter_one i with h1 | h2
    · exact ⟨k,ht.trans h1⟩
    · exact ⟨k+1,by rw [Function.iterate_succ_apply',ht,h2,T_two]⟩

end Collatz.P.S0068Aux

open Collatz Collatz.P.S0039Aux Collatz.P.S0068Aux in
theorem Collatz.P.S0068 : Collatz.S.S0068 := by
  intro C hverified hdip x hx
  have hpar (y j : ℕ) (hy : 0 < y) (hc : 3^(oddCount T y j) < 2^j)
      (hr : y ≤ T^[j] y) : Reaches T y 1 := by
    obtain ⟨i,_,_,hsmall⟩ := hdip y j hy hc hr
    exact (reaches_at_iff y i).mp (hverified _ (Collatz.iter_pos hy i) hsmall)
  by_contra hxnever
  classical
  have hex : ∃ n, 0 < n ∧ ¬ Reaches T n 1 := ⟨x,hx,hxnever⟩
  let m := Nat.find hex
  obtain ⟨hm,hmnever⟩ : 0 < m ∧ ¬ Reaches T m 1 := Nat.find_spec hex
  have hmin (k : ℕ) : m ≤ T^[k] m :=
    Nat.find_min' hex ⟨Collatz.iter_pos hm k,fun h => hmnever ((reaches_at_iff m k).mp h)⟩
  have hodd : m % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one m with he | ho
    · have h := hmin 1
      change m ≤ T m at h
      have := two_T_even he
      omega
    · exact ho
  have hcoef (k : ℕ) : 2^k ≤ 3^(oddCount T m k) := by
    by_contra! h
    exact hmnever (hpar m k hm h (hmin k))
  -- Choose a nearby power ratio, then prepend exactly the missing halvings.
  obtain ⟨a,b,ha,hgap,hnear⟩ := exists_approx_two_over_three (3*m) (by omega)
  obtain ⟨k,hk⟩ := oddCount_surj_of_ge hcoef a
  have hkpos : 1 ≤ k := by
    by_contra! h
    obtain rfl : k = 0 := by omega
    simp [oddCount] at hk
    omega
  have hkb : k ≤ b := by
    have h := hcoef k
    rw [hk] at h
    by_contra! hgt
    have := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hgt.le
    omega
  let e := b-k
  have he : e+k=b := by dsimp [e]; omega
  let y := 2^e*m
  obtain ⟨hym,hcount⟩ := iter_two_pow_mul m e
  have hstep : T^[b] y = T^[k] m := by
    rw [← he,Nat.add_comm,Function.iterate_add_apply,hym]
  have hcount' : oddCount T y b = a := by
    rw [← he,oddCount_add,hcount,hym,Nat.zero_add,hk]
  have hr : y ≤ T^[b] y := by
    rw [hstep]
    have hg := odd_lower_bound hodd k hkpos
    rw [hk] at hg
    suffices h : 3*2^k*y ≤ 3*2^k*T^[k] m from Nat.le_of_mul_le_mul_left h (by positivity)
    calc
      3*2^k*y = 3*m*2^b := by dsimp [y]; rw [← he,pow_add]; ring
      _ ≤ (3*m+1)*3^a := hnear
      _ ≤ 3*(2^k*T^[k] m) := hg
      _ = _ := by ring
  have hy : Reaches T y 1 := hpar y b (by dsimp [y]; positivity) (by rwa [hcount']) hr
  have hmreach := (reaches_at_iff y e).mpr hy
  rw [show T^[e] y = m from hym] at hmreach
  exact hmnever hmreach
