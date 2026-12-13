import Collatz.S.S0262

/-!
# Exact degree drift in every carry-less world

The highest nonzero bit of a carry-less product comes from a unique
pair of bits. Flipping the units bit does not affect division by two.
Keeping the endpoint positive permits even the degree-zero multiplier
and yields an identity for arbitrary prefixes.
-/

namespace Collatz.P.S0262Aux
open Collatz.D.CarryLessGeneral Finset

private theorem empty (f n : ℕ) : clMulAux f 0 n = 0 := by
  induction f generalizing n with
  | zero => rfl
  | succ f ih => simp [clMulAux,ih]

private theorem product (f m n : ℕ) (fuel : m ≤ f) (hm : 0 < m) (hn : 0 < n) :
    0 < clMulAux f m n ∧
    Nat.log 2 (clMulAux f m n) = Nat.log 2 m + Nat.log 2 n := by
  induction f generalizing m n with
  | zero => omega
  | succ f ih =>
    by_cases one : m=1
    · subst m
      simp [clMulAux,empty,hn]
    have high : 2 ≤ m := by omega
    let z := clMulAux f (m/2) (2*n)
    let b := if m%2=1 then n else 0
    let d := Nat.log 2 m + Nat.log 2 n
    obtain ⟨pos,h⟩ := ih (m/2) (2*n) (by omega) (by omega) (by omega)
    rw [Nat.mul_comm 2 n,Nat.log_mul_base (by decide) hn.ne'] at h
    have degree : Nat.log 2 z = d := by
      unfold z d
      rw [Nat.mul_comm 2 n,h,Nat.log_of_one_lt_of_le (by decide) high]
      omega
    have a : b < 2^d := by
      have p : 1 ≤ Nat.log 2 m := Nat.le_log_of_pow_le (by decide) high
      apply lt_of_le_of_lt (show b ≤ n by unfold b; split <;> omega)
      exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).trans_le
        (Nat.pow_le_pow_right (by decide) (by unfold d; omega))
    have lo : 2^d ≤ b ^^^ z := by
      by_contra! small
      have q := Nat.xor_lt_two_pow a small
      rw [←Nat.xor_assoc,Nat.xor_self,Nat.zero_xor] at q
      have r : 2^d ≤ z := degree ▸ Nat.pow_log_le_self 2 (show z ≠ 0 from pos.ne')
      omega
    have upper : z < 2^(d+1) := by
      rw [←degree]
      exact Nat.lt_pow_succ_log_self (by decide) _
    have hi := Nat.xor_lt_two_pow
      (a.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ d))) upper
    exact ⟨lt_of_lt_of_le (by positivity) lo, Nat.log_eq_of_pow_le_of_lt_pow lo hi⟩

theorem drift {m n : ℕ} (hm : 0<m) (k : ℕ) (pos : 0 < (CLG m)^[k] n) :
    Nat.log 2 ((CLG m)^[k] n) + k =
      Nat.log 2 n + ((range k).filter (fun i => (CLG m)^[i] n % 2 = 1)).card * Nat.log 2 m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply'] at pos ⊢
    let v := (CLG m)^[k] n
    have vp : 0 < v := by
      by_contra! tiny
      change 0 < CLG m v at pos
      simp [CLG,show v=0 by omega] at pos
    specialize ih vp
    rw [range_add_one,filter_insert]
    rcases Nat.mod_two_eq_zero_or_one v with h|h
    · rw [ite_eq_right (show ¬(CLG m)^[k] n % 2 = 1 from by change ¬v%2=1;omega),
        CLG,ite_eq_left h]
      rw [Nat.log_of_one_lt_of_le (by decide : 1<2) (show 2≤v by omega)] at ih
      unfold v at ih
      omega
    · rw [ite_eq_left h,card_insert_of_notMem (by simp),Nat.succ_mul,
        CLG,ite_eq_right (show v%2≠0 from by omega),Nat.xor_div_two,
        show 1/2=0 from rfl,Nat.xor_zero]
      have eq : CLG m v = clMulG m v / 2 := by
        simp [CLG,h,Nat.xor_div_two]
      rw [eq] at pos
      have t : Nat.log 2 (clMulG m v) = Nat.log 2 m + Nat.log 2 v :=
        (product m m v le_rfl hm vp).2
      rw [Nat.log_of_one_lt_of_le (by decide : 1<2) (show 2 ≤ clMulG m v by omega)] at t
      unfold v at t
      omega

end Collatz.P.S0262Aux

theorem Collatz.P.S0262 : Collatz.S.S0262 := by
  intro m n p odd pos e
  have h := Collatz.P.S0262Aux.drift (m:=m) (n:=n) (by omega) p (by rwa [e])
  rw [e] at h
  omega
