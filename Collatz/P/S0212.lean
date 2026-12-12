import Collatz.S.S0212

/-!
# One-run rational cycles with arbitrarily late coefficient crossing

Use the parity word of q odds followed by k-q evens. Its rational periodic
point is (3^q - 2^q)/(2^k - 3^q), the one-run case of the rational cycle
formula (J. C. Lagarias, Acta Arith. 56 (1990), Theorem 2.1).
Two explicit changes of exponents keep 2^k/3^q in [27/20,29/20].
This makes the starts strictly between 2 and 3, independently of k.
The crossing is the first return and the orbit stays strictly above the
starting value between the two endpoints.
-/

namespace Collatz.P.S0212Aux
open Collatz.D

/-- Below 11/8 multiply the ratio by 256/243. Above it use 524288/531441.
The two images stay inside the same interval, so no approximation theorem
for logarithms is needed. -/
lemma exponents (B : ℕ) :
    ∃ q k : ℕ, 6 ≤ q ∧ q < k ∧ B < k ∧
      27 * 3^q ≤ 20 * 2^k ∧ 20 * 2^k ≤ 29 * 3^q := by
  induction B with
  | zero => exact ⟨6,10,by decide⟩
  | succ B ih =>
    obtain ⟨q,k,hq,hk,hB,lo,hi⟩ := ih
    by_cases h : 8 * 2^k ≤ 11 * 3^q
    · refine ⟨q+5,k+8,by omega,by omega,by omega,?_⟩
      rw [pow_add,pow_add]
      norm_num
      omega
    · refine ⟨q+12,k+19,by omega,by omega,by omega,?_⟩
      rw [pow_add,pow_add]
      norm_num
      omega

private lemma gap (q : ℕ) (h : 6 ≤ q) : 10 * 2^q < 3^q := by
  induction q, h using Nat.le_induction with
  | base => decide
  | succ q _ ih => rw [pow_succ,pow_succ]; omega

private lemma denominator {q k : ℕ} (hq : 0 < q) (hk : 0 < k) (h : 3^q < 2^k) :
    (2^k - 3^q) % 2 = 1 ∧ (2^k - 3^q) % 3 ≠ 0 := by
  have a : 3^q%2 = 1 := by
    clear h hq
    induction q with
    | zero => decide
    | succ q ih => rw [pow_succ]; omega
  have b : 2^k%3 ≠ 0 := by
    clear h hk
    induction k with
    | zero => decide
    | succ k ih => rw [pow_succ]; omega
  have c : 2^k%2 = 0 := by
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [pow_succ]; omega
  have e : 3^q%3 = 0 := by
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
    rw [pow_succ]; omega
  omega

/-- During the first run the shifted numerator is multiplied by 3/2
at each step. Its remaining powers of two force the parity. -/
lemma rising {x d q c : ℕ} (hd : d%2 = 1) (h : x+d = 2^q*c)
    (i : ℕ) (hi : i ≤ q) :
    (T3d d)^[i] x + d = 2^(q-i) * (3^i*c) ∧
    oddCount (T3d d) x i = i ∧ x ≤ (T3d d)^[i] x ∧
    (0 < i → x < (T3d d)^[i] x) := by
  induction i with
  | zero => simp [h,oddCount]
  | succ i ih =>
    obtain ⟨eq,oc,le,_⟩ := ih (by omega)
    rw [show q-i = q-(i+1)+1 by omega,pow_succ',mul_assoc] at eq
    have ho : (T3d d)^[i] x % 2 = 1 := by omega
    have step : 2 * ((T3d d)^[i+1] x + d) = 3 * ((T3d d)^[i] x + d) := by
      rw [Function.iterate_succ_apply']
      generalize (T3d d)^[i] x = y at ho ⊢
      simp [T3d,ho]
      omega
    refine ⟨?_,by rw [oddCount,oc,ho],by omega,by omega⟩
    rw [eq] at step
    rw [pow_succ' 3]
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    rw [step]
    ring

/-- After the last odd step the numerator is exactly 2^r times the
initial value. Thus the remaining r steps are all halvings. -/
lemma falling {x d q r : ℕ} (hx : 0 < x)
    (h : (T3d d)^[q] x = 2^r*x) (ho : oddCount (T3d d) x q = q)
    (j : ℕ) (hj : j ≤ r) :
    (T3d d)^[q+j] x = 2^(r-j)*x ∧
    oddCount (T3d d) x (q+j) = q ∧ (j < r → x < (T3d d)^[q+j] x) := by
  have aux (l : ℕ) (hl : l ≤ r) :
      (T3d d)^[q+l] x = 2^(r-l)*x ∧ oddCount (T3d d) x (q+l) = q := by
    induction l with
    | zero => simpa using And.intro h ho
    | succ l ih =>
      obtain ⟨eq,oc⟩ := ih (by omega)
      rw [show r-l = r-(l+1)+1 by omega,pow_succ',mul_assoc] at eq
      rw [← add_assoc,oddCount,oc,Function.iterate_succ_apply',eq]
      simp [T3d]
  obtain ⟨eq,oc⟩ := aux j hj
  refine ⟨eq,oc,fun hlt => ?_⟩
  rw [eq]
  exact lt_mul_of_one_lt_left hx (one_lt_pow₀ (by decide) (by omega))

/-- A strict first-return cycle in the open rational interval (2,3),
with the coefficient first dropping below one exactly at the return. -/
theorem cycles (B : ℕ) :
    ∃ d x k : ℕ, d%2 = 1 ∧ d%3 ≠ 0 ∧ B < k ∧ 2*d < x ∧ x < 3*d ∧
      3 ^ oddCount (T3d d) x k < 2^k ∧
      (∀ j < k, 2^j ≤ 3 ^ oddCount (T3d d) x j) ∧
      (T3d d)^[k] x = x ∧ (∀ j, 0 < j → j < k → x < (T3d d)^[j] x) := by
  obtain ⟨q,k,hq,hk,hB,lo,hi⟩ := exponents B
  have hg := gap q hq
  have hpos : 0 < 3^q := by positivity
  have cross : 3^q < 2^k := by omega
  let d := 2^k - 3^q
  let x := 3^q - 2^q
  let r := k-q
  let c := 2^r - 1
  obtain ⟨hd,hm⟩ := denominator (by omega : 0 < q) (by omega : 0 < k) cross
  have hsmall : 2*d < x ∧ x < 3*d := by unfold d x; omega
  have hx : 0 < x := by omega
  have qr : q+r = k := by unfold r; omega
  have he : 2^k = 2^q * 2^r := by rw [← pow_add,qr]
  have hc : c + 1 = 2^r := Nat.sub_add_cancel (by change 0 < 2^r; positivity)
  have eq : x+d = 2^q*c := by
    have t := congrArg (fun a => 2^q*a) hc
    change 2^q*(c+1) = 2^q*2^r at t
    rw [mul_add,mul_one,← he] at t
    unfold x d
    omega
  have top : (T3d d)^[q] x = 2^r*x := by
    have t := (rising hd eq q le_rfl).1
    rw [Nat.sub_self,pow_zero,one_mul] at t
    have a : x + 2^q = 3^q := by unfold x; omega
    have u := congrArg (fun v => v*2^r) a
    change (x+2^q)*2^r = 3^q*2^r at u
    rw [add_mul,← he,mul_comm x,← hc,mul_add,mul_one] at u
    rw [hc] at u
    change (T3d d)^[q] x + d = 3^q*c at t
    unfold d at t ⊢
    omega
  have last := falling hx top (rising hd eq q le_rfl).2.1 r le_rfl
  rw [qr,Nat.sub_self,pow_zero,one_mul] at last
  refine ⟨d,x,k,hd,hm,hB,hsmall.1,hsmall.2,?_,?_,last.1,?_⟩
  · rw [last.2.1]
    exact cross
  · intro j hj
    by_cases h : j ≤ q
    · rw [(rising hd eq j h).2.1]
      exact Nat.pow_le_pow_left (by decide) _
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (by omega : q ≤ j)
    rw [(falling hx top (rising hd eq q le_rfl).2.1 l (by omega)).2.1]
    have hle := Nat.pow_le_pow_right (by decide : 0 < 2) hj
    rw [pow_succ] at hle
    omega
  · intro j hj hjk
    by_cases h : j ≤ q
    · exact (rising hd eq j h).2.2.2 hj
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (by omega : q ≤ j)
    exact (falling hx top (rising hd eq q le_rfl).2.1 l (by omega)).2.2 (by omega)

end Collatz.P.S0212Aux

open Collatz.P.S0212Aux in
theorem Collatz.P.S0212 : Collatz.S.S0212 := by
  intro B
  obtain ⟨d,x,k,hd,hm,hk,lo,hi,cross,pre,ret,strict⟩ := cycles (B+2)
  refine ⟨d,x,k,hd,hm,by omega,lo.le,?_,cross,pre,?_⟩
  · have h3 : 3 ≤ k^15 := le_trans (by omega : 3 ≤ k) (Nat.le_self_pow (by decide) _)
    exact hi.trans_le (by rw [mul_comm 3 d];exact Nat.mul_le_mul_left d h3)
  · intro j hj
    rcases eq_or_lt_of_le hj with rfl|h
    · exact ret.ge
    by_cases hz : j = 0
    · rw [hz];rfl
    · exact (strict j (by omega) h).le
