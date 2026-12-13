import Collatz.S.S0259

/-!
# Long descending coefficients above a rational starting point

The 3x+5 cycle 19, 31, 49, 76, 38 has coefficient 27/32.
Scale by an odd integer M and start just below 19M. A deficit of 32v
at the start of a block becomes 27v at its end. All four intermediate
values exceed 19M. Thus the block endpoints strictly increase towards
19M and the final value is new. Determinism rules out every other repeat.

For l ≥ 1 we use 8l blocks with U = 2^(40l), M = 6U+1. The rationals
(113U+19)/(30U+5) are in lowest terms and lie strictly between 3 and 4.
The coefficient drops below 2^(-l) while the orbit stays above its start.
-/

namespace Collatz.P.S0259Aux
open Collatz.D

private theorem counts (f : ℕ → ℕ) (x a b : ℕ) :
    oddCount f x (a+b) = oddCount f x a + oddCount f (f^[a] x) b := by
  induction b with
  | zero => simp [oddCount]
  | succ b ih =>
    rw [←Nat.add_assoc, oddCount, ih, oddCount, add_comm a b, Function.iterate_add_apply,
      Nat.add_assoc]

private theorem block {M v : ℕ} (odd : M%2=1) (small : 32*v < M) :
    let f := T3d (5*M)
    let x := 19*M - 32*v
    f^[5] x = 19*M - 27*v ∧ oddCount f x 5 = 3 ∧
    ∀ i : ℕ, 0 < i → i < 5 → 19*M < f^[i] x := by
  let f := T3d (5*M)
  let x := 19*M - 32*v
  have a : f^[1] x = 31*M - 48*v := by
    change T3d _ x = _
    unfold x T3d
    split <;> omega
  have b : f^[2] x = 49*M - 72*v := by
    rw [Function.iterate_succ_apply',a]
    unfold f T3d
    split <;> omega
  have c : f^[3] x = 76*M - 108*v := by
    rw [Function.iterate_succ_apply',b]
    unfold f T3d
    split <;> omega
  have d : f^[4] x = 38*M - 54*v := by
    rw [Function.iterate_succ_apply',c]
    unfold f T3d
    split <;> omega
  have e : f^[5] x = 19*M - 27*v := by
    rw [Function.iterate_succ_apply',d]
    unfold f T3d
    split <;> omega
  refine ⟨e,?_,?_⟩
  · change oddCount f x 5 = 3
    rw [oddCount,oddCount,oddCount,oddCount,oddCount,oddCount,
      d,c,b,a,Function.iterate_zero_apply]
    unfold x
    omega
  · intro i hi lo
    change 19*M < f^[i] x
    interval_cases i <;> omega

/-- On b complete blocks, all values are at least the initial value
and only the last time can give the final value. -/
theorem trace {M : ℕ} (odd : M%2=1) (b t : ℕ) (pos : 0 < t) (room : 32^b*t < M) :
    let f := T3d (5*M)
    let x := 19*M - 32^b*t
    f^[5*b] x = 19*M - 27^b*t ∧ oddCount f x (5*b) = 3*b ∧
    (∀ i, i ≤ 5*b → x ≤ f^[i] x) ∧ (∀ i, i < 5*b → f^[i] x ≠ f^[5*b] x) := by
  induction b generalizing t with
  | zero => simp [oddCount]; omega
  | succ b ih =>
    let f := T3d (5*M)
    let v := 32^b*t
    let x := 19*M-32*v
    let y := 19*M-27*v
    have vp : 0 < v := by unfold v; positivity
    rw [pow_succ',Nat.mul_assoc] at room
    change 32*v < M at room
    have low : x < y := by unfold x y; omega
    have hit : f^[5] x = y ∧ oddCount f x 5 = 3 ∧
        ∀ i : ℕ, 0 < i → i < 5 → 19*M < f^[i] x := block odd room
    have a : 32^b*(27*t)=27*v := by unfold v; ring
    have tail := ih (27*t) (by positivity) (by rw [a]; omega)
    rw [a] at tail
    obtain ⟨endpt,num,above,new⟩ := tail
    have final : f^[5*b] y ≤ 19*M := endpt.trans_le (Nat.sub_le _ _)
    have inc := above (5*b) le_rfl
    change y ≤ f^[5*b] y at inc
    rw [pow_succ',Nat.mul_assoc, Nat.mul_succ, Nat.mul_succ]
    change f^[5*b+5] x = 19*M - 27^(b+1)*t ∧ oddCount f x (5*b+5) = 3*b+3 ∧
      (∀ i, i ≤ 5*b+5 → x ≤ f^[i] x) ∧ (∀ i, i < 5*b+5 → f^[i] x ≠ f^[5*b+5] x)
    rw [Function.iterate_add_apply,hit.1]
    refine ⟨?_,?_,?_,?_⟩
    · rw [show 27^(b+1)*t=27^b*(27*t) by ring]
      exact endpt
    · rw [add_comm (5*b) 5,counts,hit.1,hit.2.1,add_comm]
      exact congrArg (·+3) num
    · intro i hi
      by_cases h : i<5
      · rcases Nat.eq_zero_or_pos i with rfl|p
        · exact le_rfl
        exact (Nat.sub_le _ _).trans (hit.2.2 i p h).le
      rw [show i=i-5+5 by omega,Function.iterate_add_apply,hit.1]
      exact low.le.trans (above _ (by omega))
    · intro i hi
      by_cases h : i<5
      · rcases Nat.eq_zero_or_pos i with rfl|p
        · exact (low.trans_le inc).ne
        exact (final.trans_lt (hit.2.2 i p h)).ne'
      rw [show i=i-5+5 by omega,Function.iterate_add_apply,hit.1]
      exact new _ (by omega)

private theorem distinct {f : ℕ → ℕ} {x k : ℕ}
    (h : ∀ i, i < k → f^[i] x ≠ f^[k] x) :
    ∀ i j : ℕ, i < j → j ≤ k → f^[i] x ≠ f^[j] x := by
  intro i j ij jk e
  apply h (k-j+i) (by omega)
  rw [Function.iterate_add_apply,e,←Function.iterate_add_apply,Nat.sub_add_cancel jk]

private theorem reduced (l : ℕ) :
    Nat.Coprime (113*32^(8*l)+19) (30*32^(8*l)+5) := by
  let u := 32^(8*l)
  have h : u % 5 = 1 := by
    have z := (show 32^8 ≡ 1 [MOD 5] by decide).pow l
    rw [one_pow,←pow_mul] at z
    exact z
  let g := Nat.gcd (113*u+19) (30*u+5)
  have a : g ∣ 113*u+19 := Nat.gcd_dvd_left _ _
  have b : g ∣ 30*u+5 := Nat.gcd_dvd_right _ _
  have q := Nat.dvd_sub (dvd_mul_of_dvd_right a 30) (dvd_mul_of_dvd_right b 113)
  rw [show 30*(113*u+19)-113*(30*u+5)=5 by omega] at q
  rcases (Nat.dvd_prime Nat.prime_five).mp q with e|e
  · exact e
  rw [e] at a
  omega

/-- Explicit reduced witnesses. Their values all lie in the same
bounded rational interval at time zero, regardless of the target. -/
theorem witnesses {l C : ℕ} (hc : C < 2^l) :
    let U := 32^(8*l)
    let d := 30*U+5
    let x := 113*U+19
    let k := 40*l
    let f := T3d d
    d%2 = 1 ∧ d%3 ≠ 0 ∧ Nat.Coprime x d ∧ 3*d < x ∧ x < 4*d ∧
    oddCount f x k = 24*l ∧ C*3^oddCount f x k < 2^k ∧
    (∀ i, i ≤ k → x ≤ f^[i] x) ∧
    (∀ i j, i < j → j ≤ k → f^[i] x ≠ f^[j] x) := by
  let U := 32^(8*l)
  let M := 6*U+1
  let d := 30*U+5
  let x := 113*U+19
  have a : M%2=1 := by unfold M; omega
  have b : 32^(8*l)*1 < M := by rw [mul_one]; change U < M; unfold M; omega
  have h := trace a _ _ (by decide : 0 < 1) b
  have r : 19*M-32^(8*l)*1=x := by
    rw [mul_one]
    change 19*M-U=x
    unfold M x
    omega
  rw [r,show 5*M=d by unfold M d; omega,show 5*(8*l)=40*l by omega,
    show 3*(8*l)=24*l by omega] at h
  obtain ⟨_,num,above,new⟩ := h
  refine ⟨?_,?_,reduced l,?_,?_,num,?_,above,distinct new⟩
  · omega
  · omega
  · omega
  · omega
  · change C*3^oddCount (T3d d) x (40*l) < 2^(40*l)
    rw [num,pow_mul,pow_mul]
    exact (Nat.mul_lt_mul_of_pos_right hc (show 0 < (3^24)^l by positivity)).trans_le
      (by rw [←mul_pow]; exact Nat.pow_le_pow_left (by decide) _)

end Collatz.P.S0259Aux

theorem Collatz.P.S0259 : Collatz.S.S0259 := by
  intro C
  have h := Collatz.P.S0259Aux.witnesses (Nat.lt_pow_succ_log_self (by decide : 1 < 2) C)
  obtain ⟨a,b,_,c,_,_,e,g,f⟩ := h
  exact ⟨_,_,_,a,b,by omega,e,g,f⟩
