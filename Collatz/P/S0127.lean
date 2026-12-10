import Collatz.S.S0127

namespace Collatz.P

open Collatz.D.CarryLessGeneral

private lemma clMulAux_zero (f b : ℕ) : clMulAux f 0 b = 0 := by
  induction f generalizing b with
  | zero => rfl
  | succ f ih => simp [clMulAux, ih]

private lemma clMulG_27 (n : ℕ) :
    clMulG 27 n = n ^^^ ((2 * n) ^^^ ((8 * n) ^^^ (16 * n))) := by
  unfold clMulG
  have h1 : clMulAux 27 27 n = n ^^^ clMulAux 26 13 (2 * n) := rfl
  have h2 : clMulAux 26 13 (2 * n) = (2 * n) ^^^ clMulAux 25 6 (2 * (2 * n)) := rfl
  have h3 : clMulAux 25 6 (2 * (2 * n)) = 0 ^^^ clMulAux 24 3 (2 * (2 * (2 * n))) := rfl
  have h4 : clMulAux 24 3 (2 * (2 * (2 * n))) =
      (2 * (2 * (2 * n))) ^^^ clMulAux 23 1 (2 * (2 * (2 * (2 * n)))) := rfl
  have h5 : clMulAux 23 1 (2 * (2 * (2 * (2 * n)))) =
      (2 * (2 * (2 * (2 * n)))) ^^^ clMulAux 22 0 (2 * (2 * (2 * (2 * (2 * n))))) := rfl
  rw [h1, h2, h3, h4, h5, clMulAux_zero]
  have hm8 : 2 * (2 * (2 * n)) = 8 * n := by omega
  rw [hm8]
  have hm16 : 2 * (8 * n) = 16 * n := by omega
  rw [hm16, Nat.zero_xor, Nat.xor_zero]

private def evalBits : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * evalBits bs

private lemma testBit_bit_add_two_mul (b : Bool) (n i : ℕ) :
    ((if b then 1 else 0) + 2 * n).testBit i =
      match i with
      | 0 => b
      | k + 1 => n.testBit k := by
  cases i with
  | zero =>
    rw [Nat.testBit_zero]
    cases b <;> simp [Nat.add_mod]
  | succ k =>
    rw [Nat.testBit_succ]
    have hdiv : ((if b then 1 else 0) + 2 * n) / 2 = n := by
      cases b
      · simp
      · simp
        omega
    rw [hdiv]

private lemma bit_add_two_mul_xor (x y : Bool) (a b : ℕ) :
    ((if xor x y then 1 else 0) + 2 * (a ^^^ b)) =
      ((if x then 1 else 0) + 2 * a) ^^^ ((if y then 1 else 0) + 2 * b) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, testBit_bit_add_two_mul, testBit_bit_add_two_mul, testBit_bit_add_two_mul]
  cases i with
  | zero => rfl
  | succ k => simp [Nat.testBit_xor]

private def xorBits : List Bool → List Bool → List Bool
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => xor x y :: xorBits xs ys

private lemma evalBits_xorBits (xs ys : List Bool) :
    evalBits (xorBits xs ys) = evalBits xs ^^^ evalBits ys := by
  induction xs generalizing ys with
  | nil => simp [xorBits, evalBits]
  | cons x xs ih =>
    cases ys with
    | nil => simp [xorBits, evalBits]
    | cons y ys =>
      simp only [xorBits, evalBits, ih]
      exact bit_add_two_mul_xor x y (evalBits xs) (evalBits ys)

private def stepBits : List Bool → List Bool
  | [] => []
  | false :: bs => bs
  | true :: bs =>
    let n := true :: bs
    xorBits bs (xorBits n (xorBits (false :: false :: n) (false :: false :: false :: n)))

private lemma testBit_mul_two_succ (m k : ℕ) : (2 * m).testBit (k + 1) = m.testBit k := by
  rw [Nat.testBit_succ]
  have h : 2 * m / 2 = m := by omega
  rw [h]

private lemma CLG27_odd (a : ℕ) :
    CLG 27 (1 + 2 * a) =
      a ^^^ ((1 + 2 * a) ^^^ ((4 * (1 + 2 * a)) ^^^ (8 * (1 + 2 * a)))) := by
  unfold CLG
  have hodd : (1 + 2 * a) % 2 ≠ 0 := by omega
  simp only [hodd, ↓reduceIte]
  rw [clMulG_27]
  set n := 1 + 2 * a
  apply Nat.eq_of_testBit_eq
  intro k
  have hdiv : ∀ x : ℕ, (x / 2).testBit k = x.testBit (k + 1) := fun x =>
    (Nat.testBit_succ x k).symm
  rw [hdiv]
  simp only [Nat.testBit_xor]
  have hn : n.testBit (k + 1) = a.testBit k := by
    rw [Nat.testBit_succ]
    have : n / 2 = a := by omega
    rw [this]
  have h2 : (2 * n).testBit (k + 1) = n.testBit k := testBit_mul_two_succ n k
  have h8 : (8 * n).testBit (k + 1) = (4 * n).testBit k := by
    have : 8 * n = 2 * (4 * n) := by omega
    rw [this, testBit_mul_two_succ]
  have h16 : (16 * n).testBit (k + 1) = (8 * n).testBit k := by
    have : 16 * n = 2 * (8 * n) := by omega
    rw [this, testBit_mul_two_succ]
  have h1 : (1 : ℕ).testBit (k + 1) = false := by
    rw [Nat.testBit_succ]
    simp
  rw [hn, h2, h8, h16, h1, Bool.xor_false]

private lemma evalBits_stepBits (xs : List Bool) :
    evalBits (stepBits xs) = CLG 27 (evalBits xs) := by
  cases xs with
  | nil =>
    simp [stepBits, evalBits, CLG]
  | cons b bs =>
    cases b with
    | false =>
      simp only [stepBits, evalBits, Bool.false_eq_true, ↓reduceIte, zero_add]
      unfold CLG
      have hev : (2 * evalBits bs) % 2 = 0 := by omega
      simp only [hev, ↓reduceIte]
      omega
    | true =>
      simp only [stepBits, evalBits_xorBits]
      have hev1 : evalBits (true :: bs) = 1 + 2 * evalBits bs := by
        simp [evalBits]
      have hev4 : evalBits (false :: false :: true :: bs) = 4 * (1 + 2 * evalBits bs) := by
        simp [evalBits]; omega
      have hev8 : evalBits (false :: false :: false :: true :: bs) = 8 * (1 + 2 * evalBits bs) := by
        simp [evalBits]; omega
      rw [hev1, hev4, hev8, CLG27_odd]

private def stepsBits : ℕ → List Bool → List Bool
  | 0, xs => xs
  | k + 1, xs => stepsBits k (stepBits xs)

private lemma stepsBits_add (a b : ℕ) (xs : List Bool) :
    stepsBits (a + b) xs = stepsBits b (stepsBits a xs) := by
  induction a generalizing xs with
  | zero => simp [stepsBits]
  | succ a ih =>
    rw [Nat.succ_add, stepsBits, stepsBits, ih]

private lemma evalBits_stepsBits (k : ℕ) (xs : List Bool) :
    evalBits (stepsBits k xs) = (CLG 27)^[k] (evalBits xs) := by
  induction k generalizing xs with
  | zero => rfl
  | succ k ih =>
    rw [stepsBits, ih, evalBits_stepBits, Function.iterate_succ_apply]

/-- The 64 odd elements (encoded LSB-first) along a primitive period-256 cycle of `CLG 27`,
starting from its minimal element `1183465754398142765` (`0x106c83d556bdb12d`). -/
private def ck00 : List Bool := [true, false, true, true, false, true, false, false, true, false, false, false, true, true, false, true, true, false, true, true, true, true, false, true, false, true, true, false, true, false, true, false, true, false, true, false, true, false, true, true, true, true, false, false, false, false, false, true, false, false, true, true, false, true, true, false, false, false, false, false, true]
private def ck01 : List Bool := [true, true, true, false, false, true, true, false, false, false, true, false, false, true, false, false, false, false, false, true, true, true, true, true, false, true, false, false, true, false, false, false, false, false, false, false, false, false, true, true, true, true, false, false, true, false, true, true, false, false, true, true, false, false, false, true, false, true, false, true, true, false, true, true]
private def ck02 : List Bool := [true, true, true, true, false, false, true, false, false, false, false, true, true, false, true, false, false, true, false, true, true, true, true, false, false, false, true, true, false, false, false, false, false, true, false, false, true, true, false, true, false, true, true, false, true, true, true, true, true, false, false, true, true, false, false, true, false, false, false, false, true, false, true]
private def ck03 : List Bool := [true, true, false, true, false, false, true, true, true, false, true, false, true, true, false, false, true, true, true, true, true, false, false, false, false, true, true, false, true, false, true, true, false, false, true, true, false, true, false, true, false, false, false, true, true, false, true, false, true, true, true, true, true, false, false, true, true, true, true, true, false, true, true, true]
private def ck04 : List Bool := [true, false, true, true, false, true, false, false, true, true, false, true, false, true, true, true, false, true, false, true, false, false, true, true, false, true, false, true, false, true, false, true, true, true, true, false, true, false, false, true, true, false, false, true, false, true, false, true, true, true, false, true, false, true, true, false, true, false, true, true, false, true, false, false, false, true]
private def ck05 : List Bool := [true, true, true, false, false, true, true, false, true, true, false, true, false, true, true, false, true, true, false, false, true, false, true, true, false, true, false, false, false, false, false, true, true, true, true, true, true, true, false, true, true, true, true, false, true, false, false, true, true, false, true, true, false, true, false, false, true, false, true, false, false, true, true, true, false, true, false, true, true]
private def ck06 : List Bool := [true, true, true, false, false, false, false, true, false, true, false, false, false, false, true, true, false, true, true, false, false, true, true, true, true, false, true, false, false, true, false, false, false, true, true, false, true, true, true, true, true, true, false, true, true, false, false, false, false, true, true, false, false, true, false, true, false, true, false, false, true, true, false, true, false, true, false, true]
private def ck07 : List Bool := [true, true, true, true, false, true, true, true, true, false, true, false, false, false, true, true, true, false, true, true, true, true, true, false, false, false, true, false, false, true, false, false, true, true, false, false, true, true, false, false, true, false, true, true, false, true, true, true, false, true, false, false, false, true, false, true, true, false, true, false, false, false, false, true, true, true]
private def ck08 : List Bool := [true, true, true, false, true, true, true, true, true, true, true, false, false, false, false, true, false, true, true, false, true, false, false, false, true, false, false, false, false, false, true, true, true, true, true, true, true, true, false, true, true, false, false, false, true, false, true, true, true, true, false, true, true, true, false, false, true, true, true, true, true, false, false, false, false, false, true]
private def ck09 : List Bool := [true, false, true, true, false, false, false, true, false, false, true, true, true, true, true, false, false, true, true, true, false, true, false, true, true, false, true, false, false, true, false, false, false, false, true, true, false, false, true, false, false, true, true, true, true, true, true, true, false, true, false, false, true, true, false, true, false, true, false, false, true, false, true, true, false, true, true]
private def ck10 : List Bool := [true, true, true, false, true, false, false, true, false, false, true, false, true, false, true, false, true, true, false, false, true, true, false, true, false, false, true, true, false, false, false, true, true, true, false, true, true, true, false, false, false, true, false, true, false, false, false, true, true, true, true, false, true, true, false, true, false, false, true, false, false, true, true, false, false, false, false, true, false, true]
private def ck11 : List Bool := [true, true, true, false, false, false, false, false, true, false, false, false, false, true, false, true, true, true, true, false, true, true, false, true, true, true, false, false, false, false, false, true, false, true, false, false, false, false, true, true, false, true, true, false, false, false, true, true, true, false, false, false, true, true, false, false, false, false, true, true, true, false, true, true, true, true, false, true, true, true]
private def ck12 : List Bool := [true, false, true, true, false, true, true, true, true, true, true, true, true, true, true, false, false, false, false, true, false, false, false, true, false, true, true, true, false, true, true, true, true, false, true, false, false, false, true, false, false, false, false, false, false, false, false, false, true, true, false, true, true, false, false, false, true, false, true, true, true, true, false, true, false, false, false, true]
private def ck13 : List Bool := [true, true, true, false, false, false, true, true, false, false, false, false, false, false, true, false, false, true, true, true, false, true, false, true, true, true, true, false, true, false, true, true, true, true, true, true, true, false, true, false, true, true, false, false, false, false, false, true, false, true, false, false, false, true, false, false, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true]
private def ck14 : List Bool := [true, true, false, true, false, false, true, true, false, false, true, false, false, true, true, false, true, true, true, true, true, true, false, true, true, true, false, false, false, true, true, true, false, true, false, true, false, true, false, true, true, true, false, true, true, false, true, false, false, true, false, true, false, false, false, false, false, false, true, true, true, false, true, false, true, false, true]
private def ck15 : List Bool := [true, false, true, true, false, true, true, true, true, false, false, false, true, true, false, false, true, true, false, false, true, true, false, true, false, false, false, false, false, false, false, true, true, false, false, false, false, false, true, true, false, true, false, false, false, true, true, false, false, true, false, true, true, true, false, false, true, false, false, false, true, true, false, false, false, false, true, true, true]
private def ck16 : List Bool := [true, true, true, false, false, false, true, true, true, false, false, false, false, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, false, false, true, false, true, true, false, true, false, true, false, true, false, true, true, true, false, false, true, true, true, false, true, true, true, false, false, true, false, false, true, false, false, true, true, false, true, true, false, false, false, false, false, true]
private def ck17 : List Bool := [true, true, false, false, true, false, false, false, false, false, true, true, false, true, true, true, false, false, false, true, true, true, false, false, true, false, false, false, false, false, true, true, false, false, true, true, false, false, true, false, true, false, false, true, false, false, false, false, false, false, true, true, false, false, false, true, false, true, false, true, true, false, true, true]
private def ck18 : List Bool := [true, true, true, false, false, true, true, false, true, false, true, false, false, true, false, false, false, false, false, false, false, false, true, false, false, true, true, false, true, false, true, true, true, true, true, true, true, false, true, false, true, false, false, false, true, true, false, false, true, false, true, true, false, false, true, true, false, false, true, false, false, false, false, true, false, true]
private def ck19 : List Bool := [true, true, true, false, true, false, false, true, false, false, false, true, true, false, false, false, false, true, true, false, false, true, true, false, true, false, true, true, true, false, false, false, true, true, true, false, false, true, true, false, false, true, true, true, false, true, true, false, true, true, true, true, true, true, false, false, true, true, true, true, true, false, true, true, true]
private def ck20 : List Bool := [true, true, true, false, false, false, true, false, false, true, true, false, true, true, false, true, true, true, true, true, false, true, false, true, true, false, false, false, false, false, false, false, false, true, true, true, true, true, true, false, false, true, false, false, false, false, true, true, false, false, true, false, true, true, false, true, false, true, true, false, true, false, false, false, true]
private def ck21 : List Bool := [true, false, false, true, true, false, false, false, false, false, true, true, false, true, true, true, false, true, false, true, false, true, false, false, false, false, true, false, false, true, false, false, true, false, true, false, false, true, true, true, false, true, true, true, false, true, true, false, false, true, false, true, false, false, true, true, true, false, true, false, true, true]
private def ck22 : List Bool := [true, false, false, true, true, true, false, true, false, true, false, true, false, false, true, false, true, true, false, false, false, false, true, true, true, true, true, false, false, false, false, false, false, true, false, true, false, true, false, false, true, false, true, false, true, false, false, true, true, false, true, false, true, false, true, false, false, true, true, false, true, false, true, false, true]
private def ck23 : List Bool := [true, false, false, true, false, false, true, true, false, false, false, false, true, false, false, true, true, false, true, false, true, true, false, false, true, false, true, false, false, true, false, false, true, true, true, false, false, false, true, false, false, true, false, false, false, true, false, true, true, false, true, false, false, false, false, true, false, true, true, false, true, false, false, false, false, true, true, true]
private def ck24 : List Bool := [true, false, false, false, false, false, true, true, true, false, true, true, true, false, false, true, true, false, true, false, true, false, true, true, false, true, false, true, false, false, false, false, true, false, false, false, false, false, true, false, false, false, false, true, false, true, true, true, false, false, true, true, true, true, true, true, true, true, false, false, true, true, true, true, true, false, false, false, false, false, true]
private def ck25 : List Bool := [true, false, true, true, false, true, false, false, false, true, false, true, false, false, true, true, true, false, true, false, false, false, true, false, false, true, false, false, true, true, true, true, true, false, true, true, false, true, true, false, true, true, true, true, true, true, true, false, false, true, true, false, true, false, false, false, false, true, false, true, true, false, true, false, true, false, false, true, false, true, true, false, true, true]
private def ck26 : List Bool := [true, true, true, false, false, true, true, true, false, true, true, false, true, false, true, false, false, true, true, true, true, false, true, false, false, false, false, false, true, false, true, false, true, true, false, false, false, false, false, false, false, true, true, false, false, false, true, false, true, true, true, false, true, true, true, true, true, true, true, true, false, false, true, false, false, true, false, false, true, true, false, false, false, false, true, false, true]
private def ck27 : List Bool := [true, true, false, false, true, false, false, false, true, false, false, true, false, true, false, true, true, true, true, true, true, true, false, true, true, true, false, false, true, false, true, false, true, false, false, false, true, false, true, true, false, false, true, true, true, true, false, true, false, true, true, false, false, false, false, true, false, true, false, false, false, false, false, false, true, true, true, false, true, true, true, true, false, true, true, true]
private def ck28 : List Bool := [true, true, true, false, false, true, false, true, false, false, false, true, false, false, true, true, true, false, false, false, true, true, false, true, false, false, true, false, true, false, false, false, true, true, false, true, true, true, false, true, true, true, false, true, true, true, true, false, true, false, true, false, true, true, true, true, false, true, true, true, false, false, true, false, false, false, true, false, true, true, true, true, false, true, false, false, false, true]
private def ck29 : List Bool := [true, false, true, false, true, true, false, true, false, false, true, false, false, false, false, false, false, true, false, true, true, false, false, true, false, true, true, false, false, true, false, false, true, false, true, false, true, false, true, false, true, true, true, true, true, false, false, false, true, true, true, true, true, false, true, false, false, true, false, false, true, false, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true]
private def ck30 : List Bool := [true, true, false, false, true, false, false, true, true, false, false, false, true, true, false, false, true, true, true, true, false, true, true, false, true, true, false, true, true, false, false, false, false, true, false, false, false, false, false, false, true, true, true, false, true, false, false, false, false, false, true, false, true, true, true, true, false, false, false, false, false, true, true, true, true, false, false, false, false, false, false, true, true, true, false, true, false, true, false, true]
private def ck31 : List Bool := [true, true, true, false, false, false, true, true, true, false, false, false, true, true, true, true, false, true, true, true, false, false, false, false, false, false, false, false, true, false, true, true, true, false, true, true, false, false, true, false, false, false, true, true, true, true, true, false, true, true, true, true, true, true, true, false, false, true, false, true, false, false, true, true, false, false, true, false, false, true, false, false, false, true, true, false, false, false, false, true, true, true]
private def ck32 : List Bool := [true, true, true, false, true, false, false, false, true, false, false, false, false, true, true, true, true, true, false, true, false, false, true, true, false, false, true, false, false, false, true, false, true, true, false, true, true, false, false, false, true, false, true, false, true, false, true, false, true, true, true, true, false, false, false, false, false, true, false, false, true, true, false, true, true, false, false, false, false, false, true]
private def ck33 : List Bool := [true, true, true, true, false, true, false, true, true, true, false, false, true, false, true, true, true, true, false, true, true, true, true, false, false, true, false, true, true, true, false, false, false, false, true, false, false, true, true, false, false, false, false, false, false, true, true, true, true, false, false, true, false, true, true, false, false, true, true, false, false, false, true, false, true, false, true, true, false, true, true]
private def ck34 : List Bool := [true, true, true, true, false, true, true, false, false, true, false, true, true, true, true, true, true, false, true, true, true, false, true, false, true, true, true, false, false, false, true, true, true, false, false, true, true, true, false, true, false, false, true, false, false, true, true, false, true, false, true, true, false, true, true, true, true, true, false, false, true, true, false, false, true, false, false, false, false, true, false, true]
private def ck35 : List Bool := [true, true, true, false, false, true, true, false, true, true, true, true, false, false, true, true, false, true, false, true, true, false, true, true, false, false, false, false, false, false, false, false, true, true, false, false, true, true, true, false, false, false, false, true, true, false, true, false, true, false, false, false, true, true, false, true, false, true, true, true, true, true, false, false, true, true, true, true, true, false, true, true, true]
private def ck36 : List Bool := [true, true, true, false, false, true, true, true, false, true, true, true, false, true, false, true, false, false, false, false, true, false, true, false, false, false, false, true, false, true, true, true, true, false, false, false, false, true, true, false, true, false, true, false, false, true, true, false, false, true, false, true, false, true, true, true, false, true, false, true, true, false, true, false, true, true, false, true, false, false, false, true]
private def ck37 : List Bool := [true, true, false, false, true, false, true, false, true, true, false, false, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, false, false, true, true, false, true, false, true, false, false, true, false, true, true, true, true, false, true, false, false, true, true, false, true, true, false, true, false, false, true, false, true, false, false, true, true, true, false, true, false, true, true]
private def ck38 : List Bool := [true, true, true, false, true, false, false, true, false, true, true, true, false, true, false, false, true, true, false, true, true, false, false, false, false, false, false, true, false, true, true, true, false, true, false, false, true, false, false, true, true, true, true, true, true, true, true, false, true, true, false, false, false, false, true, true, false, false, true, false, true, false, true, false, false, true, true, false, true, false, true, false, true]
private def ck39 : List Bool := [true, true, true, false, false, true, true, true, false, true, true, true, false, true, true, false, false, false, true, false, true, false, false, true, true, true, true, true, false, true, true, true, false, false, false, false, true, false, true, false, false, false, false, true, true, false, false, true, false, true, true, false, true, true, true, false, true, false, false, false, true, false, true, true, false, true, false, false, false, false, true, true, true]
private def ck40 : List Bool := [true, true, false, false, true, false, true, false, true, false, false, true, false, false, true, true, false, true, false, true, false, true, false, true, true, false, true, false, false, false, true, true, true, true, false, true, true, true, true, false, true, true, true, false, true, true, false, false, false, true, false, true, true, true, true, false, true, true, true, false, false, true, true, true, true, true, false, false, false, false, false, true]
private def ck41 : List Bool := [true, true, true, false, true, false, false, false, true, false, false, false, false, true, true, false, true, false, false, false, false, false, true, false, false, true, true, true, false, false, false, true, true, true, false, true, true, true, true, false, true, false, true, false, false, true, false, false, true, true, true, true, true, true, true, false, true, false, false, true, true, false, true, false, true, false, false, true, false, true, true, false, true, true]
private def ck42 : List Bool := [true, true, true, true, false, true, false, true, true, true, false, true, false, true, true, true, true, false, true, true, false, false, true, false, false, false, false, false, false, false, false, true, false, true, true, true, true, true, false, false, true, false, false, false, false, true, false, true, false, false, false, true, true, true, true, false, true, true, false, true, false, false, true, false, false, true, true, false, false, false, false, true, false, true]
private def ck43 : List Bool := [true, true, true, true, false, true, true, false, true, true, false, true, true, true, true, true, false, false, true, true, false, false, true, true, false, false, false, false, true, true, true, true, true, true, false, true, false, true, false, false, true, true, true, true, true, false, true, true, false, false, false, true, true, true, false, false, false, true, true, false, false, false, false, true, true, true, false, true, true, true, true, false, true, true, true]
private def ck44 : List Bool := [true, true, true, false, false, false, false, false, false, false, true, true, false, true, false, true, true, true, true, true, true, true, true, false, true, true, false, false, true, false, false, true, true, true, false, false, true, false, true, false, true, false, true, true, false, false, true, false, false, false, false, false, false, false, false, false, true, true, false, true, true, false, false, false, true, false, true, true, true, true, false, true, false, false, false, true]
private def ck45 : List Bool := [true, false, false, false, true, false, true, false, true, false, true, true, true, false, false, false, false, true, true, false, false, true, true, false, false, false, true, false, false, false, true, false, true, false, false, false, false, true, false, true, true, false, false, true, true, false, false, false, false, false, true, false, true, false, false, false, true, false, false, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true]
private def ck46 : List Bool := [true, false, true, false, true, true, false, false, false, false, true, true, false, false, false, true, true, false, true, true, true, true, true, true, false, false, true, false, true, false, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, false, true, true, true, false, true, true, false, true, false, false, true, false, true, false, false, false, false, false, false, true, true, true, false, true, false, true, false, true]
private def ck47 : List Bool := [true, true, false, false, true, false, true, false, true, true, false, true, true, false, false, false, true, false, false, true, true, false, false, true, false, true, false, true, false, false, true, false, false, false, true, true, false, false, false, true, true, false, true, true, false, true, true, true, false, true, true, false, true, false, false, false, true, true, false, false, true, false, true, true, true, false, false, true, false, false, false, true, true, false, false, false, false, true, true, true]
private def ck48 : List Bool := [true, true, true, false, true, false, false, true, false, false, false, false, true, false, false, true, false, false, true, true, true, true, false, true, false, false, false, true, false, false, false, true, false, false, true, true, false, false, false, true, false, false, false, false, false, true, false, true, false, false, false, true, true, true, false, false, true, true, true, false, true, true, true, false, false, true, false, false, true, false, false, true, true, false, true, true, false, false, false, false, false, true]
private def ck49 : List Bool := [true, true, true, false, false, false, true, true, true, true, false, false, false, false, false, true, false, true, true, true, true, true, true, false, true, false, true, false, true, false, false, true, true, true, false, false, true, false, true, true, false, true, true, true, false, true, true, false, false, false, false, false, true, true, false, false, true, false, true, false, false, true, false, false, false, false, false, false, true, true, false, false, false, true, false, true, false, true, true, false, true, true]
private def ck50 : List Bool := [true, true, false, false, true, false, true, true, true, true, true, true, false, false, true, true, true, false, false, false, false, true, false, true, false, false, false, true, false, true, true, false, false, false, true, false, true, false, false, true, false, true, false, true, false, true, true, true, false, true, false, true, false, false, false, true, true, false, false, true, false, true, true, false, false, true, true, false, false, true, false, false, false, false, true, false, true]
private def ck51 : List Bool := [true, true, true, false, true, true, true, true, false, false, true, false, true, true, false, false, false, false, true, true, true, true, false, true, true, false, true, true, true, false, true, false, false, true, true, false, true, false, false, true, false, false, false, false, true, true, false, true, true, false, false, true, true, false, false, true, true, true, false, true, true, false, true, true, true, true, true, true, false, false, true, true, true, true, true, false, true, true, true]
private def ck52 : List Bool := [true, false, true, true, true, false, true, false, true, true, false, true, false, true, true, false, false, true, true, true, false, false, false, false, true, false, true, true, true, false, true, true, false, true, true, false, false, false, true, true, true, false, true, false, false, false, true, true, true, true, true, true, true, false, false, true, false, false, false, false, true, true, false, false, true, false, true, true, false, true, false, true, true, false, true, false, false, false, true]
private def ck53 : List Bool := [true, true, true, true, false, true, true, false, true, false, false, true, false, true, false, true, true, true, false, false, false, false, true, true, true, true, true, true, false, true, false, false, false, false, false, true, false, false, false, false, false, true, true, true, true, false, false, false, true, false, false, false, true, false, true, false, false, true, true, true, false, true, true, true, false, true, true, false, false, true, false, true, false, false, true, true, true, false, true, false, true, true]
private def ck54 : List Bool := [true, true, true, false, false, false, true, true, false, false, true, false, false, true, true, false, false, false, true, true, false, false, true, false, false, true, true, true, true, true, true, false, true, true, false, true, true, false, true, false, false, true, true, false, false, false, true, false, true, false, true, true, false, true, false, true, false, false, true, false, true, false, true, false, false, true, true, false, true, false, true, false, true, false, false, true, true, false, true, false, true, false, true]
private def ck55 : List Bool := [true, true, true, false, false, false, true, true, true, false, false, false, true, true, true, false, false, false, true, false, true, false, false, true, true, false, false, false, false, false, false, true, true, false, true, true, true, false, false, true, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, false, true, false, true, true, false, true, false, false, false, false, true, false, true, true, false, true, false, false, false, false, true, true, true]
private def ck56 : List Bool := [true, true, false, true, false, true, true, true, false, true, false, false, true, false, true, false, false, true, false, false, true, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, true, false, true, true, true, false, false, true, true, true, true, true, true, true, true, false, false, true, true, true, true, true, false, false, false, false, false, true]
private def ck57 : List Bool := [true, false, true, false, true, true, false, true, true, true, false, false, true, false, true, false, false, false, false, true, false, true, false, true, false, false, true, false, false, false, false, false, false, false, true, true, true, true, true, false, false, true, true, false, true, false, false, false, false, true, false, true, true, false, true, false, true, false, false, true, false, true, true, false, true, true]
private def ck58 : List Bool := [true, true, false, false, true, false, false, false, true, false, false, true, false, true, false, true, true, true, true, true, true, false, false, false, true, false, false, false, true, true, false, false, false, true, false, false, true, false, true, false, true, true, true, false, true, true, true, true, true, true, true, true, false, false, true, false, false, true, false, false, true, true, false, false, false, false, true, false, true]
private def ck59 : List Bool := [true, true, true, false, false, true, false, true, false, false, false, true, false, false, true, true, true, false, false, true, false, false, false, true, false, true, false, false, true, true, false, false, true, false, false, false, true, false, false, true, true, false, true, false, true, true, false, false, false, false, true, false, true, false, false, false, false, false, false, true, true, true, false, true, true, true, true, false, true, true, true]
private def ck60 : List Bool := [true, false, true, false, true, true, false, true, false, false, true, false, false, false, true, false, false, true, false, true, true, false, true, false, true, true, true, true, false, false, true, false, true, false, false, true, true, false, true, false, true, false, true, false, true, true, true, true, false, true, true, true, false, false, true, false, false, false, true, false, true, true, true, true, false, true, false, false, false, true]
private def ck61 : List Bool := [true, true, false, false, true, false, false, true, true, false, false, false, true, false, true, false, false, false, true, true, false, false, true, false, true, true, true, true, false, true, false, true, false, true, false, true, true, false, true, false, false, false, false, false, true, true, true, true, true, false, true, false, false, true, false, false, true, false, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true]
private def ck62 : List Bool := [true, true, true, false, false, false, true, true, true, false, false, true, true, false, true, true, false, false, true, true, true, false, true, true, true, true, true, true, true, false, false, false, false, false, true, false, false, true, true, true, true, false, true, false, false, true, false, true, true, true, true, false, false, false, false, false, true, true, true, true, false, false, false, false, false, false, true, true, true, false, true, false, true, false, true]
private def ck63 : List Bool := [true, true, true, false, false, false, true, true, true, false, false, true, false, true, true, false, false, false, true, false, false, true, false, true, true, false, false, true, false, true, true, true, true, true, false, false, true, true, true, true, true, false, false, true, false, true, false, false, true, true, false, false, true, false, false, true, false, false, false, true, true, false, false, false, false, true, true, true]

private lemma hop_00 : stepsBits 1 ck00 = ck01 := rfl
private lemma hop_01 : stepsBits 5 ck01 = ck02 := rfl
private lemma hop_02 : stepsBits 3 ck02 = ck03 := rfl
private lemma hop_03 : stepsBits 2 ck03 = ck04 := rfl
private lemma hop_04 : stepsBits 1 ck04 = ck05 := rfl
private lemma hop_05 : stepsBits 5 ck05 = ck06 := rfl
private lemma hop_06 : stepsBits 6 ck06 = ck07 := rfl
private lemma hop_07 : stepsBits 3 ck07 = ck08 := rfl
private lemma hop_08 : stepsBits 4 ck08 = ck09 := rfl
private lemma hop_09 : stepsBits 1 ck09 = ck10 := rfl
private lemma hop_10 : stepsBits 4 ck10 = ck11 := rfl
private lemma hop_11 : stepsBits 6 ck11 = ck12 := rfl
private lemma hop_12 : stepsBits 1 ck12 = ck13 := rfl
private lemma hop_13 : stepsBits 8 ck13 = ck14 := rfl
private lemma hop_14 : stepsBits 2 ck14 = ck15 := rfl
private lemma hop_15 : stepsBits 1 ck15 = ck16 := rfl
private lemma hop_16 : stepsBits 12 ck16 = ck17 := rfl
private lemma hop_17 : stepsBits 2 ck17 = ck18 := rfl
private lemma hop_18 : stepsBits 5 ck18 = ck19 := rfl
private lemma hop_19 : stepsBits 4 ck19 = ck20 := rfl
private lemma hop_20 : stepsBits 7 ck20 = ck21 := rfl
private lemma hop_21 : stepsBits 1 ck21 = ck22 := rfl
private lemma hop_22 : stepsBits 1 ck22 = ck23 := rfl
private lemma hop_23 : stepsBits 1 ck23 = ck24 := rfl
private lemma hop_24 : stepsBits 1 ck24 = ck25 := rfl
private lemma hop_25 : stepsBits 1 ck25 = ck26 := rfl
private lemma hop_26 : stepsBits 5 ck26 = ck27 := rfl
private lemma hop_27 : stepsBits 2 ck27 = ck28 := rfl
private lemma hop_28 : stepsBits 5 ck28 = ck29 := rfl
private lemma hop_29 : stepsBits 1 ck29 = ck30 := rfl
private lemma hop_30 : stepsBits 2 ck30 = ck31 := rfl
private lemma hop_31 : stepsBits 15 ck31 = ck32 := rfl
private lemma hop_32 : stepsBits 4 ck32 = ck33 := rfl
private lemma hop_33 : stepsBits 3 ck33 = ck34 := rfl
private lemma hop_34 : stepsBits 3 ck34 = ck35 := rfl
private lemma hop_35 : stepsBits 5 ck35 = ck36 := rfl
private lemma hop_36 : stepsBits 5 ck36 = ck37 := rfl
private lemma hop_37 : stepsBits 2 ck37 = ck38 := rfl
private lemma hop_38 : stepsBits 4 ck38 = ck39 := rfl
private lemma hop_39 : stepsBits 5 ck39 = ck40 := rfl
private lemma hop_40 : stepsBits 2 ck40 = ck41 := rfl
private lemma hop_41 : stepsBits 4 ck41 = ck42 := rfl
private lemma hop_42 : stepsBits 3 ck42 = ck43 := rfl
private lemma hop_43 : stepsBits 3 ck43 = ck44 := rfl
private lemma hop_44 : stepsBits 6 ck44 = ck45 := rfl
private lemma hop_45 : stepsBits 1 ck45 = ck46 := rfl
private lemma hop_46 : stepsBits 1 ck46 = ck47 := rfl
private lemma hop_47 : stepsBits 2 ck47 = ck48 := rfl
private lemma hop_48 : stepsBits 4 ck48 = ck49 := rfl
private lemma hop_49 : stepsBits 9 ck49 = ck50 := rfl
private lemma hop_50 : stepsBits 2 ck50 = ck51 := rfl
private lemma hop_51 : stepsBits 4 ck51 = ck52 := rfl
private lemma hop_52 : stepsBits 1 ck52 = ck53 := rfl
private lemma hop_53 : stepsBits 3 ck53 = ck54 := rfl
private lemma hop_54 : stepsBits 8 ck54 = ck55 := rfl
private lemma hop_55 : stepsBits 19 ck55 = ck56 := rfl
private lemma hop_56 : stepsBits 2 ck56 = ck57 := rfl
private lemma hop_57 : stepsBits 1 ck57 = ck58 := rfl
private lemma hop_58 : stepsBits 2 ck58 = ck59 := rfl
private lemma hop_59 : stepsBits 5 ck59 = ck60 := rfl
private lemma hop_60 : stepsBits 1 ck60 = ck61 := rfl
private lemma hop_61 : stepsBits 2 ck61 = ck62 := rfl
private lemma hop_62 : stepsBits 11 ck62 = ck63 := rfl
private lemma hop_63 : stepsBits 11 ck63 = ck00 := rfl

private lemma stepsBits_256_ck00 : stepsBits 256 ck00 = ck00 := by
  rw [show (256 : ℕ) = 1 + 255 from rfl, stepsBits_add, hop_00]
  rw [show (255 : ℕ) = 5 + 250 from rfl, stepsBits_add, hop_01]
  rw [show (250 : ℕ) = 3 + 247 from rfl, stepsBits_add, hop_02]
  rw [show (247 : ℕ) = 2 + 245 from rfl, stepsBits_add, hop_03]
  rw [show (245 : ℕ) = 1 + 244 from rfl, stepsBits_add, hop_04]
  rw [show (244 : ℕ) = 5 + 239 from rfl, stepsBits_add, hop_05]
  rw [show (239 : ℕ) = 6 + 233 from rfl, stepsBits_add, hop_06]
  rw [show (233 : ℕ) = 3 + 230 from rfl, stepsBits_add, hop_07]
  rw [show (230 : ℕ) = 4 + 226 from rfl, stepsBits_add, hop_08]
  rw [show (226 : ℕ) = 1 + 225 from rfl, stepsBits_add, hop_09]
  rw [show (225 : ℕ) = 4 + 221 from rfl, stepsBits_add, hop_10]
  rw [show (221 : ℕ) = 6 + 215 from rfl, stepsBits_add, hop_11]
  rw [show (215 : ℕ) = 1 + 214 from rfl, stepsBits_add, hop_12]
  rw [show (214 : ℕ) = 8 + 206 from rfl, stepsBits_add, hop_13]
  rw [show (206 : ℕ) = 2 + 204 from rfl, stepsBits_add, hop_14]
  rw [show (204 : ℕ) = 1 + 203 from rfl, stepsBits_add, hop_15]
  rw [show (203 : ℕ) = 12 + 191 from rfl, stepsBits_add, hop_16]
  rw [show (191 : ℕ) = 2 + 189 from rfl, stepsBits_add, hop_17]
  rw [show (189 : ℕ) = 5 + 184 from rfl, stepsBits_add, hop_18]
  rw [show (184 : ℕ) = 4 + 180 from rfl, stepsBits_add, hop_19]
  rw [show (180 : ℕ) = 7 + 173 from rfl, stepsBits_add, hop_20]
  rw [show (173 : ℕ) = 1 + 172 from rfl, stepsBits_add, hop_21]
  rw [show (172 : ℕ) = 1 + 171 from rfl, stepsBits_add, hop_22]
  rw [show (171 : ℕ) = 1 + 170 from rfl, stepsBits_add, hop_23]
  rw [show (170 : ℕ) = 1 + 169 from rfl, stepsBits_add, hop_24]
  rw [show (169 : ℕ) = 1 + 168 from rfl, stepsBits_add, hop_25]
  rw [show (168 : ℕ) = 5 + 163 from rfl, stepsBits_add, hop_26]
  rw [show (163 : ℕ) = 2 + 161 from rfl, stepsBits_add, hop_27]
  rw [show (161 : ℕ) = 5 + 156 from rfl, stepsBits_add, hop_28]
  rw [show (156 : ℕ) = 1 + 155 from rfl, stepsBits_add, hop_29]
  rw [show (155 : ℕ) = 2 + 153 from rfl, stepsBits_add, hop_30]
  rw [show (153 : ℕ) = 15 + 138 from rfl, stepsBits_add, hop_31]
  rw [show (138 : ℕ) = 4 + 134 from rfl, stepsBits_add, hop_32]
  rw [show (134 : ℕ) = 3 + 131 from rfl, stepsBits_add, hop_33]
  rw [show (131 : ℕ) = 3 + 128 from rfl, stepsBits_add, hop_34]
  rw [show (128 : ℕ) = 5 + 123 from rfl, stepsBits_add, hop_35]
  rw [show (123 : ℕ) = 5 + 118 from rfl, stepsBits_add, hop_36]
  rw [show (118 : ℕ) = 2 + 116 from rfl, stepsBits_add, hop_37]
  rw [show (116 : ℕ) = 4 + 112 from rfl, stepsBits_add, hop_38]
  rw [show (112 : ℕ) = 5 + 107 from rfl, stepsBits_add, hop_39]
  rw [show (107 : ℕ) = 2 + 105 from rfl, stepsBits_add, hop_40]
  rw [show (105 : ℕ) = 4 + 101 from rfl, stepsBits_add, hop_41]
  rw [show (101 : ℕ) = 3 + 98 from rfl, stepsBits_add, hop_42]
  rw [show (98 : ℕ) = 3 + 95 from rfl, stepsBits_add, hop_43]
  rw [show (95 : ℕ) = 6 + 89 from rfl, stepsBits_add, hop_44]
  rw [show (89 : ℕ) = 1 + 88 from rfl, stepsBits_add, hop_45]
  rw [show (88 : ℕ) = 1 + 87 from rfl, stepsBits_add, hop_46]
  rw [show (87 : ℕ) = 2 + 85 from rfl, stepsBits_add, hop_47]
  rw [show (85 : ℕ) = 4 + 81 from rfl, stepsBits_add, hop_48]
  rw [show (81 : ℕ) = 9 + 72 from rfl, stepsBits_add, hop_49]
  rw [show (72 : ℕ) = 2 + 70 from rfl, stepsBits_add, hop_50]
  rw [show (70 : ℕ) = 4 + 66 from rfl, stepsBits_add, hop_51]
  rw [show (66 : ℕ) = 1 + 65 from rfl, stepsBits_add, hop_52]
  rw [show (65 : ℕ) = 3 + 62 from rfl, stepsBits_add, hop_53]
  rw [show (62 : ℕ) = 8 + 54 from rfl, stepsBits_add, hop_54]
  rw [show (54 : ℕ) = 19 + 35 from rfl, stepsBits_add, hop_55]
  rw [show (35 : ℕ) = 2 + 33 from rfl, stepsBits_add, hop_56]
  rw [show (33 : ℕ) = 1 + 32 from rfl, stepsBits_add, hop_57]
  rw [show (32 : ℕ) = 2 + 30 from rfl, stepsBits_add, hop_58]
  rw [show (30 : ℕ) = 5 + 25 from rfl, stepsBits_add, hop_59]
  rw [show (25 : ℕ) = 1 + 24 from rfl, stepsBits_add, hop_60]
  rw [show (24 : ℕ) = 2 + 22 from rfl, stepsBits_add, hop_61]
  rw [show (22 : ℕ) = 11 + 11 from rfl, stepsBits_add, hop_62]
  exact hop_63

theorem S0127 : Collatz.S.S0127 := by
  refine ⟨evalBits ck00, 256, ?_, by omega, ?_⟩
  · simp only [ck00, evalBits, ↓reduceIte]
    omega
  · rw [← evalBits_stepsBits, stepsBits_256_ck00]

end Collatz.P
