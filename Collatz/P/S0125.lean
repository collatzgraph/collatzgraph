import Collatz.S.S0125
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Nat.Bitwise

namespace Collatz.P.S0125Aux

open Polynomial Collatz.D.CarryLessGeneral

abbrev R := Polynomial (ZMod 2)

/-- Read the binary digits of a natural number as coefficients over GF(2). -/
noncomputable def poly (n : ℕ) : R :=
  if n = 0 then 0 else C (n : ZMod 2) + X * poly (n / 2)
termination_by n
decreasing_by omega

@[simp] theorem poly_zero : poly 0 = 0 := by rw [poly]; simp

theorem expand (n : ℕ) : poly n = C (n : ZMod 2) + X * poly (n / 2) := by
  by_cases h : n = 0
  · subst n; simp
  · conv_lhs => rw [poly, ite_eq_right h]

theorem coeff_zero (n : ℕ) : (poly n).coeff 0 = (n : ZMod 2) := by
  rw [expand]; simp

theorem cast_bit (n : ℕ) : ((n % 2 : ℕ) : ZMod 2) = (n : ZMod 2) := by simp

theorem parity_eq {a b : ℕ} (h : (a : ZMod 2) = b) : a % 2 = b % 2 := by
  simpa only [ZMod.val_natCast] using congrArg ZMod.val h

theorem poly_inj_aux (a b : ℕ) (eq : poly a = poly b) : a = b := by
  by_cases h : a + b = 0
  · omega
  have hc : (a : ZMod 2) = b := by simpa only [coeff_zero] using congrArg (fun p : R => p.coeff 0) eq
  have bit := parity_eq hc
  rw [expand a, expand b, hc] at eq
  have half := mul_left_cancel₀ (Polynomial.X_ne_zero (R := ZMod 2)) (add_left_cancel eq)
  have := poly_inj_aux (a / 2) (b / 2) half
  omega
termination_by a + b
decreasing_by omega

theorem poly_inj : Function.Injective poly := fun _ _ h => poly_inj_aux _ _ h

@[simp] theorem poly_one : poly 1 = 1 := by rw [expand]; simp
@[simp] theorem poly_double (n : ℕ) : poly (2 * n) = X * poly n := by
  rw [expand, ← cast_bit (2 * n)]; simp

@[simp] theorem poly_two : poly 2 = X := by simpa using poly_double 1

theorem poly_xor (a b : ℕ) : poly (a ^^^ b) = poly a + poly b := by
  induction a using Nat.strong_induction_on generalizing b with
  | ind a ih =>
    by_cases ha : a = 0
    · subst a; simp
    have hc : ((a ^^^ b : ℕ) : ZMod 2) = (a : ZMod 2) + b := by
      rw [← Nat.cast_add, ← cast_bit, Nat.xor_mod_two_eq, cast_bit]
    rw [expand (a ^^^ b), Nat.xor_div_two, ih (a / 2) (by omega), hc, map_add]
    conv_rhs => rw [expand a, expand b]
    ring

theorem poly_mul_aux (f a b : ℕ) (ha : a ≤ f) : poly (clMulAux f a b) = poly a * poly b := by
  induction f generalizing a b with
  | zero =>
    have h : a = 0 := by omega
    subst a; simp [clMulAux]
  | succ f ih =>
    rw [clMulAux, poly_xor, ih (a / 2) (2 * b) (by omega), poly_double]
    conv_rhs => rw [expand a]
    rcases Nat.mod_two_eq_zero_or_one a with he | ho
    · have hc : (a : ZMod 2) = 0 := by rw [← cast_bit, he]; rfl
      simp [he, hc]; ring
    · have hc : (a : ZMod 2) = 1 := by rw [← cast_bit, ho]; rfl
      simp [ho, hc]; ring

theorem poly_mul (a b : ℕ) : poly (clMulG a b) = poly a * poly b := poly_mul_aux _ _ _ le_rfl

def doubleState (m n : ℕ) := clMulG (m ^^^ 2) (clMulG n n)

theorem poly_doubleState (m n : ℕ) : poly (doubleState m n) = (poly m + X) * (poly n)^2 := by
  simp only [doubleState, poly_mul, poly_xor, poly_two, pow_two]

theorem bit_zero {n : ℕ} (h : n % 2 = 0) : (n : ZMod 2) = 0 := by rw [← cast_bit, h]; rfl

theorem bit_one {n : ℕ} (h : n % 2 = 1) : (n : ZMod 2) = 1 := by rw [← cast_bit, h]; rfl

theorem step_even {m n : ℕ} (h : n % 2 = 0) : X * poly (CLG m n) = poly n := by
  rw [CLG, ite_eq_left h]
  conv_rhs => rw [expand, bit_zero h, map_zero, zero_add]

theorem step_odd {m n : ℕ} (hm : m % 2 = 1) (hn : n % 2 = 1) :
    X * poly (CLG m n) = poly m * poly n + 1 := by
  let v := clMulG m n ^^^ 1
  have hv : poly v = poly m * poly n + 1 := by simp [v, poly_xor, poly_mul]
  have h0 := congrArg (fun p : R => p.coeff 0) hv
  have hv0 : (v : ZMod 2) = 0 := by
    simpa [coeff_zero, bit_one hm, bit_one hn,
      CharTwo.add_self_eq_zero] using h0
  rw [CLG, ite_eq_right (by omega : ¬ n % 2 = 0)]
  change X * poly (v / 2) = _
  rw [← hv]
  conv_rhs => rw [expand, hv0, map_zero, zero_add]

theorem double_parity {m : ℕ} (hm : m % 2 = 1) (n : ℕ) :
    doubleState m n % 2 = n % 2 := by
  have eq := congrArg (fun p : R => p.coeff 0) (poly_doubleState m n)
  apply parity_eq
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · simpa [coeff_zero, pow_two, bit_one hm, bit_zero h] using eq
  · simpa [coeff_zero, pow_two, bit_one hm, bit_one h] using eq

private theorem even_of_factor {n : ℕ} {q : R} (h : poly n = X * q) : n % 2 = 0 := by
  have e := congrArg (fun p : R => p.coeff 0) h
  apply parity_eq (b := 0)
  simpa [coeff_zero] using e

theorem double_even_steps {m n : ℕ} (hm : m % 2 = 1) (he : n % 2 = 0) :
    CLG m (doubleState m n) % 2 = 0 ∧
    CLG m (CLG m (doubleState m n)) = doubleState m (CLG m n) := by
  let d := doubleState m n
  let u := CLG m n
  have de : d % 2 = 0 := (double_parity hm n).trans he
  have hd : poly (CLG m d) = X * poly (doubleState m u) := by
    apply mul_left_cancel₀ (Polynomial.X_ne_zero (R := ZMod 2))
    rw [step_even de, poly_doubleState, poly_doubleState, ← step_even (m := m) he]
    ring
  have we := even_of_factor hd
  refine ⟨we, poly_inj ?_⟩
  apply mul_left_cancel₀ (Polynomial.X_ne_zero (R := ZMod 2))
  exact (step_even we).trans hd

theorem double_odd_steps {m n : ℕ} (hm : m % 2 = 1) (ho : n % 2 = 1) :
    CLG m (doubleState m n) % 2 = 1 ∧
    CLG m (CLG m (doubleState m n)) = doubleState m (CLG m n) := by
  let d := doubleState m n
  let u := CLG m n
  let w := CLG m d
  have hd : d % 2 = 1 := (double_parity hm n).trans ho
  have sq : (X * poly u)^2 = (poly m * poly n)^2 + 1 := by
    rw [step_odd hm ho, add_pow_char (p := 2), one_pow]
  have hw : poly w = X * (poly u)^2 + poly m * (poly n)^2 := by
    apply mul_left_cancel₀ (Polynomial.X_ne_zero (R := ZMod 2))
    calc
      X * poly w = poly m * ((poly m + X) * (poly n)^2) + 1 := by rw [step_odd hm hd, poly_doubleState]
      _ = (poly m * poly n)^2 + 1 + X * (poly m * (poly n)^2) := by ring
      _ = _ := by rw [← sq]; ring
  have wo : w % 2 = 1 := by
    apply parity_eq (b := 1)
    have e := congrArg (fun p : R => p.coeff 0) hw
    simpa [coeff_zero, pow_two, bit_one hm, bit_one ho] using e
  refine ⟨wo, poly_inj ?_⟩
  apply mul_left_cancel₀ (Polynomial.X_ne_zero (R := ZMod 2))
  calc
    X * poly (CLG m w) = poly m * (X * (poly u)^2 + poly m * (poly n)^2) + 1 := by rw [step_odd hm wo, hw]
    _ = X * poly m * (poly u)^2 + ((poly m * poly n)^2 + 1) := by ring
    _ = X * poly (doubleState m u) := by rw [← sq, poly_doubleState]; ring

end Collatz.P.S0125Aux

open Collatz.D.CarryLessGeneral Collatz.P.S0125Aux in
theorem Collatz.P.S0125 : Collatz.S.S0125 := by
  intro m n hm
  rcases Nat.mod_two_eq_zero_or_one n with he | ho
  · exact (double_even_steps hm he).2
  · exact (double_odd_steps hm ho).2
