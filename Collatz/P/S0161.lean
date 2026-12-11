import Collatz.S.S0161

namespace Collatz.P.S0161Aux

open Collatz

private theorem mersenne_iterate (m : ℕ) : ∀ i ≤ m,
    T^[i] (2 ^ m - 1) + 1 = 3 ^ i * 2 ^ (m - i) := by
  intro i
  induction i with
  | zero =>
    intro _
    simp only [Function.iterate_zero, id_eq, pow_zero, Nat.sub_zero, one_mul]
    have hp : 0 < (2 : ℕ) ^ m := by positivity
    omega
  | succ i ih =>
    intro hi
    let a := T^[i] (2 ^ m - 1)
    let q := 3 ^ i * 2 ^ (m - (i + 1))
    have hs : m - i = (m - (i + 1)) + 1 := by omega
    have ha : a + 1 = 2 * q := by
      calc
        a + 1 = 3 ^ i * 2 ^ (m - i) := ih (by omega)
        _ = 2 * q := by
          dsimp [q]
          rw [hs, pow_succ']
          ring
    have hodd : a % 2 ≠ 0 := by omega
    have hT : 2 * (T a + 1) = 3 * (a + 1) := by
      unfold T
      rw [ite_eq_right hodd]
      omega
    rw [Function.iterate_succ_apply']
    change T a + 1 = 3 ^ (i + 1) * 2 ^ (m - (i + 1))
    rw [pow_succ' 3 i, mul_assoc]
    change T a + 1 = 3 * q
    omega

end Collatz.P.S0161Aux

open Collatz Collatz.P.S0161Aux in
theorem Collatz.P.S0161 : Collatz.S.S0161 := by
  intro N L hN hdrop
  by_contra! hNpow
  let m := max L 2
  have hm : 2 ≤ m := le_max_right _ _
  have hLm : L ≤ m := le_max_left _ _
  have hpow : (2 : ℕ) ^ 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
  have hstart : 2 ^ m - 1 ≤ N := by
    rcases le_total L 2 with h | h
    · dsimp [m]
      rw [max_eq_right h]
      omega
    · dsimp [m]
      rw [max_eq_left h]
      omega
  obtain ⟨i, hi, hidrop⟩ := hdrop (2 ^ m - 1) (by omega) hstart
  have him : i ≤ m := hi.trans hLm
  have hiter := mersenne_iterate m i him
  have hpowle : (2 : ℕ) ^ m ≤ 3 ^ i * 2 ^ (m - i) := by
    calc
      2 ^ m = 2 ^ i * 2 ^ (m - i) := by rw [← pow_add, Nat.add_sub_of_le him]
      _ ≤ 3 ^ i * 2 ^ (m - i) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) i)
  omega
