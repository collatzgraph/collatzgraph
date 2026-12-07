import Collatz.S.S0051
import Collatz.Known.Sol2

namespace Collatz.P.S0051Aux

open Collatz

private theorem one_step (x m : ℕ) (hodd : x % 2 = 1 → m ≤ x) :
    (2 * T x) * m ^ (x % 2) ≤ x * (3 * m + 1) ^ (x % 2) := by
  rcases Nat.mod_two_eq_zero_or_one x with he | ho
  · simp [he, two_T_even he]
  · have := hodd ho
    rw [two_T_odd ho, ho, pow_one, pow_one]
    nlinarith

private theorem segment (n j m : ℕ)
    (hodd : ∀ i, i < j → T^[i] n % 2 = 1 → m ≤ T^[i] n) :
    (2 ^ j * m ^ oddCount T n j) * T^[j] n ≤ n * (3 * m + 1) ^ oddCount T n j := by
  induction j with
  | zero => simp [oddCount]
  | succ j ih =>
    have hprev := ih (fun i hi => hodd i (by omega))
    let x := T^[j] n
    let a := oddCount T n j
    have hs := one_step x m (hodd j (by omega))
    rw [Function.iterate_succ_apply', oddCount, pow_add m, pow_add (3 * m + 1)]
    change 2 ^ (j + 1) * (m ^ a * m ^ (x % 2)) * T x ≤ _
    calc
      _ = (2 ^ j * m ^ a) * ((2 * T x) * m ^ (x % 2)) := by ring
      _ ≤ (2 ^ j * m ^ a) * (x * (3 * m + 1) ^ (x % 2)) := Nat.mul_le_mul_left _ hs
      _ = ((2 ^ j * m ^ a) * x) * (3 * m + 1) ^ (x % 2) := by ac_rfl
      _ ≤ (n * (3 * m + 1) ^ a) * (3 * m + 1) ^ (x % 2) := Nat.mul_le_mul_right _ hprev
      _ = _ := by rw [Nat.mul_assoc]

end Collatz.P.S0051Aux

open Collatz in
theorem Collatz.P.S0051 : Collatz.S.S0051 := by
  intro n j m hn _ hrise hodd
  have h := Collatz.P.S0051Aux.segment n j m hodd
  have scaled := (Nat.mul_le_mul_left (2 ^ j * m ^ oddCount T n j) hrise).trans h
  rw [Nat.mul_comm _ n] at scaled
  exact Nat.le_of_mul_le_mul_left scaled hn
