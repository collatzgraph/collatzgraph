import Collatz.S.S0172
import Collatz.Known.Sol.T003
import Mathlib.Data.Nat.Log

namespace Collatz.P.S0172Aux

open Collatz.Loop

/-- Bernoulli's inequality at step q, with denominators cleared. -/
private theorem doubling (q : ℕ) (hq : 0 < q) : 2 * q ^ q ≤ (q + 1) ^ q := by
  have estimate (r : ℕ) : (q + r) * q ^ r ≤ q * (q + 1) ^ r := by
    induction r with
    | zero => simp
    | succ r ih =>
      calc
        _ = ((q + (r + 1)) * q) * q ^ r := by ring
        _ ≤ ((q + r) * (q + 1)) * q ^ r :=
          Nat.mul_le_mul_right _ (by nlinarith)
        _ = ((q + r) * q ^ r) * (q + 1) := by ring
        _ ≤ q * (q + 1) ^ r * (q + 1) := Nat.mul_le_mul_right _ ih
        _ = _ := by ring
  apply Nat.le_of_mul_le_mul_left _ hq
  rw [show q * (2 * q ^ q) = (q + q) * q ^ q by ring]
  exact estimate q

/-- Each block of q factors contributes at least one doubling. -/
private theorem blocks {q a d : ℕ} (hq : 0 < q) (ha : q * d ≤ a) :
    2 ^ d * q ^ a ≤ (q + 1) ^ a := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le ha
  rw [pow_add, pow_add, pow_mul, pow_mul, ← mul_assoc, ← mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (doubling q hq) d)
    (Nat.pow_le_pow_left (Nat.le_succ q) r)

/-- At an odd value y ≤ B, the +1 in 3y+1 gains at least a factor
(3B+1)/(3B) over 3y. Multiplying these gains only needs a bounded prefix. -/
private theorem growth (m B k : ℕ) (bound : ∀ j, j < k → T^[j] m ≤ B) :
    (3 * (3 * B + 1)) ^ oddCount T m k * m ≤
      (3 * B) ^ oddCount T m k * (2 ^ k * T^[k] m) := by
  induction k with
  | zero => simp [oddCount]
  | succ k ih =>
    specialize ih fun j hj => bound j (Nat.lt_succ_of_lt hj)
    have hy := bound k (Nat.lt_succ_self k)
    rw [oddCount, Function.iterate_succ_apply', pow_succ 2, mul_assoc (2 ^ k) 2]
    rcases Nat.mod_two_eq_zero_or_one (T^[k] m) with he | ho
    · rw [he, Nat.add_zero, two_T_even' he]
      exact ih
    · rw [ho, two_T_odd' ho, pow_succ, pow_succ]
      let a := oddCount T m k
      have gain : 3 * (3 * B + 1) * T^[k] m ≤ 3 * B * (3 * T^[k] m + 1) := by
        nlinarith
      calc
        _ = 3 * (3 * B + 1) * ((3 * (3 * B + 1)) ^ a * m) := by unfold a; ring
        _ ≤ 3 * (3 * B + 1) * ((3 * B) ^ a * (2 ^ k * T^[k] m)) :=
          Nat.mul_le_mul_left _ ih
        _ = (3 * B) ^ a * 2 ^ k * (3 * (3 * B + 1) * T^[k] m) := by ring
        _ ≤ (3 * B) ^ a * 2 ^ k * (3 * B * (3 * T^[k] m + 1)) :=
          Nat.mul_le_mul_left _ gain
        _ = _ := by unfold a; ring

/-- A finite-prefix criterion. Any d with B < 2^d m suffices, and the
coefficient is strictly below one at the endpoint itself. -/
theorem endpoint {m B d k : ℕ} (hB : 0 < B) (hd : B < 2 ^ d * m)
    (hk : 6 * B * d ≤ k) (bound : ∀ j, j ≤ k → T^[j] m ≤ B) :
    3 ^ oddCount T m k < 2 ^ k := by
  let a := oddCount T m k
  let q := 3 * B
  have hq : 0 < q := by unfold q; positivity
  by_contra! heavy
  have ha : q * d ≤ a := by
    have hc : 2 ^ k ≤ 2 ^ (2 * a) := by
      rw [pow_mul]
      exact heavy.trans (Nat.pow_le_pow_left (by decide : 3 ≤ 2 ^ 2) a)
    have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hc
    unfold q
    nlinarith
  have h := growth m B k fun j hj => bound j hj.le
  rw [mul_pow] at h
  have impossible : 3 ^ a * q ^ a * B < 3 ^ a * q ^ a * B := calc
    _ < 3 ^ a * q ^ a * (2 ^ d * m) := Nat.mul_lt_mul_of_pos_left hd (by positivity)
    _ = 3 ^ a * (2 ^ d * q ^ a) * m := by ring
    _ ≤ 3 ^ a * (q + 1) ^ a * m :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (blocks hq ha))
    _ ≤ q ^ a * (2 ^ k * T^[k] m) := h
    _ ≤ q ^ a * (3 ^ a * B) := Nat.mul_le_mul_left _ (Nat.mul_le_mul heavy (bound k le_rfl))
    _ = _ := by ring
  exact (lt_irrefl _ impossible)

end Collatz.P.S0172Aux

theorem Collatz.P.S0172 : Collatz.S.S0172 := by
  intro m B hm bound
  have hmB : m ≤ B := bound 0
  have hB : 2 ≤ B := hm.trans hmB
  refine ⟨6 * B * Nat.log 2 B, ?_, ?_⟩
  · calc
      _ ≤ 6 * B * B := Nat.mul_le_mul_left _ (Nat.log_le_self 2 B)
      _ ≤ 4 * B ^ 3 := by nlinarith [Nat.mul_le_mul_right (B ^ 2) hB]
  · apply Collatz.P.S0172Aux.endpoint (d := Nat.log 2 B) (by omega) _ le_rfl
      (fun j _ => bound j)
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) B
    rw [pow_succ] at h
    exact lt_of_lt_of_le h (Nat.mul_le_mul_left _ hm)
