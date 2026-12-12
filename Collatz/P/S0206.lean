import Collatz.S.S0206
import Mathlib.Data.Nat.Log

namespace Collatz.P.S0206Aux

open Collatz

/-- Any upper bound D on the odd-count exponent must pay for the
entire prefix, up to one binary logarithm of its length. -/
theorem cost (large : S.S0008) (heavy : S.S0007) {n k D : ℕ}
    (hn : 2 ≤ n) (gap : 3 ^ oddCount T n k < 2 ^ k)
    (stay : ∀ j, j ≤ k → n ≤ T^[j] n)
    (tel : 2 ^ oddCount T n k ≤ (n+1)^D) :
    k ≤ 30 * D * (Nat.log 2 k + 1) := by
  have hk : 1 ≤ k := by
    by_contra! h
    simp [show k = 0 by omega, oddCount] at gap
  have small : n+1 ≤ k^15 := by
    by_contra! h
    obtain ⟨i,hi,lt⟩ := large n k hn hk (by omega) gap
    exact lt.not_ge (stay i hi)
  let a := oddCount T n k
  have hp : 2^k * n^a ≤ (4*n)^a :=
    (heavy n k (by omega) stay).trans (Nat.pow_le_pow_left (by omega) _)
  rw [mul_pow] at hp
  have h : 2^k ≤ 2^(30 * D * (Nat.log 2 k + 1)) := calc
    _ ≤ 4^a := Nat.le_of_mul_le_mul_right hp (by positivity)
    _ = (2^a)^2 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; rfl
    _ ≤ ((n+1)^D)^2 := Nat.pow_le_pow_left tel _
    _ ≤ (((2^(Nat.log 2 k + 1))^15)^D)^2 :=
      Nat.pow_le_pow_left (Nat.pow_le_pow_left
        (small.trans (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide) k).le _)) _) _
    _ = _ := by rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h

theorem log_cost {k : ℕ} (hk : 100000 < k) :
    30 * 196 * (Nat.log 2 k + 1) < k := by
  have step (d : ℕ) : 30 * 196 * (17 + d + 1) < 2^(17+d) := by
    induction d with
    | zero => decide
    | succ d ih => rw [← Nat.add_assoc 17 d 1, pow_succ]; omega
  by_cases h : Nat.log 2 k < 17
  · omega
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
  have le := Nat.pow_log_le_self 2 (by omega : k ≠ 0)
  rw [hd] at le ⊢
  exact (step d).trans_le le

end Collatz.P.S0206Aux

open Collatz Collatz.P.S0206Aux in
theorem Collatz.P.S0206 : Collatz.S.S0206 := by
  intro tel large heavy short n k hn gap few
  by_cases hk : k ≤ 100000
  · exact short n k hn hk gap
  by_contra! stay
  have h := cost large heavy hn gap stay (tel n k)
  apply (log_cost (by omega : 100000 < k)).not_ge
  refine h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ?_))
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.add_le_add_right few 1)).trans (by decide)
