import Collatz.S.S0047

namespace Collatz.P.S0047Aux

/-- Past log₂ n = 20, the exponential lower bound on n exceeds the linear upper bound. -/
private theorem exponential_gap (j : ℕ) :
    92000 * (21 + j + 1) < (2 : ℕ) ^ (21 + j) := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [← Nat.add_assoc 21 j 1, pow_succ]
    omega

end Collatz.P.S0047Aux

open Collatz

theorem Collatz.P.S0047 : Collatz.S.S0047 := by
  intro hAdd hGap n k hn hk hstop hfirst hreturn
  let a := oddCount T n k
  let p : ℕ := 2 ^ k
  let q : ℕ := 3 ^ a
  change q < p at hstop
  have hscaled : p * n ≤ q * n + p * (Nat.log 2 n + 1) :=
    (Nat.mul_le_mul_left p hreturn).trans (hAdd n k hn hstop hfirst)
  have hgap : p ≤ 92000 * (p - q) := hGap k a hk hstop
  have hbound : (p - q) * n ≤ (p - q) * (92000 * (Nat.log 2 n + 1)) := calc
    (p - q) * n ≤ p * (Nat.log 2 n + 1) := by rw [Nat.sub_mul]; omega
    _ ≤ (92000 * (p - q)) * (Nat.log 2 n + 1) := Nat.mul_le_mul_right _ hgap
    _ = (p - q) * (92000 * (Nat.log 2 n + 1)) := by ring
  have hnBound := Nat.le_of_mul_le_mul_left hbound (Nat.sub_pos_of_lt hstop)
  by_contra! hlarge
  have hlog : 21 ≤ Nat.log 2 n := by omega
  have hExp := Collatz.P.S0047Aux.exponential_gap (Nat.log 2 n - 21)
  have hIndex : 21 + (Nat.log 2 n - 21) = Nat.log 2 n := by omega
  rw [hIndex] at hExp
  exact hExp.not_ge ((Nat.pow_log_le_self 2 (by omega : n ≠ 0)).trans hnBound)
