import Collatz.S.S0031
import Collatz.Known.Sol.T001
import Collatz.Known.Sol3

namespace Collatz.P.S0031Aux

private theorem fifth_power_gap (n : ℕ) (hn : 32 ≤ n) :
    (3 * n + 1) ^ 5 < 2 ^ 8 * n ^ 5 := by
  have hscale : 32 * (3 * n + 1) ≤ 97 * n := by omega
  have hpow := Nat.pow_le_pow_left hscale 5
  rw [mul_pow, mul_pow] at hpow
  have hstrict : 97 ^ 5 * n ^ 5 < 32 ^ 5 * (2 ^ 8 * n ^ 5) := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
  by_contra! h
  exact hstrict.not_ge ((Nat.mul_le_mul_left _ h).trans hpow)

private theorem density_gap (n a k : ℕ) (hn : 32 ≤ n) (hk : 0 < k)
    (hdensity : 8 * a ≤ 5 * k) :
    (3 * n + 1) ^ a < 2 ^ k * n ^ a := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simpa only [pow_zero, Nat.mul_one] using
      (Nat.one_lt_pow (by omega : k ≠ 0) (by decide : 1 < (2 : ℕ)))
  · by_contra! h
    have hpow := Nat.pow_lt_pow_left (fifth_power_gap n hn) (by omega : a ≠ 0)
    have hstrict : (3 * n + 1) ^ (5 * a) < 2 ^ (8 * a) * n ^ (5 * a) := by
      simpa only [mul_pow, ← pow_mul] using hpow
    have hraised : 2 ^ (k * 5) * n ^ (a * 5) ≤ (3 * n + 1) ^ (a * 5) := by
      simpa only [mul_pow, ← pow_mul] using (Nat.pow_le_pow_left h 5)
    rw [Nat.mul_comm k 5, Nat.mul_comm a 5] at hraised
    have hmonotone : 2 ^ (8 * a) ≤ (2 : ℕ) ^ (5 * k) :=
      Nat.pow_le_pow_right (by decide) hdensity
    exact hstrict.not_ge ((Nat.mul_le_mul_right _ hmonotone).trans hraised)

end Collatz.P.S0031Aux

open Collatz

/-- A prefix of odd density at most five eighths must descend for starts at
least 32. The existing verified range gives descent for the smaller starts. -/
theorem Collatz.P.S0031 : Collatz.S.S0031 := by
  intro hdensity hnondecreasing
  apply Collatz.Loop.reaches_one_of_lt
  intro n hn
  by_cases hsmall : n < 32
  · obtain ⟨j, hj⟩ := verified400 n (by omega) (by omega)
    refine ⟨j, ?_⟩
    rw [hj]
    omega
  · obtain ⟨k, hk, hcount⟩ := hdensity n (by omega)
    by_contra hno
    have hprefix : ∀ j, j ≤ k → n ≤ T^[j] n := by
      intro j _
      exact Nat.le_of_not_gt (fun hj => hno ⟨j, hj⟩)
    exact (Collatz.P.S0031Aux.density_gap n (oddCount T n k) k (by omega) hk hcount).not_ge
      (hnondecreasing n k (by omega) hprefix)
