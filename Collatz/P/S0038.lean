import Collatz.S.S0038

namespace Collatz.P.S0038Aux

open Collatz

/-- The prefix invariant used in S0028: before the first physical drop, the
coefficient numerator must still be at least its denominator. -/
def checkPrefix (n x p q : ℕ) : ℕ → Bool
  | 0 => decide (x < n)
  | fuel + 1 => decide (x < n) ||
      (decide (q ≤ p) && checkPrefix n (T x) (p * 3 ^ (x % 2)) (q * 2) fuel)

theorem checkPrefix_sound {n k : ℕ} (hgap : 3 ^ oddCount T n k < 2 ^ k)
    (fuel i : ℕ) (hi : i ≤ k)
    (h : checkPrefix n (T^[i] n) (3 ^ oddCount T n i) (2 ^ i) fuel = true) :
    ∃ j, j ≤ k ∧ T^[j] n < n := by
  induction fuel generalizing i with
  | zero => exact ⟨i, hi, by simpa [checkPrefix] using h⟩
  | succ fuel ih =>
    simp only [checkPrefix, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with hdrop | ⟨hcoeff, hnext⟩
    · exact ⟨i, hi, hdrop⟩
    · have hlt : i < k := lt_of_le_of_ne hi (fun e => hgap.not_ge (e ▸ hcoeff))
      apply ih (i + 1) hlt
      simpa only [Function.iterate_succ_apply', oddCount, pow_add, pow_succ] using hnext

/-- A binary tree checks a block of starting values with logarithmic nesting.
Only starts up to the bound in S0036 require an orbit check. -/
private def block (lo : ℕ) : ℕ → Bool
  | 0 => decide (4614 < lo) || checkPrefix lo lo 1 1 81
  | d + 1 => block lo d && block (lo + 2 ^ d) d

private theorem block_sound {n : ℕ} (hn : n ≤ 4614) (d lo : ℕ)
    (hl : lo ≤ n) (hu : n < lo + 2 ^ d) (h : block lo d = true) :
    checkPrefix n n 1 1 81 = true := by
  induction d generalizing lo with
  | zero =>
    simp only [pow_zero] at hu
    have heq : lo = n := by omega
    simpa [block, heq, Nat.not_lt.mpr hn] using h
  | succ d ih =>
    obtain ⟨hleft, hright⟩ := Bool.and_eq_true_iff.mp h
    rw [pow_succ] at hu
    by_cases hm : n < lo + 2 ^ d
    · exact ih lo hl hm hleft
    · exact ih (lo + 2 ^ d) (by omega) (by omega) hright

private theorem certificate : block 2 13 = true := by decide +kernel

theorem small {n k : ℕ} (hn : 2 ≤ n) (hsmall : n ≤ 4614)
    (hgap : 3 ^ oddCount T n k < 2 ^ k) : ∃ j, j ≤ k ∧ T^[j] n < n :=
  checkPrefix_sound hgap 81 0 (Nat.zero_le k)
    (block_sound hsmall 13 2 hn (by norm_num; omega) certificate)

end Collatz.P.S0038Aux

theorem Collatz.P.S0038 : Collatz.S.S0038 := by
  intro hparadox n k hn hgap
  by_cases hsmall : n ≤ 4614
  · exact Collatz.P.S0038Aux.small hn hsmall hgap
  refine ⟨k, le_rfl, ?_⟩
  by_contra! hrise
  exact hsmall (hparadox n k (by omega) hgap hrise)
