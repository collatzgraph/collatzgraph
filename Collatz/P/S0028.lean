import Collatz.S.S0028

namespace Collatz.P.S0028Aux

open Collatz

/-- Follow just the non-dropping prefix. Before the first drop, its coefficient
numerator must stay at least as large as its denominator. -/
private def checkPrefix (n x p q : ℕ) : ℕ → Bool
  | 0 => decide (x < n)
  | fuel + 1 => decide (x < n) ||
      (decide (q ≤ p) && checkPrefix n (T x) (p * 3 ^ (x % 2)) (q * 2) fuel)

private theorem checkPrefix_sound {n k : ℕ} (hgap : 3 ^ oddCount T n k < 2 ^ k)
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

/-- The finite range excluded by S0027 needs at most 59 steps per start. -/
private theorem small (i : Fin 64) (hi : 2 ≤ i.val) :
    checkPrefix i i 1 1 59 = true := by
  revert i
  decide +kernel

end Collatz.P.S0028Aux

open Collatz Collatz.P.S0028Aux in
theorem Collatz.P.S0028 : Collatz.S.S0028 := by
  intro hadjust hprefix n k hn hgap
  by_cases hsmall : n < 64
  · exact checkPrefix_sound hgap 59 0 (Nat.zero_le k) (small ⟨n, hsmall⟩ hn)
  classical
  have hex : ∃ j, 3 ^ oddCount T n j < 2 ^ j := ⟨k, hgap⟩
  let t := Nat.find hex
  have ht : t ≤ k := Nat.find_min' hex hgap
  have hadj := hadjust n t (by omega) (Nat.find_spec hex)
    (fun j hj => Nat.le_of_not_gt (Nat.find_min hex hj))
  by_contra! hstay
  exact hadj.not_ge (hprefix n t (by omega) (fun j hj => hstay j (hj.trans ht)))
