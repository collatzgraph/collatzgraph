import Collatz.S.S0284
import Collatz.P.S0172

/-!
The finite-prefix lemma from the proof of S0172 works directly on
the coefficient glide. With ceiling B the horizon 6 B floor(log₂ B)
suffices. This also covers even starting values.
-/

namespace Collatz.P.S0284Aux

theorem short (ceiling : S.S0283) {m : ℕ} (big : 1500000000 < m) :
    ∃ k, k ≤ 6 * (4*m)^6 * Nat.log 2 ((4*m)^6) ∧
      k ≤ (4*m)^20 ∧ 3 ^ oddCount T m k < 2 ^ k := by
  let B := (4*m)^6
  let L := 6 * B * Nat.log 2 B
  have room : L ≤ (4*m)^20 := calc
    L ≤ 6 * B * B := Nat.mul_le_mul_left _ (Nat.log_le_self 2 B)
    _ = 6 * (4*m)^12 := by unfold B; rw [mul_assoc, ←pow_add]
    _ ≤ (4*m)^1 * (4*m)^12 := Nat.mul_le_mul_right _ (by rw [pow_one]; omega)
    _ ≤ (4*m)^20 := by rw [←pow_add]; exact Nat.pow_le_pow_right (by omega) (by decide)
  by_contra none
  have heavy (j) (hj : j ≤ L) : 2^j ≤ 3 ^ oddCount T m j :=
    le_of_not_gt fun h => none ⟨j,hj,hj.trans room,h⟩
  have bound (j) (hj : j ≤ L) : T^[j] m ≤ B :=
    (ceiling m j big (hj.trans room) (fun i hi => heavy i (hi.trans hj))).le
  have large : B < 2 ^ Nat.log 2 B * m := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) B
    rw [pow_succ] at h
    exact h.trans_le (Nat.mul_le_mul_left _ (by omega))
  exact (heavy L le_rfl).not_gt
    (S0172Aux.endpoint (by unfold B; positivity) large le_rfl bound)

end Collatz.P.S0284Aux

theorem Collatz.P.S0284 : Collatz.S.S0284 := by
  intro ceiling _ m _ big
  obtain ⟨k,_,h,cross⟩ := Collatz.P.S0284Aux.short ceiling big
  exact ⟨k,h,cross⟩
