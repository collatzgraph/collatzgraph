import Collatz.S.S0423

/-!
Any nonempty segment ending at a positive value m no larger than its
starting value increases the coefficient ratio by a factor at least
1 + 1/(3m). Before the first odd step, the orbit simply halves. At the
first odd step the additive term supplies the entire required surplus,
which all subsequent steps preserve. No intermediate minimum is needed.
-/

namespace Collatz.P.S0423Aux

private theorem step (x : ℕ) : 3 ^ (x % 2) * (3 * x) ≤ 2 * (3 * T x) := by
  rcases (show x % 2 = 0 ∨ x % 2 = 1 by omega) with he | ho
  · simp [T, he]
    omega
  · simp [T, ho]
    omega

theorem suffix (n j p m : ℕ) (hjp : j < p) (hm : 0 < m) (endpt : T^[p] n = m)
    (h : m ≤ T^[j] n) :
    2 ^ j * 3 ^ oddCount T n p * (3*m+1) ≤ 2 ^ p * 3 ^ oddCount T n j * (3*m) := by
  have aux (t : ℕ) (ht : j ≤ t) :
      (oddCount T n t = oddCount T n j ∧ 2^j * T^[j] n = 2^t * T^[t] n) ∨
      2 ^ j * 3 ^ oddCount T n t * (3*m+1) ≤
        2 ^ t * 3 ^ oddCount T n j * (3 * T^[t] n) := by
    induction t, ht using Nat.le_induction with
    | base => exact Or.inl ⟨rfl, rfl⟩
    | succ t ht ih =>
      rw [oddCount, Function.iterate_succ_apply']
      rcases ih with ⟨ha,hx⟩ | gain
      · set x := T^[t] n
        rcases (show x % 2 = 0 ∨ x % 2 = 1 by omega) with he | ho
        · have e : 2 * T x = x := by simp [T,he]; omega
          left
          rw [he, Nat.add_zero, pow_succ, mul_assoc, e]
          exact ⟨ha,hx⟩
        · have e : 2 * T x = 3 * x + 1 := by simp [T,ho]; omega
          have u : 2^j * (3*m+1) ≤ 2^t * (2 * T x) := by
            rw [e]
            linarith only [Nat.mul_le_mul_left (2^j) h, hx,
              Nat.pow_le_pow_right (by decide : 0 < 2) ht]
          right
          rw [ha, ho, pow_succ (3:ℕ), pow_succ (2:ℕ)]
          calc
            _ = (3^oddCount T n j * 3) * (2^j * (3*m+1)) := by ring
            _ ≤ (3^oddCount T n j * 3) * (2^t * (2 * T x)) := Nat.mul_le_mul_left _ u
            _ = _ := by ring
      · right
        rw [pow_add, pow_succ (2:ℕ)]
        calc
          _ = (2^j * 3^oddCount T n t * (3*m+1)) * 3^(T^[t] n % 2) := by ring
          _ ≤ (2^t * 3^oddCount T n j * (3 * T^[t] n)) * 3^(T^[t] n % 2) :=
            Nat.mul_le_mul_right _ gain
          _ = 2^t * 3^oddCount T n j * (3^(T^[t] n % 2) * (3 * T^[t] n)) := by ring
          _ ≤ 2^t * 3^oddCount T n j * (2 * (3 * T (T^[t] n))) :=
            Nat.mul_le_mul_left _ (step _)
          _ = _ := by ring
  rcases aux p hjp.le with ⟨ha,_⟩ | gain
  · have hp : 2^j * 2 ≤ 2^p := by
      rw [← pow_succ]
      exact Nat.pow_le_pow_right (by decide) hjp
    rw [ha]
    calc
      _ ≤ 2^j * 3^oddCount T n j * (2 * (3*m)) :=
        Nat.mul_le_mul_left _ (by omega)
      _ = 2^j * 2 * (3^oddCount T n j * (3*m)) := by ring
      _ ≤ 2^p * (3^oddCount T n j * (3*m)) := Nat.mul_le_mul_right _ hp
      _ = _ := by ring
  · simpa only [endpt] using gain

/-- The extended bound is attained on the suffix 1, 2, 1. -/
theorem attained : T^[2] 1 = 1 ∧ T^[1] 1 = 2 ∧
    2^0 * 3^oddCount T 1 2 * (3*1+1) = 2^2 * 3^oddCount T 1 0 * (3*1) :=
  ⟨rfl, rfl, rfl⟩

end Collatz.P.S0423Aux

theorem Collatz.P.S0423 : Collatz.S.S0423 := by
  intro m p hm _ hp hmin j hj
  have g := Collatz.P.S0423Aux.suffix m j p m hj (by omega) hp (hmin j)
  have b : 2^j * 3^Collatz.oddCount Collatz.T m p * (3*m) <
      2^j * 3^Collatz.oddCount Collatz.T m p * (3*m+1) :=
    Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
  exact Nat.lt_of_mul_lt_mul_right (b.trans_le g)
