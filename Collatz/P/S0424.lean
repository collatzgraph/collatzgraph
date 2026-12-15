import Collatz.S.S0424

/-!
Let Rᵢ = 2^i / 3^(oddCount T n i). Weight the affine function 5x+2 by Rᵢ.
An odd step adds Rᵢ to this potential, and an even step adds Rᵢ₊₁.
Both are at most the record Rⱼ. The initial term is strictly smaller
than Rⱼ (5n+2), even for n = 0. We clear denominators throughout.
-/

namespace Collatz.P.S0424Aux

theorem fifth (n j : ℕ) (hj : 0 < j)
    (recj : ∀ i, i < j → 2 ^ i * 3 ^ oddCount T n j < 2 ^ j * 3 ^ oddCount T n i) :
    5 * T^[j] n < 5 * n + j := by
  let C := 3 ^ oddCount T n j
  have aux : ∀ i, i ≤ j →
      2 ^ i * C * (5 * T^[i] n + 2) <
        2 ^ j * 3 ^ oddCount T n i * (5 * n + 2 + i) := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [Function.iterate_zero_apply, Nat.add_zero]
      exact Nat.mul_lt_mul_of_pos_right (recj 0 hj) (by omega)
    | succ i ih =>
      intro hi
      have h := ih (by omega)
      have curr : 2 ^ i * C < 2 ^ j * 3 ^ oddCount T n i := recj i hi
      have nxt : 2 ^ (i+1) * C ≤ 2 ^ j * 3 ^ oddCount T n (i+1) := by
        rcases hi.eq_or_lt with he | hl
        · rw [he]
        · exact (recj _ hl).le
      rw [oddCount] at nxt
      rw [Function.iterate_succ_apply', oddCount]
      set x := T^[i] n
      rcases (show x % 2 = 0 ∨ x % 2 = 1 by omega) with he | ho
      · have e : 2 * (5 * T x + 2) = (5 * x + 2) + 2 := by
          unfold T
          rw [ite_eq_left he]
          omega
        rw [he, Nat.add_zero] at nxt ⊢
        calc
          _ = 2^i * C * (2 * (5 * T x + 2)) := by rw [pow_succ]; ring
          _ = 2^i * C * (5 * x + 2) + 2^(i+1) * C := by rw [e, pow_succ]; ring
          _ < 2^j * 3 ^ oddCount T n i * (5 * n + 2 + i) + 2^j * 3 ^ oddCount T n i := Nat.add_lt_add_of_lt_of_le h nxt
          _ = _ := by ring
      · have e : 2 * (5 * T x + 2) = 3 * ((5 * x + 2) + 1) := by
          simp [T, ho]
          omega
        rw [ho, pow_succ (3:ℕ)]
        calc
          _ = 2^i * C * (2 * (5 * T x + 2)) := by rw [pow_succ]; ring
          _ = 3 * (2^i * C * (5 * x + 2) + 2^i * C) := by rw [e]; ring
          _ < 3 * (2^j * 3 ^ oddCount T n i * (5 * n + 2 + i) + 2^j * 3 ^ oddCount T n i) :=
            Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_of_lt_of_le h curr.le) (by decide)
          _ = _ := by ring
  have bound := Nat.lt_of_mul_lt_mul_left (aux j le_rfl)
  omega

end Collatz.P.S0424Aux

theorem Collatz.P.S0424 : Collatz.S.S0424 := by
  intro n j hj recj
  have h := Collatz.P.S0424Aux.fifth n j hj recj
  omega
