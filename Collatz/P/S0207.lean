import Collatz.S.S0207

namespace Collatz.P.S0207Aux

open Collatz

/-- Beyond 31 the per-odd-step factor is at most 97/32, whose
fifth power is smaller than 256. -/
theorem ratio {n k : ℕ} (hn : 32 ≤ n)
    (h : 2^k*n^oddCount T n k ≤ (3*n+1)^oddCount T n k) :
    5*k ≤ 8*oddCount T n k := by
  let a := oddCount T n k
  have inner : (3*n+1)^5 ≤ 2^8*n^5 := by
    apply Nat.le_of_mul_le_mul_left (c := 32^5) _ (by decide)
    calc
      _ = (32*(3*n+1))^5 := (mul_pow _ _ _).symm
      _ ≤ (97*n)^5 := Nat.pow_le_pow_left (by omega) _
      _ = 97^5*n^5 := mul_pow _ _ _
      _ ≤ (32^5*2^8)*n^5 := Nat.mul_le_mul_right _ (by decide)
      _ = _ := Nat.mul_assoc _ _ _
  have hp : 2^(5*k) * (n^5)^a ≤ 2^(8*a) * (n^5)^a := calc
    _ = (2^k*n^a)^5 := by
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm 5 k, Nat.mul_comm 5 a]
    _ ≤ ((3*n+1)^a)^5 := Nat.pow_le_pow_left h _
    _ = ((3*n+1)^5)^a := by rw [← pow_mul, ← pow_mul, Nat.mul_comm a]
    _ ≤ (2^8*n^5)^a := Nat.pow_le_pow_left inner _
    _ = _ := by rw [mul_pow, pow_mul]
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (Nat.le_of_mul_le_mul_right hp (by positivity))

theorem cost (large : S.S0008) (heavy : S.S0007) {n k D : ℕ}
    (hn : 2 ≤ n) (gap : 3 ^ oddCount T n k < 2 ^ k)
    (stay : ∀ j, j ≤ k → n ≤ T^[j] n)
    (tel : 2 ^ oddCount T n k ≤ (n+1)^D) :
    k ≤ 24 * D * (Nat.log 2 k + 1) := by
  have prod := heavy n k (by omega) stay
  rcases lt_or_ge n 32 with low | high
  · have hp := prod.trans (Nat.pow_le_pow_left (by omega : 3*n+1 ≤ 4*n) _)
    rw [mul_pow] at hp
    have h : 2^k ≤ 2^(10*D) := calc
      _ ≤ 4^oddCount T n k := Nat.le_of_mul_le_mul_right hp (by positivity)
      _ = (2^oddCount T n k)^2 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; rfl
      _ ≤ ((2^5)^D)^2 := Nat.pow_le_pow_left (tel.trans
        (Nat.pow_le_pow_left (by omega) D)) _
      _ = _ := by rw [← pow_mul, ← pow_mul]; congr 1; ring
    exact ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h).trans
      ((by omega : 10*D ≤ 24*D).trans (Nat.le_mul_of_pos_right _ (by omega)))
  have hk : 1 ≤ k := by
    by_contra! h
    simp [show k = 0 by omega, oddCount] at gap
  have small : n+1 ≤ k^15 := by
    by_contra! h
    obtain ⟨i,hi,lt⟩ := large n k hn hk (by omega) gap
    exact lt.not_ge (stay i hi)
  have h : 2^oddCount T n k ≤ 2^(15*D*(Nat.log 2 k + 1)) := calc
    _ ≤ (n+1)^D := tel
    _ ≤ ((2^(Nat.log 2 k + 1))^15)^D :=
      Nat.pow_le_pow_left (small.trans
        (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide) k).le _)) _
    _ = _ := by rw [← pow_mul, ← pow_mul]; congr 1; ring
  have ha := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h
  have len := ratio high prod
  rw [Nat.mul_assoc] at ha ⊢
  omega

end Collatz.P.S0207Aux

theorem Collatz.P.S0207 : Collatz.S.S0207 := by
  intro lin large heavy
  exact ⟨24, fun n k hn gap stay =>
    Collatz.P.S0207Aux.cost large heavy hn gap stay (lin n k)⟩
