import Collatz.S.S0274
import Collatz.P.S0223

/-!
# A ceiling gives a shorter stopping bound

A segment with no drop cannot repeat, by the cycle hypothesis.
With ceiling X^20 the visit estimate from S0223 cuts the time bound
to 6 X^19, including for segments that start high above 1.
-/

namespace Collatz.P.S0274Aux

open Finset S0223Aux

theorem compress {n N X : ℕ} (pos : 0 < X)
    (inj : SimplePath n N) (low : ∀ i, i<N → T^[i] n < X^20) :
    N ≤ 6*X^19 := by
  let d := Nat.log 2 (X^20)
  have lo : 2^d ≤ X^20 := Nat.pow_log_le_self 2 (by positivity)
  have hi : X^20 < 2^(d+1) := Nat.lt_pow_succ_log_self (by decide) _
  have c := count inj (d+1)
  have cover : visits n N (d+1) = range N := by
    ext i
    rw [S0223Aux.mem,mem_range]
    exact ⟨And.left,fun h => ⟨h,(low _ h).trans hi⟩⟩
  rw [cover,card_range,pow_succ] at c
  have a : A^d ≤ (X:ℝ)^19 := by
    apply le_of_pow_le_pow_left₀ (n:=20) (by decide) (by positivity)
    calc
      _ = (A^20)^d := by rw [←pow_mul,←pow_mul,mul_comm]
      _ ≤ ((2:ℝ)^19)^d := pow_le_pow_left₀ (by unfold A;positivity) (by norm_num [A]) d
      _ = ((2:ℝ)^d)^19 := by rw [←pow_mul,←pow_mul,mul_comm]
      _ ≤ ((X:ℝ)^20)^19 := pow_le_pow_left₀ (by positivity) (by exact_mod_cast lo) _
      _ = _ := by rw [←pow_mul,←pow_mul,mul_comm]
  have r : (N:ℝ) ≤ 6*(X:ℝ)^19 := by
    have ap : 0 ≤ A^d := by unfold A;positivity
    unfold A at *
    linarith only [ap,c,a]
  exact_mod_cast r

theorem shorter (ceiling : Collatz.S.S0273) (cycles : Collatz.S.S0182)
    {n : ℕ} (big : 1500000000 < n) :
    ∃ i, i ≤ 6*(4*n)^19 ∧ T^[i] n < n := by
  by_contra! stay
  let B := 6*(4*n)^19
  have room : B ≤ (4*n)^20 := by
    rw [show (20:ℕ) = 19+1 from rfl,pow_succ' (4*n) 19]
    exact Nat.mul_le_mul_right _ (by omega)
  have inj : SimplePath n (B+1) := by
    intro i j ij hj eq
    have b := stay i (show i ≤ B by omega)
    have rep : T^[j-i] (T^[i] n) = T^[i] n := by
      rw [←Function.iterate_add_apply,Nat.sub_add_cancel ij.le,eq]
    have := cycles _ _ (by omega) (by omega) rep
    omega
  have all (i) (l : i < B+1) : T^[i] n < (4*n)^20 :=
    ceiling n i big (by omega) (fun j h => stay j (show j ≤ B by omega))
  exact (Nat.not_succ_le_self B) (compress (by omega : 0<4*n) inj all)

end Collatz.P.S0274Aux

theorem Collatz.P.S0274 : Collatz.S.S0274 := by
  intro ceiling cycles n big
  obtain ⟨i,hi,drop⟩ := Collatz.P.S0274Aux.shorter ceiling cycles big
  refine ⟨i,hi.trans ?_,drop⟩
  rw [show (20:ℕ) = 19+1 from rfl,pow_succ' (4*n) 19]
  exact Nat.mul_le_mul_right _ (by omega)
