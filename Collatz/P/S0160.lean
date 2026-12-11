import Collatz.S.S0160
import Collatz.P.S0076

open Collatz Collatz.P.S0076Aux in
theorem Collatz.P.S0160 : Collatz.S.S0160 := by
  classical
  intro hgoal A hA
  have hit_iff (n : ℕ) (hn : 0 < n) : A n ↔ A 1 := by
    have hiter (k : ℕ) : A n ↔ A (T^[k] n) := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact ih.trans (hA _ (iterate_T_pos hn k))
    obtain ⟨k, hk⟩ := hgoal n hn
    simpa only [hk] using hiter k
  by_cases h1 : A 1
  · refine ⟨1, fun ε hε => ⟨0, fun x _ => ?_⟩⟩
    have hsum : (∑ n ∈ Finset.Icc 1 x, (if A n then (1 : ℝ) / n else 0)) =
        ∑ n ∈ Finset.Icc 1 x, (1 : ℝ) / n := by
      apply Finset.sum_congr rfl
      intro n hn
      have hpos := (Finset.mem_Icc.mp hn).1
      simp [(hit_iff n (by omega)).mpr h1]
    rw [hsum, one_mul, sub_self, abs_zero]
    positivity
  · refine ⟨0, fun ε hε => ⟨0, fun x _ => ?_⟩⟩
    have hsum : (∑ n ∈ Finset.Icc 1 x, (if A n then (1 : ℝ) / n else 0)) = 0 := by
      apply Finset.sum_eq_zero
      intro n hn
      have hpos := (Finset.mem_Icc.mp hn).1
      have hnot : ¬ A n := fun h => h1 ((hit_iff n (by omega)).mp h)
      rw [ite_eq_right hnot]
    rw [hsum, zero_mul, sub_self, abs_zero]
    positivity
