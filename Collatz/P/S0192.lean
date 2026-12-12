import Collatz.S.S0192
import Collatz.Known.Sol.T003
import Collatz.Known.Sol.T004

namespace Collatz.P.S0192Aux

open Collatz.Loop

private def model (m t : ℕ) : ℚ :=
  (3 : ℚ) ^ oddCount T m t * m / 2 ^ t

private lemma model_le (m t : ℕ) : model m t ≤ T^[t] m := by
  have h : 3 ^ oddCount T m t * m ≤ 2 ^ t * T^[t] m := by
    rw [T003_affine]
    exact Nat.le_add_right _ _
  rw [model, div_le_iff₀ (by positivity), mul_comm (T^[t] m : ℚ)]
  exact_mod_cast h

private lemma model_step (m t : ℕ) : 2 * model m (t + 1) ≤ 3 * model m t := by
  have h : (3 : ℚ) ^ (T^[t] m % 2) ≤ 3 := by
    rcases Nat.mod_two_eq_zero_or_one (T^[t] m) with he | ho
    · norm_num [he]
    · norm_num [ho]
  unfold model
  rw [oddCount, pow_add, pow_succ (2 : ℚ), ← mul_div_assoc, mul_comm ((2 : ℚ) ^ t),
    mul_div_mul_left _ _ (by norm_num : (2 : ℚ) ≠ 0), ← mul_div_assoc,
    ← mul_assoc 3, mul_comm 3]
  gcongr

-- A minimum on a tail makes every later relative coefficient at least one.
private lemma restart {m s : ℕ} (hm : 0 < m)
    (hmin : ∀ k, model m s ≤ model m (s + k)) :
    ∀ k, 2 ^ k ≤ 3 ^ oddCount T (T^[s] m) k := by
  intro k
  have hpos : 0 < model m s := by unfold model; positivity
  have h := hmin k
  have hsplit : model m (s + k) =
      model m s * ((3 : ℚ) ^ oddCount T (T^[s] m) k / 2 ^ k) := by
    simp only [model, oddCount_add, pow_add]
    ring
  rw [hsplit, le_mul_iff_one_le_right hpos, one_le_div (by positivity)] at h
  exact_mod_cast h

end Collatz.P.S0192Aux

open Collatz Collatz.Loop Collatz.P.S0192Aux in
theorem Collatz.P.S0192 : Collatz.S.S0192 := by
  rintro ⟨C, hC⟩ hdiv
  refine ⟨C, ?_⟩
  intro r hr m hm hCm hinf X hmX
  rcases hmX.eq_or_lt with rfl | hX
  · refine ⟨0, le_rfl, ?_, hinf⟩
    simp only [Function.iterate_zero_apply]
    exact Nat.mul_le_mul_right m (by omega)
  have hu : ¬ BoundedOrbit m := by
    rintro ⟨B, hB⟩
    obtain ⟨j, hj⟩ := hdiv m hm hinf B
    exact hj.not_ge (hB j)
  have finite_below (B : ℕ) : {t : ℕ | T^[t] m < B}.Finite := by
    obtain ⟨N, hN⟩ := eventually_ge m hu B
    exact (Set.finite_Iio N).subset fun t ht => lt_of_not_ge fun h => (hN t h).not_gt ht
  have near (t : ℕ) : (r : ℚ) * T^[t] m ≤ (r + 1 : ℚ) * model m t := by
    rw [model, ← mul_div_assoc, le_div_iff₀ (by positivity), mul_assoc,
      mul_comm (T^[t] m : ℚ)]
    exact_mod_cast hC r hr m hm hCm hinf t
  -- Take the last visit below X. The model also has finite sublevel sets,
  -- since near-linearity bounds the orbit wherever the model is bounded.
  obtain ⟨u, huX, hlast⟩ := Set.exists_max_image _ id (finite_below X) ⟨0, hX⟩
  change T^[u] m < X at huX
  obtain ⟨B, hB⟩ := exists_nat_gt ((r + 1 : ℚ) * model m (u + 1))
  have hf : {t : ℕ | u < t ∧ model m t ≤ model m (u + 1)}.Finite := by
    apply (finite_below B).subset
    rintro t ⟨_, ht⟩
    have hlt : (T^[t] m : ℚ) < B := calc
      (T^[t] m : ℚ) ≤ (r : ℚ) * T^[t] m := by exact_mod_cast Nat.le_mul_of_pos_left _ hr
      _ ≤ (r + 1 : ℚ) * model m t := near t
      _ ≤ (r + 1 : ℚ) * model m (u + 1) := by gcongr
      _ < B := hB
    change T^[t] m < B
    exact_mod_cast hlt
  obtain ⟨s, ⟨hs, hsu⟩, hmin⟩ :=
    Set.exists_min_image _ (model m) hf ⟨u + 1, Nat.lt_succ_self _, le_rfl⟩
  refine ⟨s, le_of_not_gt (fun h => hs.not_ge (hlast s h)), ?_, ?_⟩
  · have hux : model m u ≤ X := (model_le m u).trans (by exact_mod_cast huX.le)
    have hbound : 2 * (r : ℚ) * T^[s] m ≤ 3 * (r + 1 : ℚ) * X := calc
      2 * (r : ℚ) * T^[s] m = 2 * ((r : ℚ) * T^[s] m) := mul_assoc _ _ _
      _ ≤ 2 * ((r + 1 : ℚ) * model m s) := mul_le_mul_of_nonneg_left (near s) (by norm_num)
      _ ≤ 2 * ((r + 1 : ℚ) * model m (u + 1)) := by gcongr
      _ = (r + 1 : ℚ) * (2 * model m (u + 1)) := by ring
      _ ≤ (r + 1 : ℚ) * (3 * model m u) := mul_le_mul_of_nonneg_left (model_step m u) (by positivity)
      _ ≤ (r + 1 : ℚ) * (3 * X) := by gcongr
      _ = 3 * (r + 1 : ℚ) * X := by ring
    exact_mod_cast hbound
  · apply restart (by omega)
    intro k
    rcases le_total (model m (s + k)) (model m (u + 1)) with h | h
    · exact hmin (s + k) ⟨by omega, h⟩
    · exact hsu.trans h
