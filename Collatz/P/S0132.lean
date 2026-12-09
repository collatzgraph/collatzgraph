import Collatz.S.S0132
import Collatz.Known.Sol1

theorem Collatz.P.S0132 : Collatz.S.S0132 := by
  intro normalized harmonic n hn
  constructor
  · intro hu
    obtain ⟨C, hC⟩ := (normalized n hn).mp hu
    refine ⟨C * 1440, fun N => ?_⟩
    have hh := harmonic n hn hu 0 N (fun t => by rw [pow_zero]; have h := iter_pos hn t; omega)
    simp only [pow_zero, mul_one] at hh
    calc
      _ ≤ ∑ t ∈ Finset.range N, (C : ℝ) * (1 / (T^[t] n : ℝ)) := by
        apply Finset.sum_le_sum
        intro t _
        rw [mul_one_div]
        apply (div_le_div_iff₀ (by positivity) (by exact_mod_cast iter_pos hn t)).mpr
        exact_mod_cast hC t
      _ = (C : ℝ) * ∑ t ∈ Finset.range N, 1 / (T^[t] n : ℝ) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)
  · rintro ⟨C, hC⟩ B
    by_contra! bounded
    obtain ⟨D, hD⟩ := exists_nat_gt C
    have coeff (t : ℕ) : 2 ^ t ≤ D * 3 ^ oddCount T n t := by
      have single := Finset.single_le_sum
        (f := fun k => (2 : ℝ)^k / 3 ^ oddCount T n k)
        (fun k _ => by positivity) (Finset.mem_range_succ_iff.mpr (le_refl t))
      have h := (div_le_iff₀ (by positivity)).mp ((single.trans (hC (t + 1))).trans hD.le)
      exact_mod_cast h
    have hu := (normalized n hn).mpr (show ∃ K : ℕ, ∀ t : ℕ,
        2 ^ t * T^[t] n ≤ K * 3 ^ oddCount T n t from
      ⟨D * B, fun t => by
        simpa only [Nat.mul_right_comm D] using Nat.mul_le_mul (coeff t) (bounded t)⟩)
    obtain ⟨t, ht⟩ := hu B
    exact ht.not_ge (bounded t)
