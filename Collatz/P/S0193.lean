import Collatz.S.S0193
import Collatz.P.S0190
import Collatz.Known.Sol.T004

namespace Collatz.P.S0193Aux

open Collatz.Loop

private noncomputable def model (n t : ℕ) : ℝ :=
  (3 : ℝ) ^ oddCount T n t * n / (2 : ℝ) ^ t

private theorem model_le (n t : ℕ) : model n t ≤ T^[t] n := by
  have h : 3 ^ oddCount T n t * n ≤ 2 ^ t * T^[t] n := by
    rw [T003_affine]
    exact Nat.le_add_right _ _
  rw [model, div_le_iff₀ (by positivity), mul_comm (T^[t] n : ℝ)]
  exact_mod_cast h

private theorem unbounded {n : ℕ} (div : ∀ B : ℕ, ∃ j, B < T^[j] n) :
    ¬ BoundedOrbit n := by
  rintro ⟨B, bounded⟩
  obtain ⟨j, hj⟩ := div B
  exact hj.not_ge (bounded j)

/-- Uniform estimate from a floor on the orbit, without assuming that the starting
point minimizes either the orbit or its linear model. -/
theorem shadow {r n : ℕ} (hr : 0 < r) (hn : 0 < n)
    (div : ∀ B : ℕ, ∃ j, B < T^[j] n)
    (floor : ∀ j, 32 * 960 ^ 54 * r ^ 54 ≤ T^[j] n) :
    ∃ s : ℕ, (∀ k, 2 ^ k ≤ 3 ^ oddCount T (T^[s] n) k) ∧
      ∀ j, r * T^[s] n ≤ (r + 1) * T^[j] n := by
  obtain ⟨M, hM, small⟩ := S0190Aux.shells hr (by positivity) le_rfl
  have near (t : ℕ) : (r : ℝ) * T^[t] n ≤ (r + 1 : ℝ) * model n t := by
    let S := ∑ j ∈ Finset.range t, (1 : ℝ) / (T^[j] n : ℝ)
    have hS : S ≤ 1440 * (15 / 16 : ℝ) ^ M :=
      Collatz.P.S0131 n hn div M t fun j => hM.trans (floor j)
    have bound : ((r : ℝ) + 1) * S ≤ 3 :=
      (mul_le_mul_of_nonneg_left hS (by positivity : 0 ≤ (r : ℝ) + 1)).trans (by linarith)
    rw [model, ← mul_div_assoc, le_div_iff₀ (by positivity), mul_assoc,
      mul_comm (T^[t] n : ℝ)]
    calc
      _ ≤ (((r : ℝ) + 1) * (1 - S / 3)) * (2 ^ t * (T^[t] n : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ((r : ℝ) + 1) * ((1 - S / 3) * (2 ^ t * (T^[t] n : ℝ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (S0190Aux.discounted hn t) (by positivity)
  -- Only finitely many model values can lie below the initial one.
  obtain ⟨B, hB⟩ := exists_nat_gt ((r + 1 : ℝ) * model n 0)
  obtain ⟨N, hN⟩ := eventually_ge n (unbounded div) B
  have finite : {j : ℕ | model n j ≤ model n 0}.Finite := by
    apply (Set.finite_Iio N).subset
    intro j hj
    change model n j ≤ model n 0 at hj
    have hlt : (T^[j] n : ℝ) < B := calc
      _ ≤ (r : ℝ) * T^[j] n := by exact_mod_cast Nat.le_mul_of_pos_left _ hr
      _ ≤ _ := near j
      _ ≤ (r + 1 : ℝ) * model n 0 := by gcongr
      _ < _ := hB
    exact lt_of_not_ge fun h => hlt.not_ge (by exact_mod_cast hN j h)
  obtain ⟨s, hs, hmin⟩ := Set.exists_min_image _ (model n) finite
    ⟨0, show model n 0 ≤ model n 0 from le_rfl⟩
  have least (j : ℕ) : model n s ≤ model n j := by
    rcases le_total (model n j) (model n 0) with h | h
    · exact hmin j h
    · exact le_trans hs h
  refine ⟨s, ?_, ?_⟩
  · intro k
    have pos : 0 < model n s := by unfold model; positivity
    have split : model n (s + k) =
        model n s * ((3 : ℝ) ^ oddCount T (T^[s] n) k / 2 ^ k) := by
      simp only [model, oddCount_add, pow_add]
      ring
    have h := least (s + k)
    rw [split, le_mul_iff_one_le_right pos, one_le_div (by positivity)] at h
    exact_mod_cast h
  · intro j
    have h := (near s).trans (mul_le_mul_of_nonneg_left ((least j).trans (model_le n j))
      (by positivity : 0 ≤ (r : ℝ) + 1))
    exact_mod_cast h

end Collatz.P.S0193Aux

open Collatz Collatz.Loop Collatz.P.S0193Aux in
theorem Collatz.P.S0193 : Collatz.S.S0193 := by
  intro n hn div r hr
  have hu := unbounded div
  obtain ⟨t0, ht0⟩ := eventually_ge n hu (32 * 960 ^ 54 * r ^ 54)
  refine ⟨t0, fun t ht => ?_⟩
  have tail : ∀ B : ℕ, ∃ j, B < T^[j] (T^[t] n) := by
    intro B
    obtain ⟨j, hj⟩ := eventually_ge n hu (B + 1)
    exact ⟨j, by rw [← Function.iterate_add_apply]; exact hj _ (by omega)⟩
  have floor : ∀ j, 32 * 960 ^ 54 * r ^ 54 ≤ T^[j] (T^[t] n) := by
    intro j
    rw [← Function.iterate_add_apply]
    exact ht0 _ (by omega)
  obtain ⟨s, heavy, close⟩ := shadow hr (iter_pos hn t) tail floor
  refine ⟨s + t, by omega, ?_, ?_⟩
  · rw [Function.iterate_add_apply]
    exact heavy
  · intro j hj
    have h := close (j - t)
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, Nat.sub_add_cancel hj] at h
    exact h
