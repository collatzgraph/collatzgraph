import Collatz.S.S0194
import Collatz.P.S0193

namespace Collatz.P.S0194Aux

/-- The uniform approximation holds with exponent 54. -/
theorem near {r ρ : ℕ} (hr : 0 < r) (large : 32 * 960 ^ 54 * r ^ 54 ≤ ρ)
    (div : ∀ B : ℕ, ∃ j, B < T^[j] ρ) (least : ∀ j, ρ ≤ T^[j] ρ) :
    ∃ s : ℕ, r * T^[s] ρ ≤ (r + 1) * ρ ∧
      ∀ k : ℕ, 2 ^ k ≤ 3 ^ oddCount T (T^[s] ρ) k := by
  have pos : 0 < ρ := lt_of_lt_of_le (by positivity) large
  obtain ⟨s, heavy, close⟩ :=
    S0193Aux.shadow hr pos div (fun j => large.trans (least j))
  exact ⟨s, close 0, heavy⟩

end Collatz.P.S0194Aux

theorem Collatz.P.S0194 : Collatz.S.S0194 := by
  refine ⟨32 * 960 ^ 54, ?_⟩
  intro r hr ρ _ large
  exact Collatz.P.S0194Aux.near hr
    ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hr (by decide : 54 ≤ 60))).trans large)
