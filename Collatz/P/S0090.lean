import Collatz.S.S0090
import Collatz.Known.Sol.T003
import Collatz.Known.Sol.T004

namespace Collatz.P.S0090Aux

private noncomputable def coeff (n t : ℕ) : ℝ := (2 : ℝ) ^ t / 3 ^ oddCount T n t
private noncomputable def z (n t : ℕ) : ℝ := coeff n t * (T^[t] n : ℕ)

private theorem coeff_pos (n t : ℕ) : 0 < coeff n t := by unfold coeff; positivity

private theorem window (n i j : ℕ) :
    z n (i + j) * 3 ^ oddCount T (T^[i] n) j =
      coeff n i * (2 ^ j * (T^[j] (T^[i] n) : ℕ)) := by
  have iter : T^[i + j] n = T^[j] (T^[i] n) := by rw [Nat.add_comm, Function.iterate_add_apply]
  simp only [z, coeff, Loop.oddCount_add, pow_add, iter]
  field_simp

private theorem increasing (n : ℕ) : Monotone (z n) := by
  intro i k hik
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hik
  have lin : 3 ^ oddCount T (T^[i] n) j * T^[i] n ≤ 2 ^ j * T^[j] (T^[i] n) := by
    rw [Loop.T003_affine]
    exact Nat.le_add_right _ _
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (3 : ℝ) ^ oddCount T (T^[i] n) j)
  rw [window, z]
  calc
    _ = coeff n i * (3 ^ oddCount T (T^[i] n) j * (T^[i] n : ℕ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast lin) (coeff_pos n i).le

-- A positive bounded increasing sequence gets arbitrarily close, in ratio, to its supremum.
private theorem tail_bound {f : ℕ → ℝ} (hm : Monotone f) (hpos : 0 < f 0)
    (hb : BddAbove (Set.range f)) (r : ℕ) :
    ∃ i₀, ∀ i j : ℕ, i₀ ≤ i → (r : ℝ) * f (i + j) ≤ (r + 1 : ℝ) * f i := by
  let L := sSup (Set.range f)
  have upper (t : ℕ) : f t ≤ L := le_csSup hb ⟨t, rfl⟩
  have hL : 0 < L := hpos.trans_le (upper 0)
  have den : 0 < (r + 1 : ℝ) := by positivity
  have hcut : (r : ℝ) * L / (r + 1) < L := (div_lt_iff₀ den).2 (by nlinarith)
  obtain ⟨_, ⟨i₀, rfl⟩, hi₀⟩ := exists_lt_of_lt_csSup (Set.range_nonempty f) hcut
  have near := (div_lt_iff₀ den).1 hi₀
  refine ⟨i₀, fun i j hi => ?_⟩
  calc
    _ ≤ (r : ℝ) * L := mul_le_mul_of_nonneg_left (upper _) (by positivity)
    _ ≤ (r + 1 : ℝ) * f i₀ := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left (hm hi) den.le

end Collatz.P.S0090Aux

open Collatz.P.S0090Aux in
theorem Collatz.P.S0090 : Collatz.S.S0090 := by
  intro hb n hn hu r _
  obtain ⟨C, hC⟩ := (hb n hn).mp hu
  have bounded : BddAbove (Set.range (z n)) := by
    refine ⟨(C : ℝ), ?_⟩
    rintro _ ⟨t, rfl⟩
    rw [z, coeff, div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity)).2
    exact_mod_cast hC t
  have pos : 0 < z n 0 := by simpa [z, coeff, oddCount] using hn
  obtain ⟨i₀, ht⟩ := tail_bound (increasing n) pos bounded r
  refine ⟨i₀, ?_⟩
  intro i j hi hrise
  let q := oddCount T (T^[i] n) j
  have hr : (T^[i] n : ℝ) ≤ (T^[j] (T^[i] n) : ℝ) := by exact_mod_cast hrise
  have hwin : z n i * 2 ^ j ≤ z n (i + j) * 3 ^ q := by
    rw [show q = oddCount T (T^[i] n) j from rfl, window]
    calc
      _ = coeff n i * (2 ^ j * (T^[i] n : ℕ)) := by unfold z; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr (by positivity))
        (coeff_pos n i).le
  have hscaled : ((r : ℝ) * 2 ^ j) * z n i ≤ ((r + 1 : ℝ) * 3 ^ q) * z n i := calc
    _ = r * (z n i * 2 ^ j) := by ring
    _ ≤ r * (z n (i + j) * 3 ^ q) := mul_le_mul_of_nonneg_left hwin (by positivity)
    _ = (r * z n (i + j)) * 3 ^ q := by ring
    _ ≤ ((r + 1) * z n i) * 3 ^ q := mul_le_mul_of_nonneg_right (ht i j hi) (by positivity)
    _ = _ := by ring
  have hiPos : 0 < z n i := pos.trans_le (increasing n (Nat.zero_le i))
  exact_mod_cast le_of_mul_le_mul_right hscaled hiPos
