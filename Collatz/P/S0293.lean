import Collatz.S.S0293
import Collatz.P.S0203

/-!
For all odd counts below 10781274 the optimal integral denominator in
the bound 2^k / 3^a ≥ 1 + 1/D is 15502073. The lower bound uses a
unimodular basis, and sharpness only needs the first term of the
series for log ((1+x)/(1-x)). No large powers are evaluated.
-/

namespace Collatz.P.S0293Aux

open Real S0203Aux

theorem gap {a k : ℕ} (ha : a < 10781274) (pos : 3^a < 2^k) :
    301994 * log 2 - 190537 * log 3 ≤ (k:ℝ) * log 2 - a * log 3 := by
  have h := log_lt_log (by positivity : (0:ℝ) < 3^a)
    (show (3:ℝ)^a < 2^k by exact_mod_cast pos)
  rw [log_pow,log_pow] at h
  by_contra! small
  obtain ⟨_,u₂,l₃,_⟩ := logs
  have t := lattice 301994 190537 16785921 10590737 (by decide) (by decide)
    (sub_pos.mpr h) (by norm_num only [Nat.cast_ofNat]; exact small)
    (by norm_num only [Nat.cast_ofNat]; linarith only [u₂,l₃])
  omega

theorem optimal {a k : ℕ} (ha : a < 10781274) (pos : 3^a < 2^k) :
    3^a * 15502074 ≤ 2^k * 15502073 := by
  obtain ⟨l₂,_,_,u₃⟩ := logs
  have h := log_le_sub_one_of_pos (show (0:ℝ) < 2^k / 3^a by positivity)
  rw [log_div (by positivity) (by positivity), log_pow, log_pow] at h
  have q : (15502074:ℝ)/15502073 ≤ 2^k / 3^a := by
    linarith only [gap ha pos,l₂,u₃,h]
  rw [div_le_div_iff₀ (by norm_num) (by positivity),mul_comm 15502074] at q
  exact_mod_cast q

private theorem convert_gaps {a k : ℕ}
    (v : log ((3:ℝ)^a) < log ((2:ℝ)^k))
    (w : log ((2:ℝ)^k / 3^a) < log ((15502073:ℝ)/15502072)) :
    (3:ℕ)^a < 2^k ∧ 2^k * 15502072 < 3^a * 15502073 := by
  have v' := (log_lt_log_iff (by positivity) (by positivity)).mp v
  have w' := (log_lt_log_iff (by positivity) (by positivity)).mp w
  rw [div_lt_div_iff₀ (by positivity) (by norm_num),mul_comm 15502073] at w'
  constructor
  · exact_mod_cast v'
  · exact_mod_cast w'

/-- The left basis vector actually attains the worst logarithmic gap. -/
theorem witness : (3:ℕ)^190537 < 2^301994 ∧
    2^301994 * 15502072 < 3^190537 * 15502073 := by
  obtain ⟨l₂,u₂,l₃,u₃⟩ := logs
  have h := sum_range_le_log_div (x:=1/31004145) (by norm_num) (by norm_num) 1
  norm_num [Finset.sum_range_succ] at h
  have v : log ((3:ℝ)^190537) < log ((2:ℝ)^301994) := by
    rw [log_pow,log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [l₂,u₃]
  have w : log ((2:ℝ)^301994 / 3^190537) < log ((15502073:ℝ)/15502072) := by
    rw [log_div (by positivity) (by positivity),log_pow,log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [u₂,l₃,h]
  exact convert_gaps (a:=190537) (k:=301994) v w

private theorem weaken {x y D E : ℕ} (h : x ≤ y) (b : x*(D+1) ≤ y*D) (le : D ≤ E) :
    x*(E+1) ≤ y*E := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Nat.add_right_comm D r 1, mul_add,mul_add y]
  exact Nat.add_le_add b (Nat.mul_le_mul_right r h)

theorem sharp_iff (D : ℕ) :
    (∀ a k : ℕ, a < 10781274 → 3^a < 2^k → 3^a*(D+1) ≤ 2^k*D) ↔
      15502073 ≤ D := by
  constructor
  · intro bound
    have ex : ∃ a k : ℕ, a < 10781274 ∧ 3^a < 2^k ∧
        2^k * 15502072 < 3^a * 15502073 :=
      ⟨190537,301994,by decide,witness⟩
    obtain ⟨a,k,ha,pos,lt⟩ := ex
    have t := bound a k ha pos
    by_contra! small
    have le : D ≤ 15502072 := Nat.le_of_lt_succ small
    have w := weaken (x:=3^a) (y:=2^k) (D:=D) (E:=15502072)
      (Nat.le_of_lt pos) t le
    exact Nat.not_le_of_lt lt w
  · intro big a k ha pos
    exact weaken pos.le (optimal ha pos) big

end Collatz.P.S0293Aux

theorem Collatz.P.S0293 : Collatz.S.S0293 :=
  (Collatz.P.S0293Aux.sharp_iff 70000000).mpr (by decide)
