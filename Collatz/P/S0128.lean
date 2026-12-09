import Collatz.S.S0128
import Collatz.P.S0125

namespace Collatz.P.S0128Aux

open Polynomial Collatz.D.CarryLessGeneral Collatz.D.CarryLessFamily Collatz.P.S0125Aux

theorem CLG_five : CLG 5 = CL5 := by
  funext n
  simp [CLG, CL5, clMulG, clMulAux, show 4 * n = 2 * (2 * n) by ring]

private theorem double_iter (n i : ℕ) :
    CL5^[2 * i] (doubleState 5 n) = doubleState 5 (CL5^[i] n) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.mul_succ, Nat.add_comm, Function.iterate_add_apply, ih, Function.iterate_succ_apply' CL5 i n]
    simpa only [CLG_five, doubleState] using Collatz.P.S0125 5 (CL5^[i] n) (by decide)

private theorem double_bits (n i : ℕ) :
    CL5^[i] (doubleState 5 n) % 2 = CL5^[i / 2] n % 2 := by
  rcases Nat.mod_two_eq_zero_or_one i with hi | hi
  · rw [show i = 2 * (i / 2) by omega, double_iter, double_parity (by decide : 5 % 2 = 1)]
    simp
  · conv_lhs => rw [show i = 2 * (i / 2) + 1 by omega, Function.iterate_succ_apply', double_iter]
    rcases Nat.mod_two_eq_zero_or_one (CL5^[i/2] n) with he | ho
    · simpa only [CLG_five, he] using (double_even_steps (by decide : 5 % 2 = 1) he).1
    · simpa only [CLG_five, ho] using (double_odd_steps (by decide : 5 % 2 = 1) ho).1

private def seed : ℕ → ℕ
  | 0 => 1
  | k + 1 => doubleState 5 (seed k)

private theorem cycle (k : ℕ) : CL5^[2 * 2^k] (seed k) = seed k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ', seed, double_iter, ih]

private theorem bits (k i : ℕ) (hi : i < 2 * 2 ^ k) :
    CL5^[i] (seed k) % 2 = if i < 2^k then 1 else 0 := by
  induction k generalizing i with
  | zero => simp only [pow_zero, Nat.mul_one] at hi; interval_cases i <;> decide
  | succ k ih =>
    rw [seed, double_bits, ih (i / 2) (by rw [pow_succ'] at hi; omega), pow_succ']
    split <;> split <;> omega

theorem degree_bound (n : ℕ) : (poly n).natDegree ≤ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · simp [hn]
    have h : (poly (n / 2)).natDegree ≤ n / 2 := ih _ (by omega)
    rw [S0125Aux.expand]
    exact (natDegree_add_le ..).trans (max_le (by simp)
      (natDegree_mul_le.trans (by simp only [natDegree_X]; omega)))

theorem poly_five : poly 5 = 1 + X^2 := by
  rw [S0125Aux.expand, show 5 / 2 = 2 by decide, poly_two]
  have h : ((5 : ℕ) : ZMod 2) = 1 := by decide
  rw [h, map_one, pow_two]

private theorem growth (k : ℕ) : k ≤ (poly (seed k)).natDegree := by
  induction k with
  | zero => omega
  | succ k ih =>
    have hbit := bits k 0 (by positivity)
    have hodd : seed k % 2 = 1 := by simpa using hbit
    have hn : poly (seed k) ≠ 0 := by
      intro e
      have := congrArg (fun p : R => p.coeff 0) e
      simp [coeff_zero, bit_one hodd] at this
    have deg : (poly 5 + X).natDegree = 2 := by rw [poly_five]; compute_degree!
    have nonzero : poly 5 + X ≠ 0 := by intro e; rw [e] at deg; simp at deg
    rw [seed, poly_doubleState, natDegree_mul nonzero (pow_ne_zero _ hn), natDegree_pow, deg]
    omega

end Collatz.P.S0128Aux

open Collatz.D.CarryLessFamily Collatz.P.S0128Aux in
theorem Collatz.P.S0128 : Collatz.S.S0128 := by
  intro B
  let k := B + 1
  let L := 2 ^ k
  let x := seed k
  have hL : 0 < L := by positivity
  have hcy : CL5^[2 * L] x = x := cycle k
  have hx : x % 2 = 1 := by
    have h := bits k 0 (by positivity)
    simpa [x] using h
  refine ⟨x, 2 * L, (Nat.lt_succ_self B).trans_le ((growth k).trans (degree_bound _)),
    by positivity, hcy, ?_⟩
  suffices eq : ((Finset.range (2 * L)).filter
      (fun i => CL5^[i] x % 2 = 0 ∧ CL5^[i + 1] x % 2 = 1)) = {2 * L - 1} by rw [eq, Finset.card_singleton]
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
  constructor
  · rintro ⟨hi, he, ho⟩
    by_contra ne
    have b₀ := bits k i hi
    have b₁ := bits k (i+1) (by change i+1 < 2*L; omega)
    change CL5^[i] x % 2 = if i < L then 1 else 0 at b₀
    change CL5^[i+1] x % 2 = if i+1 < L then 1 else 0 at b₁
    split at b₀ <;> split at b₁ <;> omega
  · rintro rfl
    have hi : 2 * L - 1 < 2 * L := by omega
    have e := bits k _ hi
    change CL5^[_] x % 2 = if 2 * L - 1 < L then 1 else 0 at e
    rw [ite_eq_right (by omega)] at e
    exact ⟨hi, e, by rw [show 2 * L - 1 + 1 = 2 * L by omega, hcy, hx]⟩
