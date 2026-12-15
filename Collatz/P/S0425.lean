import Collatz.S.S0425
import Collatz.P.S0035
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
A bound on a whole increasing subsequence of the coefficient walk.
The endpoints need not be records. An exact endpoint correction allows
arbitrary positive orbits, with a lower bound X only at the odd steps.
The best uniform coefficient in this form is log 2, by the single step
2 to 1. S0425 follows by using a one-gap chain and discarding the
nonnegative endpoint correction.
-/

namespace Collatz.P.S0425Aux

open Real Finset

noncomputable def level (n i : ℕ) : ℝ := i * log 2 - oddCount T n i * log 3
noncomputable def weight (d : ℕ) : ℝ := (d:ℝ) ^ (-(133/10:ℝ))

private theorem Tpos {x : ℕ} (h : 0 < x) : 0 < T x := by
  unfold T
  split <;> omega

private theorem price (x X : ℕ) (hx : 0 < x) (h : x%2 = 1 → X ≤ x) :
    3 * (X:ℝ) * (log 2 - ((x%2:ℕ):ℝ)*log 3 + log (T x) - log x) ≤ ((x%2:ℕ):ℝ) := by
  have hy := Tpos hx
  have l : log 2 + log (T x) = log (2 * (T x:ℝ)) :=
    (log_mul (by norm_num) (by positivity)).symm
  rcases (show x%2 = 0 ∨ x%2 = 1 by omega) with e|o
  · have u : 2 * (T x:ℝ) = x := by
      exact_mod_cast (show 2 * T x = x by simp [T,e]; omega)
    rw [e, Nat.cast_zero, zero_mul, sub_zero, l, u, sub_self, mul_zero]
  · have u : 2 * (T x:ℝ) = 3 * (x:ℝ) + 1 := by
      exact_mod_cast (show 2 * T x = 3*x+1 by simp [T,o]; omega)
    have eq : log 2 - log 3 + log (T x) - log x =
        log ((3 * (x:ℝ) + 1) / (3*x)) := by
      rw [log_div (by positivity) (by positivity), log_mul (by norm_num) (by positivity)]
      rw [u] at l
      linarith only [l]
    rw [o, Nat.cast_one, one_mul, eq]
    calc
      _ ≤ 3 * (X:ℝ) * ((3 * (x:ℝ) + 1) / (3*x) - 1) :=
        mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by positivity)) (by positivity)
      _ = (X:ℝ) / x := by field_simp; ring
      _ ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast (h o))

private theorem envelope (n X j : ℕ) (hn : 0 < n)
    (floor : ∀ i, i < j → T^[i] n % 2 = 1 → X ≤ T^[i] n) :
    3 * (X:ℝ) * (level n j + log (T^[j] n) - log n) ≤ oddCount T n j := by
  induction j with
  | zero => simp [level,oddCount]
  | succ j ih =>
    have b := ih (fun i hi => floor i (by omega))
    have hp : 0 < T^[j] n := by
      clear floor b ih
      induction j with
      | zero => exact hn
      | succ i hi => rw [Function.iterate_succ_apply']; exact Tpos hi
    have u := price _ _ hp (floor j (by omega))
    unfold level at b ⊢
    rw [oddCount, Function.iterate_succ_apply']
    push_cast
    linarith only [b,u]

private theorem jump (d b : ℕ) (pos : 0 < (d:ℝ)*log 2 - b*log 3) :
    log 2 * weight d ≤ (d:ℝ)*log 2 - b*log 3 := by
  have L : 0 < log 2 := log_pos (by norm_num)
  have hb : b < d := by
    by_contra! h
    have u : (d:ℝ) ≤ b := by exact_mod_cast h
    have v := log_le_log (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≤3)
    linarith only [pos,mul_le_mul_of_nonneg_right u L.le,
      mul_le_mul_of_nonneg_left v (Nat.cast_nonneg b)]
  by_cases one : d = 1
  · have z : b = 0 := by omega
    simp [weight,one,z]
  have H : max |(d:ℤ)| |-(b:ℤ)| = d := by
    rw [abs_neg, abs_of_nonneg (by omega : (0:ℤ) ≤ d),
      abs_of_nonneg (by omega : (0:ℤ) ≤ b), max_eq_left (by omega)]
  have g := Collatz.P.S0035 0 d (-(b:ℤ)) (by rw [H]; omega)
  rw [H, Int.cast_natCast, Int.cast_zero, zero_add, Int.cast_neg, Int.cast_natCast,
    neg_mul, ← sub_eq_add_neg, abs_of_pos pos] at g
  have L1 : log 2 ≤ 1 := by
    linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (mul_le_of_le_one_left (show 0 ≤ weight d by unfold weight; positivity) L1).trans g

private theorem separated (n i j : ℕ) (lt : i < j) (up : level n i < level n j) :
    log 2 * weight (j-i) ≤ level n j - level n i := by
  have mono : Monotone (oddCount T n) := by
    apply monotone_nat_of_le_succ
    intro a
    rw [oddCount]
    omega
  have ident : level n j - level n i =
      ((j-i:ℕ):ℝ) * log 2 - ((oddCount T n j - oddCount T n i:ℕ):ℝ) * log 3 := by
    rw [Nat.cast_sub lt.le, Nat.cast_sub (mono lt.le)]
    unfold level
    ring
  rw [ident]
  exact jump _ _ (by rw [← ident]; exact sub_pos.mpr up)

/-- A uniform bound for the entire sum, with the endpoint retained. -/
def ChainBound (c : ℝ) : Prop :=
  ∀ (n X q : ℕ) (t : ℕ → ℕ), 0 < n →
    (∀ i, i < t q → T^[i] n % 2 = 1 → X ≤ T^[i] n) →
    0 ≤ level n (t 0) →
    (∀ i, i < q → t i < t (i+1) ∧ level n (t i) < level n (t (i+1))) →
    3 * (X:ℝ) * (c * ∑ i ∈ range q, weight (t (i+1) - t i) +
      log (T^[t q] n) - log n) ≤ oddCount T n (t q)

theorem chain : ChainBound (log 2) := by
  intro n X q t hn floor start inc
  have total : log 2 * ∑ i ∈ range q, weight (t (i+1) - t i) ≤ level n (t q) := by
    clear floor
    induction q with
    | zero => simpa using start
    | succ q ih =>
      have b := ih (fun i hi => inc i (by omega))
      obtain ⟨a,u⟩ := inc q (by omega)
      rw [sum_range_succ, mul_add]
      linarith only [b, separated n _ _ a u]
  refine le_trans ?_ (envelope n X (t q) hn floor)
  exact mul_le_mul_of_nonneg_left (by linarith only [total]) (by positivity)

/-- One halving step attains the upper limit for the coefficient. -/
theorem optimal (c : ℝ) (valid : ChainBound c) : c ≤ log 2 := by
  have step : T 2 = 1 := rfl
  have h := valid 2 1 1 id (by decide) (by
    intro i hi
    have z : i = 0 := by change i < 1 at hi; omega
    subst i
    simp) (by simp [level,oddCount]) (by
    intro i hi
    have z : i = 0 := by change i < 1 at hi; omega
    subst i
    norm_num [level,oddCount]
    exact log_pos (by norm_num))
  norm_num [weight,oddCount,step] at h
  linarith only [h]

private theorem increasing (n i j : ℕ)
    (h : 2^i * 3^oddCount T n j < 2^j * 3^oddCount T n i) :
    level n i < level n j := by
  have r : (2:ℝ)^i * 3^oddCount T n j < (2:ℝ)^j * 3^oddCount T n i :=
    by exact_mod_cast h
  have l := log_lt_log (by positivity) r
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_pow, log_pow, log_pow] at l
  unfold level
  linarith only [l]

private theorem count (n j : ℕ) : oddCount T n j ≤ j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => rw [oddCount]; omega

theorem single (m i j : ℕ) (hm : 0 < m) (lt : i < j)
    (stay : ∀ t, m ≤ T^[t] m) (h0 : 0 ≤ level m i) (hij : level m i < level m j) :
    (m:ℝ) * weight (j-i) < j := by
  let f : ℕ → ℕ := fun r => if r=0 then i else j
  have a : f 0 = i := rfl
  have b : f 1 = j := rfl
  have H := chain m m 1 f hm (fun t _ _ => stay t) h0 (by
    intro r hr
    have : r=0 := by omega
    subst r
    exact ⟨lt,hij⟩)
  rw [sum_range_one, b, a] at H
  have endpt := log_le_log (by positivity : (0:ℝ)<m)
    (show (m:ℝ) ≤ T^[j] m by exact_mod_cast (stay j))
  have top : (oddCount T m j:ℝ) ≤ j := by exact_mod_cast count m j
  have gt : 1 < 3 * log 2 := by
    have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1/2)
    rw [log_div (by norm_num) (by norm_num), log_one] at h
    linarith
  have pw : 0 < (m:ℝ) * weight (j-i) := by
    have u : 0 < j-i := by omega
    unfold weight
    positivity
  linarith only [mul_lt_mul_of_pos_right gt pw, H, top,
    mul_le_mul_of_nonneg_left endpt (Nat.cast_nonneg m)]

theorem result : Collatz.S.S0425 := by
  intro m p i j hm _ _ stay lt jp ri rj
  have h0 : 0 ≤ level m i := by
    rcases Nat.eq_zero_or_pos i with h|h
    · simp [level,h,oddCount]
    · have start := increasing m 0 i (ri 0 h)
      simp only [level, Nat.cast_zero, zero_mul, oddCount, sub_zero] at start ⊢
      exact start.le
  have b := single m i j (by omega) lt stay h0 (increasing m i j (rj i lt))
  have d : 1 ≤ ((j-i:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ j-i by omega)
  unfold weight at b
  rw [rpow_neg (by linarith only [d]), ← div_eq_mul_inv,
    div_lt_iff₀ (Real.rpow_pos_of_pos (by linarith only [d]) _)] at b
  have upper : ((j-i:ℕ):ℝ) ^ (133/10:ℝ) ≤ ((j-i:ℕ):ℝ) ^ (15:ℕ) := by
    rw [← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le d (by norm_num)
  have cap : (m:ℝ) < (p:ℝ) * ((j-i:ℕ):ℝ) ^ (15:ℕ) :=
    b.trans_le (mul_le_mul (by exact_mod_cast jp) upper (by positivity) (by positivity))
  exact_mod_cast cap

end Collatz.P.S0425Aux

theorem Collatz.P.S0425 : Collatz.S.S0425 := Collatz.P.S0425Aux.result
