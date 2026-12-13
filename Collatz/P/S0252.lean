import Collatz.S.S0252
import Collatz.P.S0223
import Collatz.P.S0224

/-!
# A degree-twenty bound for the minimum

For a positive simple segment, put D = 2^j T^j x, L = 3^a x.
If the fraction (D-L)/D is at least q/s and the inputs are all
at least y, then y q^20 < (30 s)^20. This estimate does not require
a rising segment. In the rising case the smallest input is odd,
and the coefficient gap in the question gives q = 1, s = r+1.
-/

namespace Collatz.P.S0252Aux

open Collatz Collatz.P.S0224Aux Finset Real

theorem correction {x j q s : ℕ} (hx : 0 < x)
    (gap : q*(2^j*T^[j] x) + s*(3^oddCount T x j*x) ≤ s*(2^j*T^[j] x)) :
    3*(q:ℝ) ≤ s*H x j := by
  let D := (2:ℝ)^j * (T^[j] x:ℝ)
  let L := (3:ℝ)^oddCount T x j * (x:ℝ)
  have a : (0:ℝ) < T^[j] x := by exact_mod_cast iter_pos hx j
  have d : 0 < D := by unfold D; positivity
  have l : 0 < L := by unfold L; positivity
  have eq : log D ≤ log L + H x j/3 := by
    unfold D L
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_pow,log_pow]
    exact log_residue hx j
  have g := log_le_sub_one_of_pos (div_pos l d)
  rw [log_div l.ne' d.ne',div_sub_one d.ne',le_div_iff₀ d] at g
  have b : 3*(D-L) ≤ H x j * D := by
    linarith only [mul_le_mul_of_nonneg_right eq d.le,g]
  have c : (q:ℝ)*D + s*L ≤ s*D := by unfold D L; exact_mod_cast gap
  apply le_of_mul_le_mul_right _ d
  linarith only [c,mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α:=ℝ) s)]

open S0223Aux in
theorem relative {x j q s y : ℕ} (hx : 0 < x) (hs : 0 < s) (hy : 0 < y)
    (simple : Simple x j) (low : ∀ i, i < j → y ≤ T^[i] x)
    (gap : q*(2^j*T^[j] x) + s*(3^oddCount T x j*x) ≤ s*(2^j*T^[j] x)) :
    y*q^20 < (30*s)^20 := by
  let m := Nat.log 2 y
  have a : 2^m ≤ y := Nat.pow_log_le_self _ hy.ne'
  have c := S0223Aux.harmonic simple m (fun i hi => a.trans (low i hi))
  have f : H x j ≤ 86*b^m := by
    refine le_trans ?_ c
    unfold H mass odds
    apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    intros
    positivity
  have g : (q:ℝ) ≤ (86/3*s:ℝ)*b^m := by
    linarith only [correction hx gap,mul_le_mul_of_nonneg_left f (Nat.cast_nonneg (α:=ℝ) s)]
  have b20 : b^20 ≤ (2:ℝ)⁻¹ := by norm_num [b,A]
  have h := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) q) g 20
  rw [mul_pow,← pow_mul,Nat.mul_comm m 20,pow_mul] at h
  have w := h.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by unfold b A; positivity) b20 m) (by positivity))
  rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity)] at w
  have t : (y:ℝ) ≤ 2^m*2 := by
    have t : y < 2^(m+1) := Nat.lt_pow_succ_log_self (by decide) _
    rw [pow_succ] at t
    exact_mod_cast t.le
  suffices (y:ℝ)*(q:ℝ)^20 < (30*s:ℝ)^20 by exact_mod_cast this
  calc
    _ ≤ (2^m*2)*(q:ℝ)^20 := mul_le_mul_of_nonneg_right t (by positivity)
    _ = (q:ℝ)^20 * 2^m * 2 := by ring
    _ ≤ (86/3*s:ℝ)^20 * 2 := mul_le_mul_of_nonneg_right w (by norm_num)
    _ < (30*s:ℝ)^20 := by
      rw [mul_pow,mul_pow,mul_right_comm]
      exact mul_lt_mul_of_pos_right (by norm_num) (by positivity)

/-- A non-strict bound on the linear coefficient suffices. -/
theorem dip {x j r : ℕ} (hx : 0 < x) (simple : Simple x j) (up : x ≤ T^[j] x)
    (gap : (r+1)*3^oddCount T x j ≤ r*2^j) :
    ∃ i, i < j ∧ T^[i] x % 2 = 1 ∧ T^[i] x < (30*(r+1))^20 ∧
      ∀ t, t ≤ j → T^[i] x ≤ T^[t] x := by
  have hj : 0 < j := by
    by_contra! h
    have : j = 0 := by omega
    simp [this,oddCount] at gap
  obtain ⟨i, hi, lo⟩ := exists_min_image (range j) (fun t => T^[t] x)
    ⟨0, mem_range.mpr hj⟩
  replace hi := mem_range.mp hi
  have low : ∀ t, t ≤ j → T^[i] x ≤ T^[t] x := by
    intro t ht
    rcases ht.eq_or_lt with rfl | h
    · exact (lo 0 (mem_range.mpr hj)).trans up
    · exact lo t (mem_range.mpr h)
  have pos := iter_pos hx i
  have odd : T^[i] x % 2 = 1 := by
    have b := low (i+1) hi
    rw [Function.iterate_succ_apply',T] at b
    split at b <;> omega
  refine ⟨i,hi,odd,?_,low⟩
  have e : (r+1)*(3^oddCount T x j*x) ≤ r*(2^j*T^[j] x) := by
    rw [← mul_assoc, ← mul_assoc]
    exact Nat.mul_le_mul gap up
  have u : 1*(2^j*T^[j] x) + (r+1)*(3^oddCount T x j*x) ≤
      (r+1)*(2^j*T^[j] x) := by rw [Nat.add_mul r 1 (2^j*T^[j] x)]; omega
  simpa using relative hx (Nat.succ_pos r) pos simple (fun t ht => low t ht.le) u

end Collatz.P.S0252Aux

open Collatz in
theorem Collatz.P.S0252 : Collatz.S.S0252 := by
  intro r _
  refine ⟨(30*(r+1))^20, ?_⟩
  intro x j simple up gap
  have hx : 0 < x := by
    by_contra! z
    have x0 : x = 0 := by omega
    by_cases hj : j = 0
    · simp [hj,oddCount] at gap
    · exact simple 0 1 (by decide) (by omega) (by simp [x0,T])
  obtain ⟨i,hi,ho,hl,_⟩ :=
    S0252Aux.dip hx (fun i t a b => simple i t a b.le) up gap.le
  exact ⟨i,hi,ho,hl⟩
