import Collatz.S.S0296
import Collatz.P.S0220

/-! The logarithmic discrepancy of a cycle is exactly a signed sum
over direction changes. At a valley v add log ((v+1)/v). At a peak
w subtract log ((w+1)/w). Prefixes have two boundary terms. -/

namespace Collatz.P.S0296Aux

open Collatz Collatz.Loop Real Finset S0220Aux

noncomputable def jump (x : ℕ) : ℝ := log ((x:ℝ)+1) - log x
noncomputable def height (x : ℕ) : ℝ := log ((x:ℝ) + ↑(x%2))

def valleys (n k : ℕ) : Finset ℕ :=
  (range k).filter (fun i => T^[i] n%2=0 ∧ T^[i+1] n%2=1)

def peaks (n k : ℕ) : Finset ℕ :=
  (range k).filter (fun i => T^[i] n%2=1 ∧ T^[i+1] n%2=0)

theorem jump_bounds {x : ℕ} (hx : 0 < x) :
    0 < jump x ∧ jump x ≤ 1/(x:ℝ) := by
  have p : 0 < (x:ℝ) := Nat.cast_pos.mpr hx
  refine ⟨sub_pos.mpr (log_lt_log p (by linarith)),?_⟩
  unfold jump
  rw [← log_div (by positivity) p.ne']
  apply (log_le_sub_one_of_pos (by positivity)).trans
  rw [add_div,div_self p.ne']
  linarith

private theorem change_height {x : ℕ} (hx : 0 < x) :
    log 2 - ↑(x%2) * log 3 + height (T x) - height x =
    (if x%2=0 ∧ T x%2=1 then jump (T x) else 0) -
    (if x%2=1 ∧ T x%2=0 then jump (T x) else 0) := by
  rcases Nat.mod_two_eq_zero_or_one x with a | a
  · have eq : 2*T x = x := by simp [T,a]; omega
    have et : (x:ℝ) = 2*T x := by exact_mod_cast eq.symm
    have ex : 0 < (T x:ℝ) := Nat.cast_pos.mpr (by omega)
    have h : log (x:ℝ) = log 2 + log (T x) := by
      rw [et,log_mul (by norm_num) ex.ne']
    rcases Nat.mod_two_eq_zero_or_one (T x) with b | b <;>
      simp [height,jump,a,b] <;> linarith only [h]
  · have eq : 2*(T x+1) = 3*(x+1) := by simp [T,a]; omega
    have et : (2:ℝ)*(T x+1:ℝ) = 3*(x+1:ℝ) := by exact_mod_cast eq
    have h : log 2 + log (T x+1:ℝ) = log 3 + log (x+1:ℝ) := by
      rw [← log_mul (by norm_num) (by positivity),← log_mul (by norm_num) (by positivity),et]
    rcases Nat.mod_two_eq_zero_or_one (T x) with b | b <;>
      simp [height,jump,a,b] <;> linarith only [h]

/-- Exact finite-interval identity, with no periodicity assumption. -/
theorem path_identity (n k : ℕ) (pos : ∀ i, i < k → 0 < T^[i] n) :
    (k:ℝ)*log 2 - oddCount T n k*log 3 + height (T^[k] n) - height n =
      (∑ i ∈ valleys n k, jump (T^[i+1] n)) - ∑ i ∈ peaks n k, jump (T^[i+1] n) := by
  unfold valleys peaks
  simp only [sum_filter]
  induction k with
  | zero => simp [oddCount]
  | succ k ih =>
    have prev := ih (fun i hi => pos i (by omega))
    have step := change_height (pos k (by omega))
    rw [← Function.iterate_succ_apply' T k n] at step
    rw [sum_range_succ,sum_range_succ,oddCount]
    push_cast
    linarith only [prev,step]

theorem cycle (n p : ℕ) (pos : 0 < n) (cy : T^[p] n = n)
    (low : ∀ j, n ≤ T^[j] n) :
    (p:ℝ)*log 2 - oddCount T n p*log 3 ≤ (turns n p:ℝ)/n := by
  have eq := path_identity n p (fun i _ => pos.trans_le (low i))
  rw [cy,add_sub_cancel_right] at eq
  have free : 0 ≤ ∑ i ∈ peaks n p, jump (T^[i+1] n) :=
    sum_nonneg (fun i _ => (jump_bounds (pos.trans_le (low (i+1)))).1.le)
  rw [eq]
  apply (sub_le_self _ free).trans
  calc
    _ ≤ ∑ _i ∈ valleys n p, 1/(n:ℝ) := by
      apply sum_le_sum
      intro i _
      exact (jump_bounds (pos.trans_le (low (i+1)))).2.trans
        (div_le_div_of_nonneg_left (by norm_num) (by positivity) (Nat.cast_le.mpr (low _)))
    _ = _ := by rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]; rfl

end Collatz.P.S0296Aux

open Collatz Collatz.Loop Real Collatz.P.S0220Aux Collatz.P.S0296Aux in
theorem Collatz.P.S0296 : Collatz.S.S0296 := by
  intro vu aff x p hx hp cy
  obtain ⟨n,hn,loop,low,od,sw,_⟩ := rotate hx hp cy
  have pn : 0 < n := by omega
  have big : 1500000000 < n := by
    by_contra! small
    obtain ⟨j,hj⟩ := vu n pn small
    have := low j
    omega
  have a := ((aff.2 n p pn hp).mp loop).1
  have gap := log_lt_log (by positivity : (0:ℝ)<3^oddCount T n p)
    (show (3:ℝ)^oddCount T n p < 2^p by exact_mod_cast a)
  rw [log_pow,log_pow] at gap
  change _ ∧ _ < (turns x p:ℝ) / 1500000000
  rw [← od,← sw]
  have up := cycle n p pn loop low
  have active : 0 < (turns n p:ℝ) := by
    by_contra! le
    exact (not_le_of_gt ((sub_pos.mpr gap).trans_le up))
      (div_nonpos_of_nonpos_of_nonneg le (by positivity))
  exact ⟨sub_pos.mpr gap,up.trans_lt (div_lt_div_of_pos_left active
    (by norm_num) (by exact_mod_cast big))⟩
