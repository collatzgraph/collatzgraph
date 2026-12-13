import Collatz.S.S0254
import Collatz.P.S0224

/-!
# A polynomial cutoff independent of the length of a rising segment

Choose the minimum among the inputs. An even minimum would decrease
at the next step, including when this is the very last step.
The endpoint inequality forces a reciprocal contribution at least
3/(r+1). The assumed segment estimate pays for it only at a bounded
scale, since (15/16)^54 < 1/32.
-/

namespace Collatz.P.S0254Aux

open Collatz Collatz.P.S0224Aux Finset Real

theorem cost {x j r : ℕ} (hx : 0 < x) (hr : 0 < r) (up : x ≤ T^[j] x)
    (gap : (r+1) * 3^oddCount T x j < r * 2^j) :
    3/((r:ℝ)+1) < H x j := by
  have e : ((r:ℝ)+1) * 3^oddCount T x j < r * 2^j := by exact_mod_cast gap
  have u := log_lt_log (by positivity) e
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow] at u
  have v := log_le_sub_one_of_pos (show (0:ℝ) < r / ((r:ℝ)+1) by positivity)
  rw [log_div (by positivity) (by positivity),
    show (r:ℝ)/(r+1)-1 = -(3/(r+1))/3 by field_simp; ring] at v
  have b : log x ≤ log (T^[j] x) :=
    log_le_log (by positivity) (by exact_mod_cast up)
  linarith only [log_residue hx j, u, v, b]

theorem threshold {r m : ℕ} (h : 3/((r:ℝ)+1) < 1440 * (15/16:ℝ)^m) :
    32^m < (480*(r+1))^54 := by
  have d : 1 < (480*((r:ℝ)+1))*(15/16:ℝ)^m := by
    linarith only [(div_lt_iff₀ (show (0:ℝ) < r+1 by positivity)).mp h]
  have a : (1:ℝ) < ((480*((r:ℝ)+1))*(15/16:ℝ)^m)^54 :=
    one_lt_pow₀ d (by decide)
  rw [mul_pow, ← pow_mul, Nat.mul_comm m 54, pow_mul] at a
  have b := pow_le_pow_left₀ (show (0:ℝ) ≤ (15/16:ℝ)^54 by positivity)
    (show (15/16:ℝ)^54 ≤ (32:ℝ)⁻¹ by norm_num) m
  have c := a.trans_le (mul_le_mul_of_nonneg_left b (by positivity))
  rw [inv_pow,← div_eq_mul_inv,one_lt_div (by positivity)] at c
  exact_mod_cast c

/-- The minimum is attained at an odd input. Distinctness of the
endpoint from the inputs is unnecessary. -/
theorem dip (harmonic : Collatz.S.S0223) {x j r : ℕ} (hr : 0 < r)
    (hx : 0 < x) (simple : Simple x j) (up : x ≤ T^[j] x)
    (gap : (r+1)*3^oddCount T x j < r*2^j) :
    ∃ i, i < j ∧ T^[i] x % 2 = 1 ∧ T^[i] x < 32*(480*(r+1))^54 ∧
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
  let m := Nat.log 32 (T^[i] x)
  have a : 32^m ≤ T^[i] x := Nat.pow_log_le_self _ pos.ne'
  have c := harmonic x m j simple (fun t ht => a.trans (low t ht.le))
  have f : H x j ≤ 1440*(15/16:ℝ)^m := by
    refine le_trans ?_ c
    unfold H mass odds
    apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    intros
    positivity
  have g := threshold ((cost hx hr up gap).trans_le f)
  have e : T^[i] x < 32^(m+1) := Nat.lt_pow_succ_log_self (by decide) _
  rw [pow_succ'] at e
  exact e.trans (Nat.mul_lt_mul_of_pos_left g (by decide))

end Collatz.P.S0254Aux

open Collatz in
theorem Collatz.P.S0254 : Collatz.S.S0254 := by
  intro harmonic r hr
  refine ⟨32*(480*(r+1))^54, ?_⟩
  intro x j simple up gap
  have hx : 0 < x := by
    by_contra! z
    have x0 : x = 0 := by omega
    by_cases hj : j = 0
    · simp [hj,oddCount] at gap
    · exact simple 0 1 (by decide) (by omega) (by simp [x0,T])
  obtain ⟨i,hi,ho,hl,_⟩ :=
    S0254Aux.dip harmonic hr hx (fun i t a b => simple i t a b.le) up gap
  exact ⟨i,hi,ho,hl⟩
