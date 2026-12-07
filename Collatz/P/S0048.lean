import Collatz.S.S0048
import Collatz.Known.Sol1
import Collatz.Known.Sol.T003
import Collatz.Known.Sol.T004
import Collatz.Known.Sol.T006
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Collatz.P.S0048Aux

open Collatz BigOperators

private theorem correction_bound (x : ℕ) (k : ℕ) : Loop.corr x k + 2 ^ k ≤ 3 ^ k := by
  induction k with
  | zero => simp [Loop.corr]
  | succ k ih =>
      rw [pow_succ, pow_succ]
      simp only [Loop.corr]
      split <;> omega

private theorem low_odd_endpoint {x m : ℕ} (hx : x < 32 ^ m)
    (ha : oddCount T x (5 * m) ≤ 3 * m) : T^[5 * m] x < 2 * 27 ^ m := by
  have h₂ : (2 : ℕ) ^ (5 * m) = 32 ^ m := by rw [pow_mul]; norm_num
  have h₃ : (3 : ℕ) ^ (3 * m) = 27 ^ m := by rw [pow_mul]; norm_num
  have hmain := Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) ha
  rw [h₃] at hmain
  have herr : Loop.corr x (5 * m) ≤ 32 ^ m * 27 ^ m := calc
    _ ≤ 3 ^ (5 * m) := by have := correction_bound x (5 * m); omega
    _ = 243 ^ m := by rw [pow_mul]; norm_num
    _ ≤ (32 * 27) ^ m := Nat.pow_le_pow_left (by decide) _
    _ = _ := by rw [mul_pow]
  have hscaled : 32 ^ m * T^[5 * m] x < 32 ^ m * (2 * 27 ^ m) := calc
    _ = 3 ^ oddCount T x (5 * m) * x + Loop.corr x (5 * m) := by
      rw [← h₂, Loop.T003_affine]
    _ ≤ 27 ^ m * x + Loop.corr x (5 * m) := by gcongr
    _ < 27 ^ m * 32 ^ m + 32 ^ m * 27 ^ m :=
      add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hx (by positivity)) herr
    _ = _ := by ring
  exact Nat.lt_of_mul_lt_mul_left hscaled

private theorem high_odd_count (s : Finset ℕ) (m : ℕ)
    (h : ∀ x ∈ s, x < 32 ^ m ∧ 3 * m < oddCount T x (5 * m)) :
    (s.card : ℝ) ≤ 30 ^ m := by
  have hsub : s ⊆ Finset.range (2 ^ (5 * m)) := by
    intro x hx
    rw [Finset.mem_range, pow_mul, show (2 : ℕ) ^ 5 = 32 by decide]
    exact (h x hx).1
  have hscaled : (s.card : ℝ) * (3 / 2) ^ (3 * m) ≤ 30 ^ m * (3 / 2) ^ (3 * m) := calc
    _ = ∑ x ∈ s, (3 / 2 : ℝ) ^ (3 * m) := by simp
    _ ≤ ∑ x ∈ s, (3 / 2 : ℝ) ^ oddCount T x (5 * m) := by
      exact Finset.sum_le_sum fun x hx => pow_le_pow_right₀ (by norm_num) (h x hx).2.le
    _ ≤ ∑ x ∈ Finset.range (2 ^ (5 * m)), (3 / 2 : ℝ) ^ oddCount T x (5 * m) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = (1 + 3 / 2 : ℝ) ^ (5 * m) := Loop.weighted_sum _ _
    _ ≤ (30 * (3 / 2 : ℝ) ^ 3) ^ m := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity) (by norm_num) _
    _ = _ := by rw [mul_pow, pow_mul]
  exact le_of_mul_le_mul_right hscaled (by positivity)

/-- Count visits via short forward images for low odd counts and parity weights for high counts.
The splitting argument is due to Hagazzusa (collatzgraph issue #56). -/
private theorem visit_count {n : ℕ} (hinj : Function.Injective (fun j => T^[j] n))
    (s : Finset ℕ) (m : ℕ) (h : ∀ j ∈ s, T^[j] n < 32 ^ m) :
    (s.card : ℝ) ≤ 3 * 30 ^ m := by
  let p := fun j : ℕ => oddCount T (T^[j] n) (5 * m) ≤ 3 * m
  have hlo : (s.filter p).card ≤ 2 * 27 ^ m := by
    rw [← Finset.card_range (2 * 27 ^ m)]
    apply Finset.card_le_card_of_injOn (fun j => T^[j + 5 * m] n)
    · intro j hj
      have hj' := Finset.mem_filter.mp (Finset.mem_coe.mp hj)
      rw [Finset.mem_coe, Finset.mem_range]
      change T^[j + 5 * m] n < 2 * 27 ^ m
      rw [Nat.add_comm j, Function.iterate_add_apply]
      exact low_odd_endpoint (h j hj'.1) hj'.2
    · intro i _ j _ hij
      exact Nat.add_right_cancel (hinj hij)
  have hhi : ((s.filter fun j => ¬ p j).card : ℝ) ≤ 30 ^ m := by
    rw [← Finset.card_image_of_injective _ hinj]
    apply high_odd_count
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hjs, hj'⟩ := Finset.mem_filter.mp hj
    exact ⟨h j hjs, Nat.lt_of_not_ge hj'⟩
  have hadd := Finset.card_filter_add_card_filter_not (s := s) p
  have hsplit : ((s.filter p).card : ℝ) + ((s.filter fun j => ¬ p j).card : ℝ) = s.card :=
    by exact_mod_cast hadd
  have hlo' : ((s.filter p).card : ℝ) ≤ 2 * 27 ^ m := by exact_mod_cast hlo
  have hpow : (27 : ℝ) ^ m ≤ 30 ^ m := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  linarith

private theorem reciprocal_cutoff {n : ℕ} (hn : 0 < n)
    (hinj : Function.Injective (fun j => T^[j] n)) (m : ℕ) (s : Finset ℕ)
    (h : ∀ j ∈ s, T^[j] n < 32 ^ m) :
    (∑ j ∈ s, (1 : ℝ) / (T^[j] n : ℕ)) ≤ 1440 * (1 - (30 / 32 : ℝ) ^ m) := by
  induction m generalizing s with
  | zero =>
      have he : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j hj => by
        have hlt := h j hj
        have hpos := iter_pos hn j
        simp only [pow_zero] at hlt
        omega
      simp [he]
  | succ m ih =>
      let p := fun j : ℕ => T^[j] n < 32 ^ m
      have hlo := ih (s.filter p) fun j hj => (Finset.mem_filter.mp hj).2
      have hhi : (∑ j ∈ s.filter (fun j => ¬ p j), (1 : ℝ) / (T^[j] n : ℕ)) ≤
          90 * (30 / 32 : ℝ) ^ m := calc
        _ ≤ ∑ _j ∈ s.filter (fun j => ¬ p j), (1 : ℝ) / 32 ^ m := by
          apply Finset.sum_le_sum
          intro j hj
          have hj' : 32 ^ m ≤ T^[j] n := Nat.le_of_not_gt (Finset.mem_filter.mp hj).2
          exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hj')
        _ = ((s.filter fun j => ¬ p j).card : ℝ) * (1 / 32 ^ m) := by simp
        _ ≤ (3 * 30 ^ (m + 1)) * (1 / 32 ^ m) := by
          gcongr
          apply visit_count hinj
          exact fun j hj => h j (Finset.mem_filter.mp hj).1
        _ = _ := by rw [pow_succ, div_pow]; ring
      rw [← Finset.sum_filter_add_sum_filter_not s p]
      rw [pow_succ]
      linarith

private theorem reciprocal_bound {n : ℕ} (hn : 0 < n)
    (hinj : Function.Injective (fun j => T^[j] n)) (s : Finset ℕ) :
    (∑ j ∈ s, (1 : ℝ) / (T^[j] n : ℕ)) ≤ 1440 := by
  let m := ∑ j ∈ s, T^[j] n
  have hm : ∀ j ∈ s, T^[j] n < 32 ^ m := by
    intro j hj
    calc T^[j] n ≤ m := Finset.single_le_sum (f := fun i => T^[i] n) (fun _ _ => Nat.zero_le _) hj
      _ < 2 ^ m := Nat.lt_two_pow_self
      _ ≤ 32 ^ m := Nat.pow_le_pow_left (by decide) _
  have hrec := reciprocal_cutoff hn hinj m s hm
  linarith [show (0 : ℝ) ≤ (30 / 32 : ℝ) ^ m by positivity]

private noncomputable def coefficientLog (n k : ℕ) : ℝ :=
  (oddCount T n k : ℝ) * Real.log 3 - (k : ℝ) * Real.log 2

private theorem orbit_log_bound {n : ℕ} (hn : 0 < n) (k : ℕ) :
    Real.log (T^[k] n : ℕ) ≤ Real.log n + coefficientLog n k +
      ∑ j ∈ Finset.range k, (1 : ℝ) / (T^[j] n : ℕ) := by
  induction k with
  | zero => simp [coefficientLog, oddCount]
  | succ k ih =>
      let x := T^[k] n
      have hx : 0 < (x : ℝ) := by exact_mod_cast iter_pos hn k
      rw [Finset.sum_range_succ, Function.iterate_succ_apply']
      rcases Nat.mod_two_eq_zero_or_one x with he | ho
      · have hstep : (T x : ℝ) = (x : ℝ) / 2 := by
          apply (eq_div_iff (by norm_num)).2
          have h := Loop.two_T_even' he
          rw [Nat.mul_comm] at h
          exact_mod_cast h
        change Real.log (T x : ℕ) ≤ _
        rw [hstep, Real.log_div hx.ne' (by norm_num)]
        have hcount : oddCount T n (k + 1) = oddCount T n k := by
          simp only [oddCount, ← show x = T^[k] n from rfl, he, Nat.add_zero]
        have hrec : coefficientLog n (k + 1) = coefficientLog n k - Real.log 2 := by
          simp only [coefficientLog, hcount, Nat.cast_succ]; ring
        rw [hrec]
        have hnonneg : 0 ≤ (1 : ℝ) / x := by positivity
        change Real.log (x : ℝ) ≤ _ at ih
        change _ ≤ _ + (_ + 1 / (x : ℝ))
        linarith
      · have hstep : (T x : ℝ) = (3 * (x : ℝ) + 1) / 2 := by
          apply (eq_div_iff (by norm_num)).2
          have h := Loop.two_T_odd' ho
          rw [Nat.mul_comm] at h
          exact_mod_cast h
        change Real.log (T x : ℕ) ≤ _
        rw [hstep, Real.log_div (by positivity) (by norm_num)]
        have hfactor : 3 * (x : ℝ) + 1 = 3 * (x : ℝ) * (1 + 1 / (3 * x)) := by
          field_simp
        have hlog : Real.log (1 + 1 / (3 * (x : ℝ))) ≤ 1 / (x : ℝ) := by
          have hh := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (3 * (x : ℝ)) by positivity)
          have hle : (1 : ℝ) / (3 * x) ≤ 1 / x := by
            apply one_div_le_one_div_of_le hx
            linarith
          linarith
        rw [hfactor, Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by norm_num) hx.ne']
        have hcount : oddCount T n (k + 1) = oddCount T n k + 1 := by
          simp only [oddCount, ← show x = T^[k] n from rfl, ho]
        have hrec : coefficientLog n (k + 1) = coefficientLog n k + Real.log 3 - Real.log 2 := by
          simp only [coefficientLog, hcount, Nat.cast_succ]; ring
        rw [hrec]
        change Real.log (x : ℝ) ≤ _ at ih
        change _ ≤ _ + (_ + 1 / (x : ℝ))
        linarith

end Collatz.P.S0048Aux

open Collatz Collatz.P.S0048Aux in
theorem Collatz.P.S0048 : Collatz.S.S0048 := by
  intro n hn hunbounded
  have hU : ¬ Loop.BoundedOrbit n := by
    rintro ⟨b, hb⟩
    obtain ⟨j, hj⟩ := hunbounded b
    exact hj.not_ge (hb j)
  have hinj : Function.Injective (fun j => T^[j] n) := by
    intro i j hij
    rcases lt_trichotomy i j with h | h | h
    · exact (hU (Loop.bounded_of_repeat n i j h hij)).elim
    · exact h
    · exact (hU (Loop.bounded_of_repeat n j i h hij.symm)).elim
  obtain ⟨m, hm⟩ := exists_nat_gt (Real.exp (Real.log n + 1440))
  obtain ⟨K, hK⟩ := Loop.eventually_ge n hU m
  have hlarge : ∀ j, K ≤ j → 0 ≤ coefficientLog n j := by
    intro j hj
    have hx : Real.exp (Real.log n + 1440) ≤ (T^[j] n : ℕ) :=
      hm.le.trans (by exact_mod_cast hK j hj)
    have hl := Real.log_le_log (Real.exp_pos _) hx
    rw [Real.log_exp] at hl
    linarith [orbit_log_bound hn j, reciprocal_bound hn hinj (Finset.range j)]
  obtain ⟨t, _, ht⟩ := (Finset.range (K + 1)).exists_min_image (coefficientLog n) (by simp)
  have hminimal (j : ℕ) : coefficientLog n t ≤ coefficientLog n j := by
    by_cases hj : j < K + 1
    · exact ht j (Finset.mem_range.mpr hj)
    · have hzero := ht 0 (by simp)
      have h₀ : coefficientLog n 0 = 0 := by simp [coefficientLog, oddCount]
      exact (hzero.trans_eq h₀).trans (hlarge j (by omega))
  refine ⟨t, ?_, fun k => ?_⟩
  · by_contra! hsmall
    have hp := iter_pos hn t
    have h1 : T^[t] n = 1 := by omega
    have hreturn : T^[2 + t] n = T^[t] n := by
      rw [Function.iterate_add_apply, h1]
      decide
    have := hinj hreturn
    omega
  · have hcmp := hminimal (t + k)
    unfold coefficientLog at hcmp
    rw [Loop.oddCount_add, Nat.cast_add, Nat.cast_add] at hcmp
    have hlog : Real.log ((2 : ℝ) ^ k) ≤ Real.log ((3 : ℝ) ^ oddCount T (T^[t] n) k) := by
      rw [Real.log_pow, Real.log_pow]
      linarith
    exact_mod_cast (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog
