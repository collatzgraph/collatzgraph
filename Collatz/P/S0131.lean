import Collatz.S.S0131
import Collatz.Known.Sol.T003
import Collatz.Known.Sol.T004
import Collatz.Known.Sol.T006

namespace Collatz.P.S0131Aux

-- The finite visit-count argument is from the accepted proof of S0048.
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

/-- Sum the shells between a fixed lower cutoff and a variable upper cutoff. -/
private theorem shells {n m : ℕ} (hinj : Function.Injective (fun j => T^[j] n))
    (floor_bound : ∀ t, 32 ^ m ≤ T^[t] n) (d : ℕ) (s : Finset ℕ)
    (upper : ∀ t ∈ s, T^[t] n < 32 ^ (m + d)) :
    (∑ t ∈ s, (1 : ℝ) / (T^[t] n : ℝ)) ≤
      1440 * ((30 / 32 : ℝ) ^ m - (30 / 32 : ℝ) ^ (m + d)) := by
  induction d generalizing s with
  | zero =>
    have empty : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun t ht =>
      (upper t ht).not_ge (floor_bound t)
    simp [empty]
  | succ d ih =>
    let k := m + d
    let p := fun j : ℕ => T^[j] n < 32 ^ k
    have low := ih (s.filter p) fun j hj => (Finset.mem_filter.mp hj).2
    have high : (∑ j ∈ s.filter (fun j => ¬ p j), (1 : ℝ) / (T^[j] n : ℝ)) ≤
        90 * (30 / 32 : ℝ) ^ k := calc
      _ ≤ ∑ _j ∈ s.filter (fun j => ¬ p j), (1 : ℝ) / 32 ^ k := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' : 32 ^ k ≤ T^[j] n := Nat.le_of_not_gt (Finset.mem_filter.mp hj).2
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hj')
      _ = ((s.filter fun j => ¬ p j).card : ℝ) * (1 / 32 ^ k) := by simp
      _ ≤ (3 * 30 ^ (k + 1)) * (1 / 32 ^ k) := by
        gcongr
        apply visit_count hinj
        exact fun j hj => upper j (Finset.mem_filter.mp hj).1
      _ = _ := by rw [pow_succ, div_pow]; ring
    rw [← Finset.sum_filter_add_sum_filter_not s p]
    change _ ≤ 1440 * ((30 / 32 : ℝ) ^ m - (30 / 32 : ℝ) ^ (k + 1))
    rw [pow_succ]
    change _ ≤ 1440 * ((30 / 32 : ℝ) ^ m - (30 / 32 : ℝ) ^ k) at low
    linarith

end Collatz.P.S0131Aux

open Collatz.P.S0131Aux in
theorem Collatz.P.S0131 : Collatz.S.S0131 := by
  intro n _ hu m N floor_bound
  have unbounded : ¬ Loop.BoundedOrbit n := by
    rintro ⟨B, hB⟩
    obtain ⟨t, ht⟩ := hu B
    exact ht.not_ge (hB t)
  have inj : Function.Injective (fun t => T^[t] n) := by
    intro i j hij
    rcases lt_trichotomy i j with h | h | h
    · exact (unbounded (Loop.bounded_of_repeat n i j h hij)).elim
    · exact h
    · exact (unbounded (Loop.bounded_of_repeat n j i h hij.symm)).elim
  let d := ∑ t ∈ Finset.range N, T^[t] n
  have upper (t) (ht : t ∈ Finset.range N) : T^[t] n < 32 ^ (m + d) := calc
    _ ≤ d := Finset.single_le_sum (f := fun j => T^[j] n) (fun _ _ => Nat.zero_le _) ht
    _ < 2 ^ d := Nat.lt_two_pow_self
    _ ≤ 32 ^ d := Nat.pow_le_pow_left (by decide) _
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have h := shells inj floor_bound d (Finset.range N) upper
  rw [show (30 / 32 : ℝ) = 15 / 16 by norm_num] at h
  linarith [show 0 ≤ (15 / 16 : ℝ) ^ (m + d) by positivity]
