import Collatz.S.S0427

/-!
Write R(t) = 2^t / 3^(oddCount T m t). Between records i < j the
additive error in the weighted orbit is at most (j-i) R(j) / 3.
S0035 separates the two record values multiplicatively, while S0424
controls the starting height. Keeping the first term of the weighted
estimate gives 3m ≤ 2j (j-i)^13.3 with no periodicity assumption.
-/

namespace Collatz.P.S0427Aux

open Real

private noncomputable def R (m t : ℕ) : ℝ :=
  2 ^ t / 3 ^ oddCount T m t

private theorem rpos (m t : ℕ) : 0 < R m t := by
  unfold R
  positivity

private theorem step (m t : ℕ) :
    3 * R m (t+1) * T^[t+1] m ≤ 3 * R m t * T^[t] m + R m t := by
  rw [Function.iterate_succ_apply']
  unfold R
  rw [oddCount, pow_succ (2 : ℝ)]
  set x := T^[t] m
  rcases (show x % 2 = 0 ∨ x % 2 = 1 by omega) with he | ho
  · have e : 2 * (T x : ℝ) = x := by
      exact_mod_cast (show 2 * T x = x by simp [T,he]; omega)
    rw [he, Nat.add_zero, show (T x:ℝ) = x / 2 by linarith]
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    exact le_of_eq (by ring)
  · have e : 2 * (T x : ℝ) = 3 * x + 1 := by
      exact_mod_cast (show 2 * T x = 3 * x + 1 by simp [T,ho]; omega)
    rw [ho, pow_succ (3 : ℝ), show (T x:ℝ) = (3 * x + 1) / 2 by linarith]
    exact le_of_eq (by field_simp)

private theorem segment (m i j : ℕ) (hij : i < j) (recj : ∀ t, t < j → R m t < R m j) :
    3 * R m j * T^[j] m ≤ 3 * R m i * T^[i] m + ((j-i : ℕ):ℝ) * R m j := by
  have h (t : ℕ) (ht : i ≤ t) : t ≤ j →
      3 * R m t * T^[t] m ≤ 3 * R m i * T^[i] m + ((t : ℝ) - i) * R m j := by
    induction t, ht using Nat.le_induction with
    | base => simp
    | succ t ht ih =>
      intro h
      rw [Nat.cast_succ]
      linarith only [step m t, recj t h, ih (by omega)]
  rw [Nat.cast_sub hij.le]
  exact h j hij.le le_rfl

private theorem separate (rhin : Collatz.S.S0035) {x y : ℝ} {k b : ℕ}
    (hx : 0 < x) (hxy : x < y) (hk : 0 < k)
    (eq : log (y/x) = k * log 2 - b * log 3) :
    ((k:ℝ) ^ (133/10 : ℝ) + 1) * x ≤ (k:ℝ) ^ (133/10 : ℝ) * y := by
  have hy := hx.trans hxy
  have e : 0 < (k:ℝ) * log 2 - b * log 3 := by
    rw [← eq]
    exact log_pos ((one_lt_div hx).mpr hxy)
  have hb : b < k := by
    by_contra! h
    have v : (k:ℝ) ≤ b := by exact_mod_cast h
    have u := log_lt_log (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) < 3)
    linarith only [e, mul_lt_mul_of_pos_left u (Nat.cast_pos.mpr hk),
      mul_le_mul_of_nonneg_right v (log_pos (by norm_num : (1:ℝ) < 3)).le]
  have lower : ((k:ℝ) ^ (133/10 : ℝ))⁻¹ ≤ y/x - 1 := by
    by_cases h : k = 1
    · have b0 : b = 0 := by omega
      have u : 2 ≤ y / x := by
        apply (log_le_log_iff (by norm_num) (by positivity)).mp
        rw [eq,h,b0]
        norm_num
      rw [h, Nat.cast_one, Real.one_rpow, inv_one]
      linarith
    have H : max |(k:ℤ)| |-(b:ℤ)| = (k:ℤ) := by
      rw [abs_neg, abs_of_nonneg (by omega : (0:ℤ) ≤ k),
        abs_of_nonneg (by omega : (0:ℤ) ≤ b), max_eq_left (by omega)]
    have g := rhin 0 k (-(b:ℤ)) (by rw [H]; omega)
    rw [H, Int.cast_natCast, rpow_neg (by positivity), Int.cast_zero, zero_add,
      Int.cast_neg, Int.cast_natCast, neg_mul, ← sub_eq_add_neg, abs_of_pos e] at g
    have v := log_le_sub_one_of_pos (show 0 < y/x by positivity)
    rw [eq] at v
    exact g.trans v
  rw [le_sub_iff_add_le, le_div_iff₀ hx] at lower
  have hp : 0 < (k:ℝ) ^ (133/10 : ℝ) := by positivity
  have z := mul_le_mul_of_nonneg_left lower hp.le
  rw [← mul_assoc, mul_add, mul_inv_cancel₀ hp.ne', mul_one, add_comm] at z
  exact z

private theorem gap (rhin : Collatz.S.S0035) (m i j : ℕ) (hij : i < j)
    (recj : ∀ t, t < j → R m t < R m j) :
    (((j-i : ℕ):ℝ) ^ (133/10 : ℝ) + 1) * R m i ≤
      ((j-i : ℕ):ℝ) ^ (133/10 : ℝ) * R m j := by
  have mono : Monotone (oddCount T m) := by
    apply monotone_nat_of_le_succ
    intro i
    rw [oddCount]
    omega
  refine separate (b := oddCount T m j - oddCount T m i) rhin
    (rpos m i) (recj i hij) (by omega) ?_
  rw [log_div (rpos m j).ne' (rpos m i).ne', Nat.cast_sub hij.le,
    Nat.cast_sub (mono hij.le)]
  unfold R
  rw [log_div (by positivity) (by positivity), log_div (by positivity) (by positivity),
    log_pow, log_pow, log_pow, log_pow]
  ring

private theorem combine {A B m u v i j k K : ℝ} (ha : 0 < A) (hb : 0 < B)
    (hm : 0 ≤ m) (hi : 0 ≤ i) (hk : 0 ≤ k) (hK : 1 ≤ K) (hj : i+k=j)
    (start : 3*u ≤ 3*m+i) (stop : m ≤ v)
    (seg : 3*B*v ≤ 3*A*u + k*B) (sep : (K+1)*A ≤ K*B) :
    3*m ≤ 2*j*K := by
  have t : 3*B*m ≤ A*(3*m+i) + k*B := by
    linarith only [seg, mul_le_mul_of_nonneg_left start ha.le,
      mul_le_mul_of_nonneg_left stop hb.le]
  have b : 3*m*B ≤ (i*K + k*(K+1))*B := by
    linarith only [mul_le_mul_of_nonneg_left t (show 0 ≤ K+1 by linarith),
      mul_le_mul_of_nonneg_right sep (show 0 ≤ 3*m+i by positivity)]
  rw [← hj]
  linarith only [le_of_mul_le_mul_right b hb, mul_le_mul_of_nonneg_left hK hk,
    mul_nonneg hi (show 0 ≤ K by linarith)]

/-- Only the endpoint comparison is needed in place of a periodic minimum. -/
theorem quantitative (near : Collatz.S.S0424) (rhin : Collatz.S.S0035)
    (m i j : ℕ) (endpt : m ≤ T^[j] m) (hij : i < j)
    (ri : ∀ s, s < i → 2^s * 3^oddCount T m i < 2^i * 3^oddCount T m s)
    (rj : ∀ s, s < j → 2^s * 3^oddCount T m j < 2^j * 3^oddCount T m s) :
    3 * (m:ℝ) ≤ 2 * j * ((j-i : ℕ):ℝ) ^ (133/10 : ℝ) := by
  have recj : ∀ t, t < j → R m t < R m j := by
    intro t ht
    unfold R
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast rj t ht
  have start : 3 * T^[i] m ≤ 3 * m + i := by
    by_cases h : i = 0
    · simp [h]
    · have b := near m i (by omega) ri
      omega
  have H : 1 ≤ ((j-i : ℕ):ℝ) := by exact_mod_cast (show 1 ≤ j-i by omega)
  exact combine (u := (T^[i] m : ℝ)) (v := (T^[j] m : ℝ)) (rpos m i) (rpos m j) (Nat.cast_nonneg m) (Nat.cast_nonneg i)
    (Nat.cast_nonneg (j-i)) (one_le_rpow H (by norm_num))
    (by rw [Nat.cast_sub hij.le]; ring) (by exact_mod_cast start) (by exact_mod_cast endpt)
    (segment m i j hij recj) (gap rhin m i j hij recj)

theorem result : Collatz.S.S0427 := by
  intro near rhin m p i j hm _ _ hmin hij hjp ri rj
  have b := quantitative near rhin m i j (hmin j) hij ri rj
  have h : 1 ≤ ((j-i : ℕ):ℝ) := by exact_mod_cast (show 1 ≤ j-i by omega)
  have u : ((j-i : ℕ):ℝ) ^ (133/10 : ℝ) ≤ ((j-i : ℕ):ℝ) ^ 14 := by
    rw [← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le h (by norm_num)
  have h' : (m:ℝ) < (j:ℝ) * ((j-i : ℕ):ℝ) ^ 14 := by
    linarith only [b, mul_le_mul_of_nonneg_left u (Nat.cast_nonneg j),
      (show 0 < (m:ℝ) by exact_mod_cast (show 0 < m by omega))]
  have B : m < j * (j-i)^14 := by exact_mod_cast h'
  exact B.trans_le (Nat.mul_le_mul hjp (Nat.pow_le_pow_right (by omega) (by decide)))

end Collatz.P.S0427Aux

theorem Collatz.P.S0427 : Collatz.S.S0427 := Collatz.P.S0427Aux.result
