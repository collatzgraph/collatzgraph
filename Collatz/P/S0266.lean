import Collatz.S.S0266
import Collatz.P.S0136

namespace Collatz.P.S0266Aux

/-- A tight approximation with positive numerator exponent is either
excluded by the finite estimate or forces a large denominator. -/
theorem denominator (rhin : Collatz.S.S0035) (small : Collatz.S.S0040)
    {m a j : ℕ} (big : 1500000000 < m) (pos : 0 < a)
    (lo : 3^a < 2^j) (hi : 3*m*2^j ≤ (3*m+1)*3^a) :
    100000 < j ∧ 3*m ≤ j^14 := by
  have large : 100000 < j := by
    by_contra! h
    have u := small a j h lo
    have v : 3^a * (4400000000+1) ≤ 2^j * 4400000000 :=
      le_trans (Nat.mul_le_mul_left _ (by omega)) u
    have c := Nat.mul_le_mul_left (3*m) v
    have d := Nat.mul_le_mul_right 4400000000 hi
    have z := Nat.mul_lt_mul_of_pos_right (by omega : 4400000000 < 3*m)
      (by positivity : 0 < 3^a)
    nlinarith only [c,d,z]
  have aj : a ≤ j := by
    by_contra! h
    exact lo.not_ge ((Nat.pow_le_pow_right (by decide) h.le).trans
      (Nat.pow_le_pow_left (by decide : 2 ≤ 3) a))
  have g := S0136Aux.log_gap rhin (by omega : 2 ≤ j) aj
  have d := Real.log_lt_log (by positivity : (0:ℝ) < 3^a)
    (show (3:ℝ)^a < 2^j by exact_mod_cast lo)
  rw [Real.log_pow,Real.log_pow] at d
  rw [abs_of_neg (sub_neg.mpr d)] at g
  have u := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < 2^j/3^a)
  rw [Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_pow] at u
  have mp : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have jp : (0:ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have v : (2:ℝ)^j/3^a ≤ (3*m+1)/(3*m) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    rw [mul_comm]
    exact_mod_cast hi
  have s : (1:ℝ)/(j:ℝ)^14 ≤ 1/(3*m) := calc
    _ ≤ (3*(m:ℝ)+1)/(3*m)-1 := by linarith
    _ = _ := by field_simp; ring
  have r : 3*(m:ℝ) ≤ (j:ℝ)^14 := by
    simpa using (div_le_div_iff₀ (by positivity) (by positivity)).mp s
  exact ⟨large,by exact_mod_cast r⟩

private theorem mono (x : ℕ) {i j : ℕ} (h : i ≤ j) :
    oddCount T x i ≤ oddCount T x j := by
  induction h with
  | refl => exact le_rfl
  | step h ih => rw [oddCount]; omega

/-- A later coefficient crossing already bounds the *padded* length.
The growth estimate on the first crossing then contradicts the gap.
No a priori upper bound on k+e is used. -/
theorem exclude (growth : Collatz.S.S0023) (rhin : Collatz.S.S0035)
    (small : Collatz.S.S0040) {m k e : ℕ} (big : 1500000000 < m)
    (finite : ∃ K, 3^oddCount T m K < 2^K)
    (heavy : ∀ i, i ≤ k → 2^i ≤ 3^oddCount T m i)
    (lo : 3^oddCount T m k < 2^(k+e))
    (hi : 3*m*2^(k+e) ≤ (3*m+1)*3^oddCount T m k) : False := by
  classical
  let K := Nat.find finite
  have drop : 3^oddCount T m K < 2^K := Nat.find_spec finite
  have kk : k < K := by
    by_contra! h
    exact drop.not_ge (heavy _ h)
  have a : 0 < oddCount T m k := by
    by_contra! h
    rw [Nat.le_zero.mp h,pow_zero,mul_one] at hi
    rw [Nat.le_zero.mp h,pow_zero] at lo
    have v := Nat.mul_le_mul_left (3*m) lo
    omega
  obtain ⟨large,g⟩ := denominator rhin small big a lo hi
  have padded : k+e ≤ K := by
    by_contra! h
    have u : 3^oddCount T m k < 2^K :=
      lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (mono m kk.le)) drop
    have v : 2^K*2 ≤ 2^(k+e) := by
      rw [← pow_succ]
      exact Nat.pow_le_pow_right (by decide) h
    have q := Nat.mul_le_mul_left (3*m) v
    have r := Nat.mul_le_mul_left (3*m+1) u.le
    nlinarith only [q,r,hi,Nat.mul_lt_mul_of_pos_right (by omega : 1 < 3*m)
      (by positivity : 0 < 2^K)]
  rcases growth m K (by omega) drop (fun j h => not_lt.mp (Nat.find_min finite h)) with le|le
  · omega
  have pow : (k+e)^14 ≤ K^15 :=
    (Nat.pow_le_pow_left padded 14).trans (Nat.pow_le_pow_right (by omega) (by decide))
  omega

end Collatz.P.S0266Aux

theorem Collatz.P.S0266 : Collatz.S.S0266 := by
  intro growth rhin small m k e _ big finite heavy _ lo hi
  exact Collatz.P.S0266Aux.exclude growth rhin small big finite heavy lo hi
