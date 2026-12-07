import Collatz.S.S0080
import Collatz.P.S0039
import Mathlib.NumberTheory.DiophantineApproximation.Basic

open Collatz Collatz.P.S0039Aux

namespace Collatz.P.S0080Aux

/-- From a small two-sided Dirichlet error, obtain a small positive error.
Rhin's estimate bounds how many copies of a negative error may be needed. -/
private theorem positiveLogGap (rhin : Collatz.S.S0035) {N : ℕ} (hN : 12 ≤ N) :
    ∃ a b : ℕ, 0 < a ∧ b ≤ N ^ 20 ∧
      0 < (b : ℝ) * Real.log 2 - (a : ℝ) * Real.log 3 ∧
      (b : ℝ) * Real.log 2 - (a : ℝ) * Real.log 3 ≤ 1 / (N : ℝ) := by
  let α := Real.log 3 / Real.log 2
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog1 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hα_eq : α * Real.log 2 = Real.log 3 := div_mul_cancel₀ _ hlog.ne'
  have hα_low : (3 / 2 : ℝ) < α := by
    have h := Real.log_lt_log (show (0 : ℝ) < 2 ^ (3 : ℕ) by positivity)
      (show (2 : ℝ) ^ (3 : ℕ) < 3 ^ (2 : ℕ) by norm_num)
    rw [Real.log_pow, Real.log_pow] at h
    exact (lt_div_iff₀ hlog).2 (by norm_num at h ⊢; linarith)
  have hα_high : α < 2 := by
    have h := Real.log_lt_log (show (0 : ℝ) < 3 by norm_num)
      (show (3 : ℝ) < 2 ^ (2 : ℕ) by norm_num)
    rw [Real.log_pow] at h
    exact (div_lt_iff₀ hlog).2 (by simpa using h)
  obtain ⟨p, q, hq, hqN, happ⟩ := Real.exists_int_int_abs_mul_sub_le α (show 0 < N by omega)
  have hNR : (12 : ℝ) ≤ N := by exact_mod_cast hN
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have herr := abs_le.mp (happ.trans (show 1 / ((N : ℝ) + 1) ≤ 1 / 4 by
    apply one_div_le_one_div_of_le <;> linarith))
  have hqp : (q : ℝ) < p := by
    nlinarith [mul_nonneg (show 0 ≤ α - 3 / 2 by linarith)
      (show 0 ≤ (q : ℝ) - 1 by linarith)]
  have hpbound : (p : ℝ) < 2 * (q : ℝ) + 1 := by
    nlinarith [mul_nonneg (show 0 ≤ 2 - α by linarith) (show 0 ≤ (q : ℝ) by linarith)]
  have hqpZ : q < p := by exact_mod_cast hqp
  have hpboundZ : p < 2 * q + 1 := by exact_mod_cast hpbound
  lift p to ℕ using (show 0 ≤ p by omega)
  lift q to ℕ using hq.le
  have hp2 : 2 ≤ p := by omega
  have hpN : p ≤ 2 * N := by omega
  let δ := (p : ℝ) - (q : ℝ) * α
  have hδsmall : |δ| ≤ 1 / ((N : ℝ) + 1) := by
    simpa only [δ, Int.cast_natCast, abs_sub_comm] using happ
  have hmul : δ * Real.log 2 = (p : ℝ) * Real.log 2 - (q : ℝ) * Real.log 3 := by
    dsimp [δ]
    rw [sub_mul, mul_assoc, hα_eq]
  have hheight : max |(p : ℤ)| |-(q : ℤ)| = (p : ℤ) := by
    rw [abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    exact max_eq_left (by omega)
  have hRhin := rhin 0 p (-(q : ℤ)) (by rw [hheight]; omega)
  simp only [hheight, Int.cast_natCast, Int.cast_zero, Int.cast_neg, zero_add,
    neg_mul, ← sub_eq_add_neg, ← hmul, abs_mul, abs_of_pos hlog] at hRhin
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have hnegPow := Real.rpow_le_rpow_of_exponent_le hpR
    (show -(14 : ℝ) ≤ -(133 / 10 : ℝ) by norm_num)
  rw [Real.rpow_neg (by positivity), show (14 : ℝ) = ((14 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast] at hnegPow
  have hδlower : 1 / (((2 * N) ^ 14 : ℕ) : ℝ) ≤ |δ| := calc
    _ ≤ ((p : ℝ) ^ 14)⁻¹ := by
      simp only [Nat.cast_pow, one_div]
      apply inv_anti₀ (by positivity)
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hpN) _
    _ ≤ |δ| * Real.log 2 := hnegPow.trans hRhin
    _ ≤ |δ| := mul_le_of_le_one_right (abs_nonneg _) hlog1
  have hδone : |δ| ≤ 1 / (N : ℝ) := hδsmall.trans
    (one_div_le_one_div_of_le (by positivity) (by linarith))
  have lower_pos : 0 < 1 / (((2 * N) ^ 14 : ℕ) : ℝ) := by positivity
  have scale (x : ℝ) (hx : 0 < x) (hxs : x ≤ 1 / (N : ℝ)) :
      0 < x * Real.log 2 ∧ x * Real.log 2 ≤ 1 / (N : ℝ) :=
    ⟨mul_pos hx hlog, (mul_le_of_le_one_right hx.le hlog1).trans hxs⟩
  have hpN20 : p ≤ N ^ 20 := hpN.trans (by
    calc
      2 * N ≤ N * N := Nat.mul_le_mul_right _ (by omega)
      _ = N ^ 2 := by ring
      _ ≤ N ^ 20 := Nat.pow_le_pow_right (by omega) (by decide))
  rcases lt_trichotomy 0 δ with hpos | hzero | hneg
  · exact ⟨q, p, by omega, hpN20, by rw [← hmul]; exact scale δ hpos (by
        simpa only [abs_of_pos hpos] using hδone)⟩
  · have := lower_pos.trans_le hδlower
    simp [← hzero] at this
  · let ε := -δ
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hεupper : ε ≤ 1 / (N : ℝ) := by simpa only [ε, abs_of_neg hneg] using hδone
    have hεlower : 1 / (((2 * N) ^ 14 : ℕ) : ℝ) ≤ ε := by
      simpa only [ε, abs_of_neg hneg] using hδlower
    let s := ⌈1 / ε⌉₊
    let r := s - 1
    have hs : r + 1 = s := by
      have : 0 < s := Nat.ceil_pos.mpr (by positivity)
      omega
    have hrpos : 0 < r := by
      have hεlt : ε < 1 := hεupper.trans_lt ((div_lt_iff₀ (by positivity)).2 (by linarith))
      have hInv : (1 : ℝ) < 1 / ε := (lt_div_iff₀ hε).2 (by simpa using hεlt)
      have : 1 < s := Nat.lt_ceil.mpr (by simpa using hInv)
      omega
    have hclose : 0 < 1 - (r : ℝ) * ε ∧ 1 - (r : ℝ) * ε ≤ ε := by
      have hlt : (r : ℝ) < 1 / ε := Nat.lt_ceil.mp (show r < s by omega)
      have hle : 1 / ε ≤ (r : ℝ) + 1 := by
        exact_mod_cast (show 1 / ε ≤ ((r + 1 : ℕ) : ℝ) by rw [hs]; exact Nat.le_ceil _)
      have h1 := (lt_div_iff₀ hε).1 hlt
      have h2 := (div_le_iff₀ hε).1 hle
      constructor <;> linarith [show ((r : ℝ) + 1) * ε = (r : ℝ) * ε + ε by ring]
    have hlim : s ≤ (2 * N) ^ 14 := Nat.ceil_le.mpr (by
      apply (div_le_iff₀ hε).2
      have h := (div_le_iff₀ (show (0 : ℝ) < (((2 * N) ^ 14 : ℕ) : ℝ) by positivity)).1 hεlower
      rwa [mul_comm] at h)
    have hlen : p * r + 1 ≤ N ^ 20 := calc
      _ ≤ (2 * N) * (2 * N) ^ 14 + 1 :=
        Nat.add_le_add_right (Nat.mul_le_mul hpN (by omega)) _
      _ ≤ (2 ^ 15 + 1) * N ^ 15 := by
        rw [← pow_succ' (2 * N) 14, mul_pow, Nat.add_mul, one_mul]
        exact Nat.add_le_add_left (Nat.one_le_pow 15 N (by omega)) _
      _ ≤ N ^ 5 * N ^ 15 := Nat.mul_le_mul_right _
        ((by decide : (2 ^ 15 + 1 : ℕ) ≤ 12 ^ 5).trans (Nat.pow_le_pow_left hN 5))
      _ = N ^ 20 := by rw [← pow_add]
    refine ⟨q * r, p * r + 1, Nat.mul_pos (by omega) hrpos, hlen, ?_⟩
    have hscaled := scale _ hclose.1 (hclose.2.trans hεupper)
    have heq : ((p * r + 1 : ℕ) : ℝ) * Real.log 2 - ((q * r : ℕ) : ℝ) * Real.log 3 =
        (1 - (r : ℝ) * ε) * Real.log 2 := by
      push_cast
      calc
        _ = Real.log 2 + (r : ℝ) * ((p : ℝ) * Real.log 2 - (q : ℝ) * Real.log 3) := by ring
        _ = _ := by rw [← hmul]; dsimp [ε]; ring
    rwa [heq]

private theorem boundedApprox (rhin : Collatz.S.S0035) {m : ℕ} (hm : 3 ≤ m) :
    ∃ a b : ℕ, 0 < a ∧ b ≤ (4 * m) ^ 20 ∧
      3 ^ a < 2 ^ b ∧ (3 * m) * 2 ^ b ≤ (3 * m + 1) * 3 ^ a := by
  obtain ⟨a, b, ha, hb, hpos, hsmall⟩ := positiveLogGap rhin (show 12 ≤ 4 * m by omega)
  let M : ℝ := 3 * (m : ℝ)
  have hM : 0 < M := by dsimp [M]; positivity
  have hlog : 1 / ((4 * m : ℕ) : ℝ) ≤ Real.log ((M + 1) / M) := by
    have hbelow := Real.one_sub_inv_le_log_of_pos (show 0 < (M + 1) / M by positivity)
    have heq : 1 - ((M + 1) / M)⁻¹ = 1 / (M + 1) := by
      rw [inv_div]
      field_simp
      ring
    rw [heq] at hbelow
    apply (one_div_le_one_div_of_le (by positivity) ?_).trans hbelow
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm
    push_cast
    dsimp [M]
    linarith
  have hpows : (3 : ℝ) ^ a < 2 ^ b := by
    apply (Real.log_lt_log_iff (by positivity) (by positivity)).1
    rw [Real.log_pow, Real.log_pow]
    exact sub_pos.mp hpos
  have hratio : (2 : ℝ) ^ b / 3 ^ a ≤ (M + 1) / M := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).1
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    exact hsmall.trans hlog
  have hscaled := (div_le_div_iff₀ (show (0 : ℝ) < 3 ^ a by positivity) hM).1 hratio
  refine ⟨a, b, ha, hb, by exact_mod_cast hpows, ?_⟩
  dsimp [M] at hscaled
  exact_mod_cast (show 3 * (m : ℝ) * 2 ^ b ≤ (3 * (m : ℝ) + 1) * 3 ^ a by linarith)

private theorem oddCount_prefix {m b a : ℕ} (h : a ≤ oddCount T m b) :
    ∃ k ≤ b, oddCount T m k = a := by
  induction b with
  | zero =>
    simp only [oddCount] at h
    exact ⟨0, le_rfl, by simp [oddCount, Nat.eq_zero_of_le_zero h]⟩
  | succ b ih =>
    by_cases hprev : a ≤ oddCount T m b
    · obtain ⟨k, hk, hcount⟩ := ih hprev
      exact ⟨k, hk.trans (Nat.le_succ b), hcount⟩
    · refine ⟨b + 1, le_rfl, ?_⟩
      simp only [oddCount] at h ⊢
      omega

end Collatz.P.S0080Aux

open Collatz.P.S0080Aux in
theorem Collatz.P.S0080 : Collatz.S.S0080 := by
  intro rhin m hm hmin
  by_cases hm1 : m = 1
  · subst m
    exact ⟨0, 2, by decide⟩
  have hodd : m % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one m with heven | hodd
    · have h := hmin 1
      simp only [Function.iterate_one, T_even heven] at h
      omega
    · exact hodd
  obtain ⟨a, b, ha, hb, hgap, happrox⟩ := boundedApprox rhin (show 3 ≤ m by omega)
  by_cases hcoeff : ∀ k ≤ b, 2 ^ k ≤ 3 ^ oddCount T m k
  · -- An orbit with no contracting coefficient prefix by time b has enough odd terms
    -- to reach a before b. Pad that shorter prefix with even steps to reach length b.
    have hcount : a ≤ oddCount T m b := by
      by_contra! h
      exact hgap.not_ge ((hcoeff b le_rfl).trans (Nat.pow_le_pow_right (by decide) h.le))
    obtain ⟨k, hkle, hk⟩ := oddCount_prefix hcount
    have hkpos : 1 ≤ k := by
      by_contra! h
      have hz : k = 0 := by omega
      simp [hz, oddCount] at hk
      omega
    have hkb : k < b := by
      have h := hcoeff k hkle
      rw [hk] at h
      by_contra! hle
      exact hgap.not_ge ((Nat.pow_le_pow_right (by decide) hle).trans h)
    let e := b - k
    have he : e + k = b := by omega
    obtain ⟨hiter, hpar⟩ := iter_two_pow_mul m e
    refine ⟨e, b, hb, ?_, ?_⟩
    · rw [← he, oddCount_add, hpar, hiter, zero_add, hk, he]
      exact hgap
    · rw [← he, Nat.add_comm e k, Function.iterate_add_apply, hiter]
      have hlower := odd_lower_bound hodd k hkpos
      rw [hk] at hlower
      apply Nat.le_of_mul_le_mul_left (c := 3 * 2 ^ k) _ (by positivity)
      calc
        (3 * 2 ^ k) * (2 ^ e * m) = 3 * m * 2 ^ b := by rw [← he, pow_add]; ring
        _ ≤ (3 * m + 1) * 3 ^ a := happrox
        _ ≤ 3 * (2 ^ k * T^[k] m) := hlower
        _ = (3 * 2 ^ k) * T^[k] m := by ring
  · push Not at hcoeff
    obtain ⟨k, hkb, hk⟩ := hcoeff
    exact ⟨0, k, hkb.trans hb, by simpa using hk, by simpa using hmin k⟩
