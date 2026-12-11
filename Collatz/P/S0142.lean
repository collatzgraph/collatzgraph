import Collatz.S.S0142
import Collatz.P.S0035
import Collatz.P.S0039

namespace Collatz.P.S0142Aux

open Collatz Collatz.P.S0039Aux

/- The finite parity count and quantitative approximation lemmas are adapted
   from the private lemmas in C6JW's accepted proof of S0080 (PR #122). -/

/-- Discrete intermediate value theorem for `oddCount`: since `oddCount` starts at 0 and
increases by at most 1 at each step, every value `a ≤ oddCount T m B` is attained at some `k ≤ B`. -/
private theorem oddCount_attains (m : ℕ) : ∀ B a, a ≤ oddCount T m B →
    ∃ k, k ≤ B ∧ oddCount T m k = a
  | 0, a, ha => by
    simp [oddCount] at ha
    exact ⟨0, le_rfl, by simp [oddCount, ha]⟩
  | B + 1, a, ha => by
    by_cases hle : a ≤ oddCount T m B
    · obtain ⟨k, hk, hkeq⟩ := oddCount_attains m B a hle
      exact ⟨k, by omega, hkeq⟩
    · simp only [oddCount] at ha
      have hmod : T^[B] m % 2 ≤ 1 := by omega
      exact ⟨B + 1, le_rfl, by simp only [oddCount]; omega⟩

/-- Rhin's estimate for `2^b < 3^a`, weakened to exponent 14. -/
private theorem rhin_log_lower (hrhin : Collatz.S.S0035) {a b : ℕ}
    (hH : 2 ≤ max b a) (h2lt3 : 2 ^ b < 3 ^ a) :
    1 / ((max b a : ℕ) : ℝ) ^ 14 ≤ (a : ℝ) * Real.log 3 - (b : ℝ) * Real.log 2 := by
  set H := max b a
  have hheight : max |-(b : ℤ)| |(a : ℤ)| = (H : ℤ) := by
    rw [abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    exact_mod_cast rfl
  have h := hrhin 0 (-(b : ℤ)) (a : ℤ) (by rw [hheight]; exact_mod_cast hH)
  have hlog := Real.log_lt_log (by positivity : (0 : ℝ) < 2 ^ b)
    (show (2 : ℝ) ^ b < 3 ^ a by exact_mod_cast h2lt3)
  rw [Real.log_pow, Real.log_pow] at hlog
  have hdiff_pos : 0 < (a : ℝ) * Real.log 3 - (b : ℝ) * Real.log 2 := sub_pos.mpr hlog
  simp only [hheight, Int.cast_zero, Int.cast_neg, Int.cast_natCast, zero_add, neg_mul] at h
  have habs' : |-((b : ℝ) * Real.log 2) + (a : ℝ) * Real.log 3| =
      (a : ℝ) * Real.log 3 - (b : ℝ) * Real.log 2 := by
    rw [neg_add_eq_sub, abs_of_pos hdiff_pos]
  rw [habs'] at h
  have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast (show 1 ≤ H by omega)
  have hmono := Real.rpow_le_rpow_of_exponent_le hH1
    (show -(14 : ℝ) ≤ -(133 / 10 : ℝ) by norm_num)
  rw [Real.rpow_neg (by positivity), show (14 : ℝ) = ((14 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast] at hmono
  simpa only [one_div] using hmono.trans h

/-- Quantitative version of `exists_approx_two_over_three` using Rhin (`S0035`):
for `M = 3 * m` (`m ≥ 1`), there exist `a, b` with `1 ≤ a`, `b ≤ (4 * m) ^ 20`,
`3 ^ a < 2 ^ b`, and `M * 2 ^ b ≤ (M + 1) * 3 ^ a`. -/
private theorem exists_approx_quant (hrhin : Collatz.S.S0035) (m : ℕ) (hm : 1 ≤ m) :
    ∃ a b : ℕ, 1 ≤ a ∧ b ≤ (4 * m) ^ 20 ∧ 3 ^ a < 2 ^ b ∧
      (3 * m) * 2 ^ b ≤ (3 * m + 1) * 3 ^ a := by
  set M := 3 * m
  have hM : 1 ≤ M := by omega
  let f : ℕ → ℕ := fun i => bitLen (3 ^ i)
  let bucket : ℕ → ℕ := fun i => (M * (3 ^ i - 2 ^ f i)) / 2 ^ f i
  have hf : ∀ i, 2 ^ f i ≤ 3 ^ i ∧ 3 ^ i < 2 ^ (f i + 1) :=
    fun i => bitLen_spec (3 ^ i) (Nat.one_le_pow i 3 (by omega))
  have hmaps : ∀ i ∈ Finset.range (M + 1), bucket i ∈ Finset.range M := by
    intro i _
    rw [Finset.mem_range]
    have hfi := hf i
    have hlt : M * (3 ^ i - 2 ^ f i) < M * 2 ^ f i := by
      have : 3 ^ i - 2 ^ f i < 2 ^ f i := by
        have : 2 ^ (f i + 1) = 2 * 2 ^ f i := by rw [pow_succ]; ring
        omega
      exact Nat.mul_lt_mul_of_pos_left this hM
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm (2 ^ f i) M]; exact hlt)
  have hcard : (Finset.range M).card < (Finset.range (M + 1)).card := by simp
  obtain ⟨i1, hi1, i2, hi2, hne, heq_b⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  rw [Finset.mem_range] at hi1 hi2
  have hij : ∃ i j, i < j ∧ j ≤ M ∧ bucket i = bucket j := by
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact ⟨i1, i2, h, by omega, heq_b⟩
    · exact ⟨i2, i1, h, by omega, heq_b.symm⟩
  obtain ⟨i, j, hlt_ij, hj_le_M, hbeq⟩ := hij
  set t := bucket i
  have hbounds : ∀ u, bucket u = t →
      (M + t) * 2 ^ f u ≤ M * 3 ^ u ∧ M * 3 ^ u < (M + t + 1) * 2 ^ f u := by
    intro u hu
    have hfu := hf u
    have hpos : 0 < 2 ^ f u := by positivity
    have hdiv_le : t * 2 ^ f u ≤ M * (3 ^ u - 2 ^ f u) := by
      rw [← hu]
      exact Nat.div_mul_le_self _ _
    have hdiv_lt : M * (3 ^ u - 2 ^ f u) < (t + 1) * 2 ^ f u := by
      have hdm := Nat.div_add_mod (M * (3 ^ u - 2 ^ f u)) (2 ^ f u)
      have hmod := Nat.mod_lt (M * (3 ^ u - 2 ^ f u)) hpos
      have hqu : M * (3 ^ u - 2 ^ f u) / 2 ^ f u = t := hu
      rw [hqu] at hdm
      nlinarith
    have hsub : M * (3 ^ u - 2 ^ f u) + M * 2 ^ f u = M * 3 ^ u := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hfu.1]
    constructor <;> nlinarith
  have hi_b := hbounds i rfl
  have hj_b := hbounds j hbeq.symm
  have hfi_le_fj : f i ≤ f j := by
    have h3lt : 3 ^ i < 3 ^ j := Nat.pow_lt_pow_right (by omega) hlt_ij
    have h1 := (hf i).1
    have h2 := (hf j).2
    by_contra hgt
    have : 2 ^ (f j + 1) ≤ 2 ^ f i := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  set a0 := j - i
  set b0 := f j - f i
  have ha0 : 1 ≤ a0 := by omega
  have ha0_le : a0 ≤ M := by omega
  have hj_eq : j = i + a0 := by omega
  have hfj_eq : f j = f i + b0 := by omega
  have hb0_le : b0 ≤ 2 * a0 := by
    have h1 : 2 ^ f j ≤ 3 ^ j := (hf j).1
    have h2 : 3 ^ i < 2 ^ (f i + 1) := (hf i).2
    have h3 : 3 ^ a0 ≤ 4 ^ a0 := Nat.pow_le_pow_left (by omega) a0
    have h4 : 4 ^ a0 = 2 ^ (2 * a0) := by
      calc 4 ^ a0 = (2 ^ 2) ^ a0 := by norm_num
        _ = 2 ^ (2 * a0) := by rw [← pow_mul]
    have hpow : 2 ^ (f i + b0) < 2 ^ (f i + 2 * a0 + 1) := by
      rw [← hfj_eq]
      calc 2 ^ f j ≤ 3 ^ j := h1
        _ = 3 ^ i * 3 ^ a0 := by rw [hj_eq, pow_add]
        _ < 2 ^ (f i + 1) * 4 ^ a0 := Nat.mul_lt_mul_of_lt_of_le h2 h3 (by positivity)
        _ = 2 ^ (f i + 2 * a0 + 1) := by rw [h4, ← pow_add]; congr 1; omega
    by_contra hgt
    have : 2 ^ (f i + 2 * a0 + 1) ≤ 2 ^ (f i + b0) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hne_pow := three_pow_ne_two_pow (a := a0) (b := b0) ha0
  rcases Nat.lt_or_gt_of_ne hne_pow with h3lt2 | h2lt3
  · refine ⟨a0, b0, ha0, ?_, h3lt2, ?_⟩
    · have hm20 : 1 ≤ m ^ 19 := Nat.one_le_pow 19 m hm
      have h4_20 : 6 ≤ 4 ^ 20 := by norm_num
      calc b0 ≤ 2 * a0 := hb0_le
        _ ≤ 6 * m := by omega
        _ = 6 * (m * 1) := by ring
        _ ≤ 4 ^ 20 * (m * m ^ 19) := Nat.mul_le_mul h4_20 (Nat.mul_le_mul_left m hm20)
        _ = (4 * m) ^ 20 := by rw [mul_pow]; ring
    · have hmul : (M + t) * 2 ^ f j * (M * 3 ^ i) < M * 3 ^ j * ((M + t + 1) * 2 ^ f i) :=
        Nat.mul_lt_mul_of_le_of_lt hj_b.1 hi_b.2 (by positivity)
      rw [hfj_eq, hj_eq, pow_add, pow_add] at hmul
      have hcancel : (M + t) * 2 ^ b0 * (M * 3 ^ i * 2 ^ f i) <
          (M + t + 1) * 3 ^ a0 * (M * 3 ^ i * 2 ^ f i) := by linarith
      have hred : (M + t) * 2 ^ b0 < (M + t + 1) * 3 ^ a0 :=
        Nat.lt_of_mul_lt_mul_right hcancel
      have ht_le : t * 3 ^ a0 ≤ t * 2 ^ b0 := Nat.mul_le_mul_left t h3lt2.le
      linarith
  · have hmul : (M + t) * 2 ^ f i * (M * 3 ^ j) < M * 3 ^ i * ((M + t + 1) * 2 ^ f j) :=
      Nat.mul_lt_mul_of_le_of_lt hi_b.1 hj_b.2 (by positivity)
    rw [hfj_eq, hj_eq, pow_add, pow_add] at hmul
    have hcancel : (M + t) * 3 ^ a0 * (M * 3 ^ i * 2 ^ f i) <
        (M + t + 1) * 2 ^ b0 * (M * 3 ^ i * 2 ^ f i) := by linarith
    have hred : (M + t) * 3 ^ a0 < (M + t + 1) * 2 ^ b0 :=
      Nat.lt_of_mul_lt_mul_right hcancel
    have ht_le : t * 2 ^ b0 ≤ t * 3 ^ a0 := Nat.mul_le_mul_left t h2lt3.le
    have hM3 : M * 3 ^ a0 < (M + 1) * 2 ^ b0 := by linarith
    have hex : ∃ s, 2 * (2 ^ b0) ^ s < (3 ^ a0) ^ s := by
      set x := 2 ^ b0
      have hx : 1 ≤ x := Nat.one_le_pow b0 2 (by omega)
      refine ⟨x + 1, ?_⟩
      have hbern := bern_nat x (x + 1)
      have hpow_le : (x + 1) ^ (x + 1) ≤ (3 ^ a0) ^ (x + 1) :=
        Nat.pow_le_pow_left (by omega) (x + 1)
      have hstrict : x * (2 * x ^ (x + 1)) < x * (3 ^ a0) ^ (x + 1) := by
        calc x * (2 * x ^ (x + 1))
            < (x + (x + 1)) * x ^ (x + 1) := by nlinarith [Nat.one_le_pow (x + 1) x hx]
          _ ≤ x * (x + 1) ^ (x + 1) := hbern
          _ ≤ x * (3 ^ a0) ^ (x + 1) := Nat.mul_le_mul_left x hpow_le
      exact Nat.lt_of_mul_lt_mul_left hstrict
    classical
    set s := Nat.find hex
    have hs_spec : 2 * (2 ^ b0) ^ s < (3 ^ a0) ^ s := Nat.find_spec hex
    have hs0 : s ≠ 0 := by
      intro h0
      rw [h0] at hs_spec
      simp at hs_spec
    have hs1 : s ≠ 1 := by
      intro h1
      rw [h1] at hs_spec
      simp only [pow_one] at hs_spec
      have hm1 : M * (2 * 2 ^ b0) < M * 3 ^ a0 := Nat.mul_lt_mul_of_pos_left hs_spec hM
      have hm2 : (M + 1) * 2 ^ b0 ≤ (2 * M) * 2 ^ b0 :=
        Nat.mul_le_mul_right (2 ^ b0) (by omega)
      have hm3 : M * (2 * 2 ^ b0) = (2 * M) * 2 ^ b0 := by ring
      omega
    set r := s - 1
    have hr : 1 ≤ r := by omega
    have hs_eq : s = r + 1 := by omega
    have hr_le : (3 ^ a0) ^ r ≤ 2 * (2 ^ b0) ^ r := by
      have hmin := Nat.find_min hex (show r < s by omega)
      omega
    have hb_bound : b0 * r + 1 ≤ (4 * m) ^ 20 := by
      set H := max b0 a0
      have hH_le : H ≤ 6 * m := by omega
      by_cases hH2 : 2 ≤ H
      · have hlo := rhin_log_lower hrhin hH2 h2lt3
        have hlog_le : (r : ℝ) * ((a0 : ℝ) * Real.log 3 - (b0 : ℝ) * Real.log 2) ≤ Real.log 2 := by
          have hl := Real.log_le_log (by positivity : (0 : ℝ) < ((3 ^ a0 : ℕ) : ℝ) ^ r)
            (show ((3 ^ a0 : ℕ) : ℝ) ^ r ≤ 2 * ((2 ^ b0 : ℕ) : ℝ) ^ r by exact_mod_cast hr_le)
          rw [Real.log_mul (by positivity) (by positivity)] at hl
          simp only [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hl
          linarith
        have hlog2_lt1 : Real.log 2 < 1 := by
          rw [Real.log_lt_iff_lt_exp (by norm_num)]
          linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
        have hHpos : (0 : ℝ) < (H : ℝ) ^ 14 := by positivity
        have hr_real : (r : ℝ) < (H : ℝ) ^ 14 := by
          have hmul_lo : (r : ℝ) * (1 / (H : ℝ) ^ 14) < 1 := by
            calc (r : ℝ) * (1 / (H : ℝ) ^ 14)
                ≤ (r : ℝ) * ((a0 : ℝ) * Real.log 3 - (b0 : ℝ) * Real.log 2) :=
                  mul_le_mul_of_nonneg_left hlo (by positivity)
              _ ≤ Real.log 2 := hlog_le
              _ < 1 := hlog2_lt1
          rw [mul_one_div, div_lt_one hHpos] at hmul_lo
          exact hmul_lo
        have hr_nat : r < H ^ 14 := by exact_mod_cast hr_real
        have h6m_pow : (6 * m) ^ 15 + 1 ≤ (4 * m) ^ 20 := by
          have hm15 : m ^ 15 ≤ m ^ 20 := Nat.pow_le_pow_right hm (by omega)
          have hm20 : 1 ≤ m ^ 20 := Nat.one_le_pow 20 m hm
          have hc : 6 ^ 15 + 1 ≤ 4 ^ 20 := by norm_num
          calc (6 * m) ^ 15 + 1 = 6 ^ 15 * m ^ 15 + 1 := by rw [mul_pow]
            _ ≤ 6 ^ 15 * m ^ 20 + m ^ 20 := Nat.add_le_add (Nat.mul_le_mul_left _ hm15) hm20
            _ = (6 ^ 15 + 1) * m ^ 20 := by ring
            _ ≤ 4 ^ 20 * m ^ 20 := Nat.mul_le_mul_right _ hc
            _ = (4 * m) ^ 20 := by rw [mul_pow]
        have hb0_le_H : b0 ≤ H := le_max_left b0 a0
        calc b0 * r + 1 ≤ H * H ^ 14 + 1 := by
              have : b0 * r ≤ H * H ^ 14 := Nat.mul_le_mul hb0_le_H hr_nat.le
              omega
          _ = H ^ 15 + 1 := by ring
          _ ≤ (6 * m) ^ 15 + 1 := by
              have := Nat.pow_le_pow_left hH_le 15
              omega
          _ ≤ (4 * m) ^ 20 := h6m_pow
      · have ha0_1 : a0 = 1 := by omega
        have hb0_le1 : b0 ≤ 1 := by omega
        have hs_le2 : s ≤ 2 := by
          apply Nat.find_min' hex
          rw [ha0_1]
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb0_le1 with h | h <;> simp [h]
        have hr1 : r = 1 := by omega
        have hm20 : 1 ≤ m ^ 20 := Nat.one_le_pow 20 m hm
        have h4_20 : 2 ≤ 4 ^ 20 := by norm_num
        calc b0 * r + 1 ≤ 2 := by rw [hr1]; omega
          _ = 2 * 1 := by ring
          _ ≤ 4 ^ 20 * m ^ 20 := Nat.mul_le_mul h4_20 hm20
          _ = (4 * m) ^ 20 := by rw [mul_pow]
    refine ⟨a0 * r, b0 * r + 1, Nat.mul_pos ha0 hr, hb_bound, ?_, ?_⟩
    · have hne2 := three_pow_ne_two_pow (a := a0 * r) (b := b0 * r + 1) (Nat.mul_pos ha0 hr)
      have hle2 : 3 ^ (a0 * r) ≤ 2 ^ (b0 * r + 1) := by
        rw [pow_mul, pow_succ, pow_mul, mul_comm]
        exact hr_le
      omega
    · rw [hs_eq] at hs_spec
      have h1 : M * (2 ^ (b0 * r + 1) * 2 ^ b0) = M * (2 * (2 ^ b0) ^ (r + 1)) := by
        rw [pow_succ (2 ^ b0) r, pow_succ 2 (b0 * r), pow_mul]
        ring
      have h2 : (3 ^ a0) ^ (r + 1) = 3 ^ (a0 * r) * 3 ^ a0 := by
        rw [pow_succ, pow_mul]
      have hlt_all : M * 2 ^ (b0 * r + 1) * 2 ^ b0 < (M + 1) * 3 ^ (a0 * r) * 2 ^ b0 := by
        calc M * 2 ^ (b0 * r + 1) * 2 ^ b0
            = M * (2 * (2 ^ b0) ^ (r + 1)) := by rw [mul_assoc, h1]
          _ < M * (3 ^ a0) ^ (r + 1) := Nat.mul_lt_mul_of_pos_left hs_spec hM
          _ = 3 ^ (a0 * r) * (M * 3 ^ a0) := by rw [h2]; ring
          _ < 3 ^ (a0 * r) * ((M + 1) * 2 ^ b0) := Nat.mul_lt_mul_of_pos_left hM3 (by positivity)
          _ = (M + 1) * 3 ^ (a0 * r) * 2 ^ b0 := by ring
      exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_right hlt_all)

/-- Every positive head has a coefficient crossing or a tight prefix within the bound.
This statement requires only positivity of the head. -/
theorem tight_or_short (m : ℕ) (hm : 0 < m) :
    (∃ k, k ≤ (4 * m) ^ 20 ∧ 3 ^ (oddCount T m k) < 2 ^ k) ∨
    (∃ k e : ℕ, 1 ≤ k ∧ k + e ≤ (4 * m) ^ 20 ∧
      3 ^ (oddCount T m k) < 2 ^ (k + e) ∧
      3 * m * 2 ^ (k + e) ≤ (3 * m + 1) * 3 ^ (oddCount T m k)) := by
  by_cases hshort : ∃ k, k ≤ (4 * m) ^ 20 ∧ 3 ^ oddCount T m k < 2 ^ k
  · exact Or.inl hshort
  obtain ⟨a, b, ha, hb, hgap, htight⟩ := exists_approx_quant Collatz.P.S0035 m hm
  have hbcoeff : 2 ^ b ≤ 3 ^ oddCount T m b :=
    Nat.le_of_not_gt (fun h => hshort ⟨b, hb, h⟩)
  have ha_le : a ≤ oddCount T m b := by
    by_contra! h
    have hpow := Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) h.le
    omega
  obtain ⟨k, hk, hcount⟩ := oddCount_attains m b a ha_le
  have hkpos : 1 ≤ k := by
    by_contra! h
    have hzero : k = 0 := by omega
    simp [hzero, oddCount] at hcount
    omega
  have he : k + (b - k) = b := Nat.add_sub_of_le hk
  exact Or.inr ⟨k, b - k, hkpos, by simpa only [he] using hb,
    by simpa only [he, hcount] using hgap, by simpa only [he, hcount] using htight⟩

end Collatz.P.S0142Aux

open Collatz.P.S0142Aux in
theorem Collatz.P.S0142 : Collatz.S.S0142 := by
  intro m hm _
  exact tight_or_short m hm
