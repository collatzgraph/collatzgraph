import Collatz.S.S0008
import Collatz.P.S0007
import Collatz.P.S0041
import Collatz.P.S0062
import Collatz.P.S0020
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.DiophantineApproximation.Basic

namespace Collatz.P.S0008Aux
open Collatz Real
/-- A non-dropping prefix can add at most a/(3n) to the logarithmic gap. -/
private theorem log_upper {n k a : ℕ} (hn : 0 < n)
    (h : 2 ^ k * n ^ a ≤ (3 * n + 1) ^ a) :
    k * Real.log 2 - a * Real.log 3 ≤ (a : ℝ) / (3 * n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hl := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ k * (n : ℝ) ^ a)
    (show (2 : ℝ) ^ k * (n : ℝ) ^ a ≤ (3 * n + 1 : ℝ) ^ a by exact_mod_cast h)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_pow] at hl
  have he := Real.log_le_sub_one_of_pos (by positivity : 0 < (3 * (n : ℝ) + 1) / (3 * n))
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) hn'.ne'] at he
  calc
    _ ≤ (a : ℝ) * (Real.log (3 * n + 1) - Real.log n - Real.log 3) := by linarith
    _ ≤ a * ((3 * (n : ℝ) + 1) / (3 * n) - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by field_simp; ring

set_option maxRecDepth 4096 in
private theorem log_certificates :
    91 / (704 * 2^60 : ℝ) <
      630118245525664765 * log 2 - 397560349370386783 * log 3 ∧
    6724555128221608268 * log 2 - 4242721909926539673 * log 3 < 0 := by
  have hl₁ := Real.sum_range_le_log_div (x := 1 / 7) (by norm_num) (by norm_num) 28
  have hu₁ := Real.log_div_le_sum_range_add (x := 1 / 7) (by norm_num) (by norm_num) 28
  have hl₂ := Real.sum_range_le_log_div (x := 1 / 17) (by norm_num) (by norm_num) 19
  have hu₂ := Real.log_div_le_sum_range_add (x := 1 / 17) (by norm_num) (by norm_num) 19
  norm_num [Finset.sum_range_succ] at hl₁ hu₁ hl₂ hu₂
  have h₁ : log ((4:ℝ)/3) = 2*log 2-log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (4:ℝ)=2^2 by norm_num,Real.log_pow]
    norm_num
  have h₂ : log ((9:ℝ)/8) = 2*log 3-3*log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (9:ℝ)=3^2 by norm_num,
      show (8:ℝ)=2^3 by norm_num,Real.log_pow,Real.log_pow]
    norm_num
  constructor <;> linarith only [hl₁,hu₁,hl₂,hu₂,h₁,h₂]

set_option maxRecDepth 4096 in
private theorem lattice (p a : ℕ) (hlo : 0 < (p:ℝ)*log 2 - (a:ℝ)*log 3)
    (hgap : (p:ℝ)*log 2 - (a:ℝ)*log 3 ≤ 91/(704*2^60:ℝ)) :
    7354673373747273033 ≤ p ∧ 4640282259296926456 ≤ a := by
  let u : ℤ := (p:ℤ)*4242721909926539673 - (a:ℤ)*6724555128221608268
  let v : ℤ := (a:ℤ)*630118245525664765 - (p:ℤ)*397560349370386783
  have hP : (p:ℤ) = u*630118245525664765 + v*6724555128221608268 := by dsimp [u,v]; ring
  have hA : (a:ℤ) = u*397560349370386783 + v*4242721909926539673 := by dsimp [u,v]; ring
  let E : ℝ := 630118245525664765 * log 2 - 397560349370386783 * log 3
  let F : ℝ := 6724555128221608268 * log 2 - 4242721909926539673 * log 3
  obtain ⟨hE,hF⟩ := log_certificates
  change 91/(704*2^60:ℝ) < E at hE
  change F < 0 at hF
  have hEpos : 0 < E := lt_trans (show (0:ℝ)<91/(704*2^60) by norm_num) hE
  have hrepr : (p:ℝ)*log 2 - (a:ℝ)*log 3 = (u:ℝ)*E + (v:ℝ)*F := by
    dsimp [u,v,E,F]; push_cast; ring
  rw [hrepr] at hlo hgap
  have hu : 1 ≤ u := by
    by_contra! hn
    have hun : (u:ℝ) ≤ 0 := by exact_mod_cast (show u ≤ 0 by omega)
    have hvp : (0:ℝ) ≤ v := by exact_mod_cast (show 0 ≤ v by omega)
    linarith [mul_nonpos_of_nonpos_of_nonneg hun hEpos.le, mul_nonpos_of_nonneg_of_nonpos hvp hF.le]
  have hv : 1 ≤ v := by
    by_contra! hn
    have hvn : (v:ℝ) ≤ 0 := by exact_mod_cast (show v ≤ 0 by omega)
    have hup : (1:ℝ) ≤ u := by exact_mod_cast hu
    linarith [mul_le_mul_of_nonneg_right hup hEpos.le, mul_nonneg_of_nonpos_of_nonpos hvn hF.le]
  change _ ∧ _ ≤ a
  omega

/-- The arithmetic obstruction supplied by a non-dropping orbit prefix. -/
structure Obstruction (n k a : ℕ) : Prop where
  positive : 0 < n
  length : 0 < k
  size : k^15 ≤ n
  gap : 3^a < 2^k
  product : 2^k * n^a ≤ (3*n+1)^a

private theorem counts {n k a : ℕ} (h : Obstruction n k a) : 0 < a ∧ a < k := by
  constructor
  · by_contra! ha
    obtain rfl : a=0 := by omega
    have hp := h.product
    have hg := h.gap
    simp only [pow_zero,mul_one] at hp hg
    omega
  · by_contra! ha
    exact h.gap.not_ge ((Nat.pow_le_pow_right (by decide) ha).trans
      (Nat.pow_le_pow_left (by decide : 2 ≤ 3) a))

private theorem gap_positive {n k a : ℕ} (h : Obstruction n k a) :
    0 < k*log 2-a*log 3 := by
  have hh : (3:ℝ)^a < 2^k := by exact_mod_cast h.gap
  have := Real.log_lt_log (by positivity) hh
  rw [Real.log_pow,Real.log_pow] at this
  linarith

private theorem past_31 {n k a : ℕ} (h : Obstruction n k a) : 31 < k := by
  by_contra! hk
  obtain ⟨ha,hal⟩ := counts h
  have hn := h.size
  have hnmax := Collatz.P.S0041 n a k h.positive (by omega) h.gap h.product
  have hk4 : k ≤ 4 := by
    by_contra! hb
    have h5 : (5:ℕ)^15 ≤ k^15 := Nat.pow_le_pow_left hb 15
    norm_num at h5
    omega
  have hpow : 2^k ≤ 16 := Nat.pow_le_pow_right (by decide) hk4
  have hsmall := Collatz.P.S0062 n a k h.positive h.gap h.product
  have hdiff : 1 ≤ 2^k-3^a := by have := h.gap; omega
  have h1 := Nat.mul_le_mul_left (3*n) hdiff
  have h2 := Nat.mul_le_mul (show a≤4 by omega) hpow
  have := Nat.pow_le_pow_left (show 2≤k by omega) 15
  omega

private theorem narrow_gap {n k a : ℕ} (h : Obstruction n k a) :
    k*log 2-a*log 3 ≤ 91/(704*2^60:ℝ) := by
  have hk := past_31 h
  have ha := (counts h).2
  have hh := log_upper h.positive h.product
  apply hh.trans
  apply (div_le_div_iff₀ (by have := h.positive; positivity) (by positivity)).2
  have hp : 32^14 ≤ k^14 := Nat.pow_le_pow_left hk 14
  have hb : a*(704*2^60) ≤ 91*(3*n) := calc
    _ ≤ k*(704*2^60) := Nat.mul_le_mul_right _ ha.le
    _ ≤ k*(91*3*32^14) := Nat.mul_le_mul_left _ (by decide)
    _ ≤ k*(91*3*k^14) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hp)
    _ = 91*(3*k^15) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h.size)
  exact_mod_cast hb

theorem large_exponents {n k a : ℕ} (h : Obstruction n k a) :
    7354673373747273033 ≤ k ∧ 4640282259296926456 ≤ a :=
  lattice k a (gap_positive h) (narrow_gap h)

theorem reduced_exponents {n r s c : ℕ} (h : Obstruction n (c*r) (c*s)) :
    7354673373747273033 ≤ r ∧ 4640282259296926456 ≤ s := by
  have hc : 0 < c := Nat.pos_of_mul_pos_right h.length
  have hr : (1:ℝ) ≤ c := by exact_mod_cast hc
  have hpos := gap_positive h
  have hu := narrow_gap h
  have he : ((c*r:ℕ):ℝ)*log 2-((c*s:ℕ):ℝ)*log 3 =
      c*((r:ℝ)*log 2-(s:ℝ)*log 3) := by push_cast; ring
  rw [he] at hpos hu
  have hpos' := pos_of_mul_pos_right hpos (by positivity)
  apply lattice r s hpos'
  have hb : (r:ℝ)*log 2-s*log 3 ≤ c*(r*log 2-s*log 3) := by
    simpa using mul_le_mul_of_nonneg_right hr hpos'.le
  exact hb.trans hu

theorem slope_error {n k a : ℕ} (h : Obstruction n k a) :
    0 < (k:ℝ)/a - log 3/log 2 ∧ (k:ℝ)/a - log 3/log 2 < 1/n := by
  have ha : (0:ℝ)<a := by exact_mod_cast (counts h).1
  have hn : (0:ℝ)<n := by exact_mod_cast h.positive
  have hl : 1 < 3 * log 2 := by linarith [Real.log_two_gt_d9]
  have ht : 0 < log 2 := by linarith
  have he : (k:ℝ)/a - log 3/log 2 = (k*log 2-a*log 3)/(a*log 2) := by
    field_simp
  rw [he]
  refine ⟨div_pos (gap_positive h) (by positivity),?_⟩
  calc
    _ ≤ (a/(3*(n:ℝ)))/(a*log 2) :=
      div_le_div_of_nonneg_right (log_upper h.positive h.product) (by positivity)
    _ = 1/(3*n*log 2) := by field_simp
    _ < _ := one_div_lt_one_div_of_lt hn (by nlinarith [mul_lt_mul_of_pos_left hl hn])

theorem upper_convergent {n k a : ℕ} (h : Obstruction n k a) :
    ∃ i, (k:ℚ)/a = (log 3/log 2).convergent i := by
  let q : ℚ := k/a
  have ha := (counts h).1
  have hdvd : q.den ∣ a := by
    apply Int.ofNat_dvd.mp
    simpa [q,Rat.divInt_eq_div] using Rat.den_dvd (k:ℤ) (a:ℤ)
  have hd := Nat.le_of_dvd ha hdvd
  have hq : (q:ℝ) = (k:ℝ)/a := by simp [q]
  obtain ⟨hlo,hu⟩ := slope_error h
  apply Real.exists_rat_eq_convergent (q:=q)
  rw [hq,abs_sub_comm,abs_of_pos hlo]
  apply hu.trans_le
  apply one_div_le_one_div_of_le (by exact mul_pos (by norm_num) (pow_pos (by exact_mod_cast q.pos) _))
  have hk := past_31 h
  have ha' := (counts h).2
  have hh : 2*q.den^2 ≤ n := calc
    _ ≤ 2*k^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ ≤ k^15 := by
      have : 2 ≤ k^13 := by
        exact (show 2 ≤ (2:ℕ)^13 by decide).trans (Nat.pow_le_pow_left (by omega) _)
      calc
        _ ≤ k^13*k^2 := Nat.mul_le_mul_right _ this
        _ = k^15 := by ring
    _ ≤ _ := h.size
  exact_mod_cast hh

theorem bounded {n k : ℕ} (hn : 2 ≤ n) (hk : 0 < k) (hsize : k^15 ≤ n)
    (hgap : 3^(oddCount T n k) < 2^k) (hbound : k < 7354673373747273033) :
    ∃ j ≤ k, T^[j] n < n := by
  by_contra! hf
  have hp := Collatz.P.S0007 n k (by omega) hf
  exact hbound.not_ge (large_exponents (Obstruction.mk (by omega) hk hsize hgap hp)).1

/-- Only one-sided errors at continued-fraction convergents remain. -/
theorem of_convergent_bound
    (hb : ∀ (k a i : ℕ), 7354673373747273033 ≤ k → 4640282259296926456 ≤ a →
      (k:ℚ)/a = (log 3/log 2).convergent i → log 3/log 2 < (k:ℝ)/a →
      1/(k:ℝ)^15 ≤ (k:ℝ)/a - log 3/log 2) : Collatz.S.S0008 := by
  intro n k hn hk hs hg
  by_contra! hstay
  let a := oddCount T n k
  have h : Obstruction n k a :=
    ⟨by omega,hk,hs,hg,Collatz.P.S0007 n k (by omega) hstay⟩
  obtain ⟨hl,ha⟩ := large_exponents h
  obtain ⟨i,hi⟩ := upper_convergent h
  obtain ⟨hp,he⟩ := slope_error h
  have hlow := hb k a i hl ha hi (by linarith)
  have hkpos : 0 < (k:ℝ) := by exact_mod_cast hk
  have hu : 1/(n:ℝ) ≤ 1/(k:ℝ)^15 := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hs)
  linarith

open Collatz.P.S0020Aux.CollatzMCycles.Diophantine

/-- A prime power in the upper half of [1,n] produces a carry in the
central binomial coefficient. This bounds the common Padé denominator. -/
private theorem half_lcm (n : ℕ) (hn : 2 ≤ n) :
    D n ∣ D ((n+1)/2) * n.choose (n/2) := by
  let m := (n+1)/2
  have hchoose := (Nat.choose_pos (show n/2 ≤ n by omega)).ne'
  rw [← Nat.factorization_prime_le_iff_dvd (D_ne_zero _) (mul_ne_zero (D_ne_zero _) hchoose)]
  intro p hp
  rw [Nat.factorization_lcmUpto n hp,Nat.factorization_mul (D_ne_zero _) hchoose,
    Finsupp.add_apply,Nat.factorization_lcmUpto _ hp]
  change Nat.log p n ≤ Nat.log p m + _
  by_cases he : Nat.log p n ≤ Nat.log p m
  · omega
  have hpn : p ≤ n := by by_contra! h; rw [Nat.log_of_lt h] at he; omega
  have hhalf := log_le_half n p hp hpn
  have hmono := Nat.log_mono_right (b:=p) (show n/2 ≤ m by dsimp [m]; omega)
  let e := Nat.log p n
  have hpowe : p^e ≤ n := Nat.pow_log_le_self p (by omega)
  have hmp : m < p^e := by
    by_contra! h
    exact he (Nat.le_log_of_pow_le hp.one_lt h)
  have hcarry : 1 ≤ (n.choose (n/2)).factorization p := by
    rw [Nat.factorization_choose hp (by omega) (Nat.lt_succ_self (Nat.log p n))]
    apply Finset.card_pos.mpr
    refine ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by dsimp [e]; omega, Nat.lt_succ_self _⟩,?_⟩⟩
    have hl : n/2 < p^e := by dsimp [m] at hmp; omega
    have hr : n-n/2 < p^e := by dsimp [m] at hmp; omega
    rw [Nat.mod_eq_of_lt hl,Nat.mod_eq_of_lt hr]
    omega
  omega

private theorem lcm_four (n : ℕ) : D n ≤ 4^n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hs : n < 2
    · interval_cases n <;> decide
    have h := Nat.le_of_dvd (Nat.mul_pos (D_pos _) (Nat.choose_pos (by omega : n/2≤n)))
      (half_lcm n (by omega))
    have hc : n.choose (n/2) ≤ 4^(n/2) := by
      have hb : n=(2*(n/2)) ∨ n=2*(n/2)+1 := by omega
      rcases hb with he | ho
      · calc
          _ ≤ 2^n := Nat.choose_le_two_pow _ _
          _ = 4^(n/2) := by nth_rw 1 [he]; rw [pow_mul]; rfl
      · calc
          _ = (2*(n/2)+1).choose (n/2) := by congr 1
          _ ≤ _ := Nat.choose_middle_le_pow _
    calc
      _ ≤ _ := h
      _ ≤ 4^((n+1)/2)*4^(n/2) := Nat.mul_le_mul (ih _ (by omega)) hc
      _ = 4^n := by rw [← pow_add,show (n+1)/2+n/2=n by omega]

/-- A uniform rational upper bound on the integrand over both logarithm intervals. -/
private theorem kernel_ratio (x : ℝ) (hl : 35 ≤ x) (hu : x ≤ 42) :
    |N1_real x| ≤ (1/240:ℝ)*(x*(70-x))^2 := by
  rw [N1_real_eq_y,denom_eq_y]
  let y := (x-35)^2
  change |y*(y-25)*(y-49)| ≤ (1/240:ℝ)*(1225-y)^2
  have hy : 0 ≤ y := sq_nonneg _
  have h49 : y ≤ 49 := by dsimp [y]; nlinarith
  have hd : (1225-y)^2 ≤ 1500625 := by nlinarith [mul_nonneg hy (show 0≤2450-y by linarith)]
  have hA := mul_nonneg (show 0 ≤ 10529-200*y by linarith) (sq_nonneg (3*y-32))
  have hB := mul_nonneg (show 0 ≤ 200*y+801 by linarith) (sq_nonneg (y-39))
  rw [abs_le]
  constructor
  · nlinarith only [hd,hB,hy]
  · nlinarith only [hd,hA,sq_nonneg (y-8),hy]

private theorem F_abs (s : ℕ) {x : ℝ} (hl : 35 ≤ x) (hu : x ≤ 42) :
    |F s x| ≤ (1/240:ℝ)^s/1176 := by
  have hd : 1176 ≤ x*(70-x) := by rw [denom_eq_y]; nlinarith
  have hdpos : 0 < x*(70-x) := by linarith
  have hr : |N1_real x|/(x*(70-x))^2 ≤ (1/240:ℝ) :=
    (div_le_iff₀ (by positivity)).mpr (kernel_ratio x hl hu)
  have h := pow_le_pow_left₀ (by positivity) hr s
  unfold F
  rw [abs_div,abs_pow,abs_pow,abs_of_pos hdpos,pow_succ,← div_div,pow_mul,← div_pow]
  exact div_le_div₀ (by positivity) h (by norm_num) hd

private theorem error_pair (s : ℕ) :
    |e1 s| + |e2 s| ≤ (4/15:ℝ)^s := by
  have bound (b : ℝ) (hl : 35 ≤ b) (hu : b ≤ 42) :
      |∫ x in (35:ℝ)..b, F s x| ≤ ((1/240:ℝ)^s/1176)*(b-35) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=(35:ℝ)) (b:=b)
      (f:=F s) (C:=(1/240:ℝ)^s/1176) (by
        intro x hx
        rw [Set.uIoc_of_le hl] at hx
        simpa only [Real.norm_eq_abs] using F_abs s hx.1.le (hx.2.trans hu))
    simpa [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hl),mul_comm] using h
  have hJ : |J1 s|+|J2 s| ≤ (1/70:ℝ)*(1/240:ℝ)^s := by
    have h₁ := bound 40 (by norm_num) (by norm_num)
    have h₂ := bound 42 (by norm_num) (by norm_num)
    unfold J1 J2
    linarith [show 0 ≤ (1/240:ℝ)^s by positivity]
  have hD : (D (2*s):ℝ) ≤ 16^s := by
    exact_mod_cast (show D (2*s) ≤ 16^s by simpa [pow_mul] using lcm_four (2*s))
  rw [e1_eq,e2_eq,abs_mul,abs_mul,abs_of_pos (D_scale_pos s),← mul_add]
  calc
    _ ≤ D_scale s*((1/70:ℝ)*(1/240:ℝ)^s) := mul_le_mul_of_nonneg_left hJ (D_scale_pos s).le
    _ ≤ (70*4^s*16^s)*((1/70:ℝ)*(1/240:ℝ)^s) := by unfold D_scale; gcongr
    _ = (4/15:ℝ)^s := by
      have he : (4:ℝ)^s*16^s*(1/240:ℝ)^s=(4/15:ℝ)^s := by rw [←mul_pow,←mul_pow]; norm_num
      linarith only [he]

private theorem error_budget {b s : ℕ} (h : 10*(b+2) ≤ 19*s) :
    (2:ℕ)^(b+2)*4^s ≤ 15^s := by
  have swap (v : ℕ) : (v^s)^10 = (v^10)^s := by rw [← pow_mul,← pow_mul,Nat.mul_comm s 10]
  apply (Nat.pow_le_pow_iff_left (by decide : 10 ≠ 0)).mp
  calc
    _ = 2^(10*(b+2))*(4^10)^s := by rw [mul_pow,swap,← pow_mul,Nat.mul_comm (b+2) 10]
    _ ≤ 2^(19*s)*(4^10)^s := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h)
    _ = (2^19*4^10)^s := by rw [pow_mul,mul_pow]
    _ ≤ (15^10)^s := Nat.pow_le_pow_left (by decide) _
    _ = _ := (swap 15).symm

private theorem impossible {n k a : ℕ} (h : Obstruction n k a) : False := by
  obtain ⟨ha,hak⟩ := counts h
  have hnk := h.size
  have hlarge := (large_exponents h).1
  let b := Nat.log 2 k
  have hb : 62 ≤ b := Nat.le_log_of_pow_le (by decide) (by omega : 2^62 ≤ k)
  let m := (10*(b+2)+18)/38
  let s := 2*m+1
  have hwidth : 10*(b+2) ≤ 19*s := by dsimp [s,m]; omega
  have hdegree : 24*s+7 ≤ 14*b := by dsimp [s,m]; omega
  have hcap := error_budget hwidth
  have hkp : k < 2^(b+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hscale : 2*a ≤ 2^(b+2) := by rw [show b+2=(b+1)+1 by omega,pow_succ]; omega
  have hnat : (2*a)*4^s ≤ 15^s := (Nat.mul_le_mul_right _ hscale).trans hcap
  have hreal : (2*(a:ℝ))*4^s ≤ 15^s := by exact_mod_cast hnat
  have hsmall : (a:ℝ)*(|e1 s|+|e2 s|) ≤ 1/2 := by
    apply (mul_le_mul_of_nonneg_left (error_pair s) (Nat.cast_nonneg a)).trans
    rw [div_pow,mul_div_assoc',div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hreal]
  let L := k-a
  have hsum : (a:ℝ)+(L:ℝ)=k := by dsimp [L]; rw [Nat.cast_sub hak.le]; ring
  have hpos := gap_positive h
  have hu := log_upper h.positive h.product
  have hn2 : 2 ≤ n := by
    have := Nat.pow_le_pow_left (show 2 ≤ k by omega) 15
    omega
  have haR : 0 < (a:ℝ) := by exact_mod_cast ha
  have hnR : (2:ℝ) ≤ n := by exact_mod_cast hn2
  have h₀ : 0 < ((a:ℝ)+L)*log 2-a*log 3 := by rwa [hsum]
  have h₁ : ((a:ℝ)+L)*log 2-a*log 3 < a/4 := by
    rw [hsum]
    exact hu.trans_lt (div_lt_div_of_pos_left haR (by norm_num) (by linarith))
  obtain ⟨hL1,hLK⟩ := L_pos_and_lt_K h₀ h₁
  rw [lambda_eq] at h₀
  have hbridge := bad_case_bound hL1 hLK (D_scale_pos s) (J1_pos s)
    (by linarith [(J1_sub_J2_bounds (show Odd s from ⟨m,rfl⟩)).1])
    (e1_eq s) (e2_eq s) h₀ hsmall
  have hmeasure := (measure_step_bound m).trans hbridge
  rw [← lambda_eq,hsum] at hmeasure
  have hpow : (2:ℝ)^(24*s+7) ≤ (k:ℝ)^14 := by
    have h₁ : (2:ℕ)^(24*s+7) ≤ 2^(14*b) := Nat.pow_le_pow_right (by decide) hdegree
    have h₂ : (2:ℕ)^(14*b) ≤ k^14 := by
      rw [Nat.mul_comm 14 b,pow_mul]
      exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) 14
    exact_mod_cast h₁.trans h₂
  have hlow : 1/(k:ℝ)^14 ≤ (k:ℝ)*log 2-a*log 3 := by
    apply le_trans _ hmeasure
    change 1/(k:ℝ)^14 ≤ (1/2:ℝ)^(24*s+7)
    rw [one_div_pow]
    exact one_div_le_one_div_of_le (by positivity) hpow
  have hkn : 0 < (k:ℝ) := by exact_mod_cast h.length
  have hbound := (div_le_div_iff₀ (by positivity) (by positivity)).mp (hlow.trans hu)
  have hsize : (k:ℝ)^15 ≤ n := by exact_mod_cast h.size
  have ha' : (a:ℝ) ≤ k := by exact_mod_cast hak.le
  have hmul := mul_le_mul_of_nonneg_right ha' (by positivity : 0 ≤ (k:ℝ)^14)
  nlinarith only [hbound,hsize,hmul,hnR]

end Collatz.P.S0008Aux

open Collatz Collatz.P.S0008Aux in
theorem Collatz.P.S0008 : Collatz.S.S0008 := by
  intro n k hn hk hs hg
  by_contra! hstay
  exact impossible (Obstruction.mk (by omega) hk hs hg (Collatz.P.S0007 n k (by omega) hstay))
