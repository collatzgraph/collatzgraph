import Collatz.S.S0158
import Collatz.P.S0019

/-!
# Logarithmic density via overlapping first-passage windows

We use the uniform estimates in the proof of Proposition 1.11 in S0019
(T. Tao, "Almost all orbits of the Collatz map attain almost bounded values",
arXiv:1909.03562). Its displayed conclusion compares two endpoints. Here the
position of the second window varies continuously between them. This removes
the phase ambiguity when summing errors over successive powers of alpha.

In fact doubling invariance everywhere and T-invariance on sufficiently large
odd inputs suffice. This also covers the event that the orbit minimum is a given m.
-/

namespace Collatz.P.S0158Aux
open Collatz.P.S0019Aux
open Finset Real Filter
open scoped Classical Topology
noncomputable section

/-- A summable error on *overlapping* intervals of log scales forces convergence.
Comparing only the endpoints would still allow periodicity in log log x. -/
lemma scale_limit (f : ℝ → ℝ) {a c C : ℝ} (ha : 1 < a) (hc : 0 < c) (hC : 0 ≤ C)
    (h : ∀ᶠ t : ℝ in atTop, ∀ u, t ≤ u → u ≤ a*t → |f t - f u| ≤ C*t^(-c)) :
    ∃ d, Tendsto f atTop (𝓝 d) := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 h
  let q := a^(-c)
  have hq : q < 1 := rpow_lt_one_of_one_lt_of_neg ha (by linarith)
  let D := C / (1 - q)
  have hD : 0 ≤ D := div_nonneg hC (by linarith)
  have eq : C + D*q = D := by
    have hd : D * (1 - q) = C := div_mul_cancel₀ C (by linarith)
    linarith
  have chain (n : ℕ) (t u : ℝ) (ht : T ≤ t) (pt : 0 < t) (hu : t ≤ u)
      (last : u ≤ a^n*t) : |f t - f u| ≤ D*t^(-c) := by
    induction n generalizing t with
    | zero =>
      simp only [pow_zero, one_mul] at last
      rw [le_antisymm hu last, sub_self, abs_zero]
      exact mul_nonneg hD (rpow_nonneg (pt.trans_le hu).le _)
    | succ n ih =>
      have ht' : t ≤ a*t := le_mul_of_one_le_left pt.le ha.le
      have step : C*t^(-c) + D*(a*t)^(-c) = D*t^(-c) := by
        rw [Real.mul_rpow (by linarith : 0 ≤ a) pt.le, ← mul_assoc, ← add_mul, eq]
      by_cases hsmall : u ≤ a*t
      · exact (hT t ht u hu hsmall).trans
          ((le_add_of_nonneg_right (mul_nonneg hD (rpow_nonneg (pt.trans_le ht').le _))).trans_eq step)
      rw [pow_succ, mul_assoc] at last
      exact (abs_sub_le (f t) (f (a*t)) (f u)).trans
        ((add_le_add (hT t ht (a*t) ht' le_rfl)
          (ih (a*t) (ht.trans ht') (pt.trans_le ht') (le_of_not_ge hsmall) last)).trans_eq step)
  refine cauchy_map_iff_exists_tendsto.mp (Metric.cauchy_iff.mpr ⟨inferInstance, ?_⟩)
  intro ε hε
  have decay : Tendsto (fun t : ℝ => D*t^(-c)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hc).const_mul D
  obtain ⟨R, hR⟩ := eventually_atTop.1 (decay.eventually (gt_mem_nhds hε))
  let b := max (max T R) 1
  have close (t u : ℝ) (ht : b ≤ t) (hu : t ≤ u) : |f t - f u| < ε := by
    obtain ⟨⟨ht', hr⟩, ht1⟩ := (max_le_iff.mp ht).imp_left max_le_iff.mp
    have pos : 0 < t := by linarith
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (u/t) ha
    exact (chain n t u ht' pos hu ((div_lt_iff₀ pos).mp hn).le).trans_lt (hR t hr)
  refine ⟨f '' Set.Ici b, ?_, ?_⟩
  · exact Filter.mem_map.mpr (mem_of_superset (Ici_mem_atTop b)
      (fun t ht => Set.mem_image_of_mem f ht))
  rintro _ ⟨t,ht,rfl⟩ _ ⟨u,hu,rfl⟩
  rw [Real.dist_eq]
  rcases le_total t u with htu | hut
  · exact close t u ht htu
  rw [abs_sub_comm]
  exact close u t hu hut

-- Resolve a lemma in the proof of S0019 by its full Lean name. This local
-- syntax expands to an identifier only. All constants come from the import.
local macro:max "s19%" id:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `Collatz.P.S0019 (`Collatz.P.S0019Aux ++ id.getId))

def Doubles (A : ℕ → Prop) : Prop := ∀ n, 0 < n → (A (2*n) ↔ A n)
def Above (A : ℕ → Prop) (B : ℕ) : Prop := ∀ n, B < n → n % 2 = 1 → (A n ↔ A (T n))

lemma along_syr {A : ℕ → Prop} {B : ℕ} (hd : Doubles A) (ha : Above A B)
    {n : ℕ} (hn : B < n) (ho : n % 2 = 1) : A n ↔ A (syr n) := by
  have eq : 2 * T n = 3 * n + 1 := by
    unfold T
    rw [ite_eq_right (by omega)]
    omega
  have d (k : ℕ) (m : ℕ) (p : 0 < m) : A (2^k*m) ↔ A m := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_assoc]
      exact (hd _ (by positivity)).trans ih
  have decomp : 2^v2 (3*n+1)*syr n = 3*n+1 := Nat.ordProj_mul_ordCompl_eq_self _ 2
  have ps : 0 < syr n := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, mul_zero] at decomp
    omega
  have H := d (v2 (3*n+1)) (syr n) ps
  rw [decomp] at H
  have e := hd (T n) (by omega)
  rw [eq] at e
  exact (ha _ hn ho).trans (e.symm.trans H)

lemma along_pass {A : ℕ → Prop} {B : ℕ} (hd : Doubles A) (ha : Above A B)
    {x : ℝ} (hx : B ≤ x) {n : ℕ} (ho : n % 2 = 1) (hp : HasPass x n) :
    A n ↔ A (passLoc x n) := by
  have aux (j : ℕ) (hj : j ≤ Nat.find hp) : A n ↔ A (syr^[j] n) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have high : x < (syr^[j] n : ℝ) := lt_of_not_ge (Nat.find_min hp hj)
      have above : B < syr^[j] n := by exact_mod_cast hx.trans_lt high
      rw [Function.iterate_succ_apply']
      exact (ih (by omega)).trans (along_syr hd ha above (s19% t2_z ho j))
  rw [passLoc, dite_eq_left hp]
  exact aux _ le_rfl

abbrev win (y : ℝ) := logWin y (y^alpha)
def rate : ℝ := 1/25600
lemma rate_pos : 0 < rate := by norm_num [rate]

/-- Retain the free lower endpoint y in the last estimate of S0019,
Proposition 1.11. The reference value depends only on x and A. -/
lemma uniform_windows {A : ℕ → Prop} {B : ℕ} (hd : Doubles A) (ha : Above A B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x : ℝ in atTop, ∃ z : ℝ,
      ∀ y : ℝ, x^alpha ≤ y → y ≤ x^(alpha^2) →
        |logProb (win y) A - z| ≤ C * (log x)^(-rate) := by
  obtain ⟨S,hS,oscillation⟩ := prop_1_14 1 zero_lt_one
  let D : ℝ := 800000*S+4
  have pD : 0 ≤ D := by unfold D; positivity
  refine ⟨11 + 40000000 + 10*D + 40000, by positivity, ?_⟩
  filter_upwards [s19% t2_aT, tendsto_log_atTop.eventually (eventually_ge_atTop D),
    eventually_ge_atTop (B:ℝ), eventually_ge_atTop (1:ℝ)] with x hx hD hxB hx1
  let L := log x
  have pL : 0 < L := by change 0 < log x; exact lt_of_lt_of_le (by unfold D; positivity) hD
  have L1 : 1 ≤ L := by unfold L; apply le_trans _ hD; unfold D; linarith
  let q : ℝ := 2/log (4/3)
  let z := s19% t2_N x A
  refine ⟨q*z, ?_⟩
  intro y h₁ h₂
  have hy := s19% t2_aw hx h₁ h₂
  let I := s19% t2_o x y
  let a := ((alpha-1)/2)*log y
  have ya : 1 < y := by
    have high : 1 < x := Real.log_pos_iff (by linarith) |>.mp pL
    exact (one_lt_rpow high (by norm_num [alpha] : 0 < alpha)).trans_le h₁
  have pa : 0 < a := mul_pos (by norm_num [alpha]) (log_pos ya)
  have miss : |logProb (win y) A - logProb (win y) (fun n => A (passLoc x n))| ≤
      11 * L^(-rate) := by
    have pass : ∀ n ∈ win y, HasPass x n → (A n ↔ A (passLoc x n)) :=
      fun n hn hp => along_pass hd ha hxB (mem_filter.mp hn).2 hp
    exact (s19% t2_ae pass).trans ((s19% t2_ax hx hy).trans
      (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos pL
        (log_le_self (by linarith : 0 ≤ x)) (neg_nonpos.mpr rate_pos.le)) (by norm_num)))
  obtain ⟨⟨n,hn⟩,hc,h10⟩ := s19% t2_aW hx hy
  have hz : |z| ≤ 5 := (s19% t2_aD hx hS hD oscillation hy hn A).2
  have hratio : (I.card:ℝ)/a ≤ 10 := h10
  let g := s19% t2_h x A
  have approx : |logProb (win y) (fun n => A (passLoc x n)) - a⁻¹ * ∑ i ∈ I, g i| ≤
      40000000 * (L^(4/5:ℝ)/L) := s19% t2_aV hx hy A
  have mean : |a⁻¹ * ∑ i ∈ I, g i - (I.card/a)*z| ≤ 10*D*L⁻¹ := by
    have sumle : |∑ i ∈ I, (g i - z)| ≤ I.card * (D*L⁻¹) := by
      apply (abs_sum_le_sum_abs _ _).trans
      exact s19% t2_t (fun i hi => (s19% t2_aD hx hS hD oscillation hy hi A).1)
    rw [show a⁻¹ * ∑ i ∈ I, g i - (I.card/a)*z = a⁻¹ * ∑ i ∈ I, (g i - z) by
          rw [sum_sub_distrib, sum_const, nsmul_eq_mul]; ring,
        abs_mul, abs_of_pos (inv_pos.mpr pa)]
    calc
      _ ≤ a⁻¹ * (I.card * (D*L⁻¹)) := mul_le_mul_of_nonneg_left sumle (by positivity)
      _ = (I.card/a) * (D*L⁻¹) := by ring
      _ ≤ 10 * (D*L⁻¹) := mul_le_mul_of_nonneg_right hratio (by positivity)
      _ = _ := by ring
  have bias : |(I.card/a)*z - q*z| ≤ 40000 * (L^(4/5:ℝ)/L) := by
    rw [← sub_mul, abs_mul]
    exact (mul_le_mul hc hz (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have frac : L^(4/5:ℝ)/L ≤ L^(-rate) := by
    rw [← Real.rpow_sub_one pL.ne']
    exact rpow_le_rpow_of_exponent_le L1 (by norm_num [rate])
  have inv : L⁻¹ ≤ L^(-rate) := by
    rw [← Real.rpow_neg_one]
    exact rpow_le_rpow_of_exponent_le L1 (by norm_num [rate])
  apply (abs_sub_le _ (logProb (win y) (fun n => A (passLoc x n))) _).trans
  apply (add_le_add miss ((abs_sub_le _ (a⁻¹ * ∑ i ∈ I, g i) _).trans
    (add_le_add approx ((abs_sub_le _ ((I.card/a)*z) _).trans (add_le_add mean bias))))).trans
  change _ ≤ (11 + 40000000 + 10*D + 40000) * L^(-rate)
  linarith only [frac, mul_le_mul_of_nonneg_left inv pD]

lemma window_limit {A : ℕ → Prop} {B : ℕ} (hd : Doubles A) (ha : Above A B) :
    ∃ d, Tendsto (fun y : ℝ => logProb (win y) A) atTop (𝓝 d) := by
  obtain ⟨C,hC,H⟩ := uniform_windows hd ha
  let f (t : ℝ) := logProb (win ((exp t)^alpha)) A
  have a1 : 1 < alpha := by norm_num [alpha]
  have pa : 0 < alpha := zero_lt_one.trans a1
  have step : ∀ᶠ t : ℝ in atTop, ∀ u, t ≤ u → u ≤ alpha*t →
      |f t - f u| ≤ (2*C)*t^(-rate) := by
    filter_upwards [tendsto_exp_atTop.eventually H] with t ht
    obtain ⟨z,hz⟩ := ht
    intro u tu ut
    have inside (v : ℝ) (tv : t ≤ v) (vt : v ≤ alpha*t) :
        |f v - z| ≤ C*t^(-rate) := by
      have b : exp v ≤ (exp t)^alpha := by
        rw [← log_le_log_iff (exp_pos v) (rpow_pos_of_pos (exp_pos _) _),
          log_rpow (exp_pos _), log_exp, log_exp]
        exact vt
      have b' : (exp v)^alpha ≤ (exp t)^(alpha^2) := by
        rw [sq, Real.rpow_mul (exp_pos _).le]
        exact rpow_le_rpow (exp_pos _).le b pa.le
      have d := hz ((exp v)^alpha) (rpow_le_rpow (exp_pos _).le
        (exp_le_exp.mpr tv) pa.le) b'
      rwa [log_exp] at d
    have l := inside t le_rfl (tu.trans ut)
    have r := inside u tu ut
    rw [abs_sub_comm] at r
    exact (abs_sub_le _ z _).trans ((add_le_add l r).trans_eq (by ring))
  obtain ⟨d,h⟩ := scale_limit f a1 rate_pos (by positivity) step
  refine ⟨d, ?_⟩
  have lim := h.comp (tendsto_log_atTop.comp (tendsto_rpow_atTop (inv_pos.mpr pa)))
  apply lim.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
  simp only [Function.comp_apply, f, exp_log (rpow_pos_of_pos hy _),
    rpow_inv_rpow hy.le pa.ne']


def odds (x : ℕ) := (Icc 1 x).filter (fun n => n % 2 = 1)
def wt (n : ℕ) : ℝ := (n : ℝ)⁻¹
def err (A : ℕ → Prop) (d : ℝ) (n : ℕ) : ℝ :=
  (if A n then wt n else 0) - d * wt n

/-- Split off the last full window, assigning an integral lower endpoint to it. -/
lemma odd_split (f : ℕ → ℝ) (x : ℕ) (y : ℝ) (hy : 0 < y) (hyx : y ≤ x) :
    ∑ n ∈ odds x, f n =
    ∑ n ∈ odds (⌈y⌉₊ - 1), f n + ∑ n ∈ logWin y x, f n := by
  have h1 := Nat.ceil_pos.mpr hy
  have hx := Nat.ceil_le.mpr hyx
  have h := sum_Ico_consecutive (fun n : ℕ => if n % 2 = 1 then f n else 0)
    (show 1 ≤ ⌈y⌉₊ by omega) (show ⌈y⌉₊ ≤ x+1 by omega)
  rw [show Ico 1 ⌈y⌉₊ = Icc 1 (⌈y⌉₊ - 1) by
    rw [← Ico_add_one_right_eq_Icc, show ⌈y⌉₊ - 1 + 1 = ⌈y⌉₊ by omega],
    Ico_add_one_right_eq_Icc, Ico_add_one_right_eq_Icc] at h
  simpa only [odds, logWin, Nat.floor_natCast, sum_filter] using h.symm

/-- The invariant weight of the even part of a prefix is half that of a
shorter full prefix. -/
lemma parity_split (f : ℕ → ℝ) (hf : ∀ n, 0 < n → f (2*n) = f n / 2) (x : ℕ) :
    ∑ n ∈ Icc 1 x, f n =
      ∑ n ∈ odds x, f n + (∑ n ∈ Icc 1 (x/2), f n) / 2 := by
  rw [← sum_filter_add_sum_filter_not (Icc 1 x) (fun n => n % 2 = 1) f, sum_div]
  congr 1
  symm
  refine sum_bij (fun i _ => 2*i) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [mem_filter, mem_Icc] at *
    omega
  · intro i _ j _ h
    omega
  · intro j hj
    simp only [mem_filter, mem_Icc] at hj
    exact ⟨j / 2, mem_Icc.mpr (by omega), by omega⟩
  · intro i hi
    exact (hf i (mem_Icc.mp hi).1).symm

lemma wt_double (n : ℕ) (_ : 0 < n) : wt (2*n) = wt n / 2 := by
  simp [wt, mul_inv_rev, div_eq_mul_inv]

lemma wt_nn (n : ℕ) : 0 ≤ wt n := by
  unfold wt
  positivity

lemma weight_grows (b : ℝ) : ∃ N : ℕ, ∀ n ≥ N, b ≤ ∑ i ∈ Icc 1 n, wt i := by
  refine ⟨⌈exp b⌉₊, fun n hn => ?_⟩
  have hlog : b ≤ log ((n + 1 : ℕ) : ℝ) := by
    rw [← log_exp b]
    exact log_le_log (exp_pos _) (Nat.ceil_le.mp (hn.trans (Nat.le_succ _)))
  simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, wt]
    using hlog.trans (log_add_one_le_harmonic n)

lemma window_sum {A : ℕ → Prop} {d ε : ℝ} (S : Finset ℕ)
    (h : |logProb S A - d| ≤ ε) :
    |∑ n ∈ S, err A d n| ≤ ε * ∑ n ∈ S, wt n := by
  have hp : 0 ≤ logWeight S := sum_nonneg fun n _ => wt_nn n
  have eq : ∑ n ∈ S.filter A, wt n = logProb S A * logWeight S := by
    rcases eq_or_lt_of_le hp with hz | hz
    · rw [← hz, mul_zero]
      exact le_antisymm ((sum_le_sum_of_subset_of_nonneg (filter_subset A S)
        (fun n _ _ => wt_nn n)).trans_eq hz.symm) (sum_nonneg (fun n _ => wt_nn n))
    · exact (div_mul_cancel₀ _ hz.ne').symm
  simp only [err, sum_sub_distrib, ← Finset.mul_sum, ← sum_filter]
  change |(∑ n ∈ S.filter A, wt n) - d * logWeight S| ≤ ε * logWeight S
  rw [eq, ← sub_mul, abs_mul, abs_of_nonneg hp]
  exact mul_le_mul_of_nonneg_right h hp

lemma odd_bound (A : ℕ → Prop) (d : ℝ)
    (hd : Tendsto (fun y : ℝ => logProb (logWin y (y^alpha)) A) atTop (𝓝 d))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, |∑ i ∈ odds n, err A d i| ≤ M + ε * ∑ i ∈ odds n, wt i := by
  have ha : 1 < alpha := by norm_num [alpha]
  have pa : 0 < alpha := zero_lt_one.trans ha
  obtain ⟨Y, hY⟩ := Metric.tendsto_atTop.mp hd ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop (inv_pos.mpr pa)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually (eventually_ge_atTop Y))
  let M := ∑ i ∈ Icc 1 N, |err A d i|
  refine ⟨M, sum_nonneg (fun _ _ => abs_nonneg _), ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n ≤ N
    · have sub : odds n ⊆ Icc 1 N := by
        intro i hi
        obtain ⟨⟨hi1,hin⟩,_⟩ := (mem_filter.mp hi).imp_left mem_Icc.mp
        exact mem_Icc.mpr ⟨hi1, hin.trans h⟩
      exact (abs_sum_le_sum_abs _ _).trans
        ((sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => abs_nonneg _)).trans
          (le_add_of_nonneg_right (mul_nonneg hε.le (sum_nonneg (fun i _ => wt_nn i)))))
    let y := (n : ℝ)^alpha⁻¹
    have pn : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr (by omega)
    have py : 0 < y := rpow_pos_of_pos (by linarith) _
    have yn : y ≤ n := rpow_le_self_of_one_le pn (inv_le_one_of_one_le₀ ha.le)
    have ys : y^alpha = n := rpow_inv_rpow (by positivity) pa.ne'
    have jy : ⌈y⌉₊ - 1 < n := by
      have := Nat.ceil_le.mpr yn
      omega
    have hy : |logProb (logWin y n) A - d| ≤ ε := by
      have hy := hY y (hN n (by omega))
      rw [Real.dist_eq] at hy
      rw [ys] at hy
      exact hy.le
    rw [odd_split _ n y py yn, odd_split wt n y py yn]
    exact (abs_add_le _ _).trans
      ((add_le_add (ih _ jy) (window_sum _ hy)).trans_eq (by ring))

lemma all_bound (f : ℕ → ℝ) (hf : ∀ n, 0 < n → f (2*n) = f n / 2)
    {M ε : ℝ} (hM : 0 ≤ M)
    (h : ∀ n : ℕ, |∑ i ∈ odds n, f i| ≤ M + ε * ∑ i ∈ odds n, wt i) (n : ℕ) :
    |∑ i ∈ Icc 1 n, f i| ≤ 2*M + ε * ∑ i ∈ Icc 1 n, wt i := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst n
      simp [hM]
    have ih' := ih (n/2) (by omega)
    rw [parity_split f hf, parity_split wt wt_double]
    apply (abs_add_le _ _).trans
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [h n, ih']

lemma from_windows (A : ℕ → Prop) (hA : Doubles A)
    {d : ℝ} (hd : Tendsto (fun y : ℝ => logProb (logWin y (y^alpha)) A) atTop (𝓝 d))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ X : ℕ, ∀ x, X ≤ x →
      |(∑ n ∈ Icc 1 x, (if A n then (1 : ℝ) / n else 0))
          - d * ∑ n ∈ Icc 1 x, (1 : ℝ) / n| ≤ ε * ∑ n ∈ Icc 1 x, (1 : ℝ) / n := by
  obtain ⟨M, hM, h⟩ := odd_bound A d hd (ε/2) (by positivity)
  obtain ⟨N, hN⟩ := weight_grows (4*M/ε)
  have doubled (i : ℕ) (hi : 0 < i) : err A d (2*i) = err A d i / 2 := by
    have ae := hA i hi
    unfold err
    rw [wt_double i hi, ae]
    split <;> ring
  refine ⟨N, fun n hn => ?_⟩
  have H := all_bound _ doubled hM h n
  have small := (div_le_iff₀ hε).mp (hN n hn)
  have full : |∑ i ∈ Icc 1 n, err A d i| ≤ ε * ∑ i ∈ Icc 1 n, wt i := by
    linarith only [small,H]
  simpa only [err, wt, sum_sub_distrib, ← Finset.mul_sum, one_div] using full

/-- The orbit only needs to preserve the event up to its first passage. -/
theorem log_density {A : ℕ → Prop} {B : ℕ} (hd : Doubles A) (ha : Above A B) :
    ∃ d : ℝ, ∀ ε : ℝ, 0 < ε → ∃ X : ℕ, ∀ x, X ≤ x →
      |(∑ n ∈ Icc 1 x, (if A n then (1 : ℝ) / n else 0))
          - d * ∑ n ∈ Icc 1 x, (1 : ℝ) / n| ≤ ε * ∑ n ∈ Icc 1 x, (1 : ℝ) / n := by
  obtain ⟨d,hw⟩ := window_limit hd ha
  exact ⟨d, from_windows A hd hw⟩

/-- Application to the distribution of the minimum. Dropping the first
point is harmless if it exceeds the threshold or exceeds its successor. -/
lemma minimum_step (m n : ℕ) (h : m < n ∨ T n < n) :
    (Reaches T n m ∧ ∀ k, m ≤ T^[k] n) ↔
    (Reaches T (T n) m ∧ ∀ k, m ≤ T^[k] (T n)) := by
  constructor
  · rintro ⟨⟨j,hj⟩,hmin⟩
    refine ⟨?_, fun k => hmin (k+1)⟩
    cases j with
    | zero =>
      change n = m at hj
      have : m ≤ T n := hmin 1
      omega
    | succ j => exact ⟨j,hj⟩
  · rintro ⟨⟨j,hj⟩,hmin⟩
    refine ⟨⟨j+1,hj⟩, ?_⟩
    rintro (_ | k)
    · change m ≤ n
      have : m ≤ T n := hmin 0
      omega
    · exact hmin k

def minFibre (m n : ℕ) := Reaches T n m ∧ ∀ k, m ≤ T^[k] n

/-- Every fibre from S0157 has a logarithmic density. Its value for m > 1
is a separate question. -/
theorem minimum_density (m : ℕ) :
    ∃ d : ℝ, ∀ ε : ℝ, 0 < ε → ∃ X : ℕ, ∀ x, X ≤ x →
      |(∑ n ∈ Icc 1 x, (if minFibre m n then (1 : ℝ) / n else 0))
          - d * ∑ n ∈ Icc 1 x, (1 : ℝ) / n| ≤ ε * ∑ n ∈ Icc 1 x, (1 : ℝ) / n := by
  refine log_density (A := minFibre m) (B := m)
    ?_ (fun n hn _ => minimum_step m n (Or.inl hn))
  intro n hn
  have e : T (2*n) = n := by simp [T]
  simpa only [e, minFibre] using minimum_step m (2*n) (Or.inr (by omega))

end
end Collatz.P.S0158Aux

open Collatz.P.S0158Aux in
theorem Collatz.P.S0158 : Collatz.S.S0158 := by
  intro A hA
  refine log_density (B := 0) ?_ (fun n hn _ => hA n hn)
  intro n hn
  simpa [T] using hA (2*n) (by omega)
