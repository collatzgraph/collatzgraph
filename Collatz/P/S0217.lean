import Collatz.S.S0217
import Collatz.P.S0212
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Density of minima for rational one-run cycles

The one-run formula from S0212 comes from the periodic parity word
correspondence in Lagarias, Acta Arith. 56 (1990), Thm. 2.1. We show the
minima of these cycles meet every positive open interval, even after
imposing any lower bound on the number of odd steps in the least period.
-/

namespace Collatz.P.S0217Aux
open Real Collatz.D Collatz.P.S0212Aux

private lemma separated {k : ℕ} (hk : 0 < k) (q : ℕ) :
    (k : ℝ) * log 2 ≠ q * log 3 := by
  intro h
  rw [← log_pow, ← log_pow] at h
  have he : (2 : ℝ)^k = 3^q := log_injOn_pos
    (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity)) h
  have e : (2 : ℕ)^k = 3^q := by exact_mod_cast he
  have a : Even ((2 : ℕ)^k) := Nat.even_pow.mpr ⟨even_two, hk.ne'⟩
  rw [e] at a
  have b : Odd ((3 : ℕ)^q) := (show Odd (3 : ℕ) by decide).pow
  rw [Nat.even_iff] at a
  rw [Nat.odd_iff] at b
  omega

/-- Dirichlet approximation with the required sign. A small negative gap
is turned around by taking a multiple and adding one more log 2. -/
private lemma small_gap {ε : ℝ} (hε : 0 < ε) :
    ∃ q k : ℕ, 0 < q ∧ 0 < k * log 2 - q * log 3 ∧ k * log 2 - q * log 3 < ε := by
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have h₃ : log 2 < log 3 := log_lt_log (by norm_num) (by norm_num)
  let d := min ε (log 2)
  have hd : 0 < d := lt_min hε h₂
  have hdε : d ≤ ε := min_le_left _ _
  have hd₂ : d ≤ log 2 := min_le_right _ _
  obtain ⟨n,hn⟩ := exists_nat_gt (log 2 / d)
  have hn' : 0 < n := by exact_mod_cast (lt_trans (div_pos h₂ hd) hn)
  have bound : 1 / ((n : ℝ) + 1) * log 2 < d := by
    rw [one_div, inv_mul_eq_div]
    exact (div_lt_iff₀ (by positivity)).mpr (by nlinarith [(div_lt_iff₀ hd).mp hn])
  obtain ⟨j,q,hq,_,herr⟩ := exists_int_int_abs_mul_sub_le (log 3 / log 2) hn'
  have hb := lt_of_le_of_lt (mul_le_mul_of_nonneg_right herr h₂.le) bound
  rw [← abs_of_pos h₂, ← abs_mul, abs_of_pos h₂, sub_mul, mul_assoc, div_mul_cancel₀ _ h₂.ne'] at hb
  obtain ⟨lo,hi⟩ := abs_lt.mp hb
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hj : (0 : ℝ) < j := by
    apply pos_of_mul_pos_left _ h₂.le
    nlinarith
  have hj' : 0 < j := by exact_mod_cast hj
  lift j to ℕ using hj'.le
  lift q to ℕ using hq.le
  push_cast at hi lo
  norm_cast at hq hj'
  rcases (separated hj' q).lt_or_gt with h|h
  · let δ := (q : ℝ) * log 3 - j * log 2
    have hδ : 0 < δ := sub_pos.mpr h
    have hδ' : δ < d := hi
    let m := ⌊log 2 / δ⌋₊
    have hm : 1 ≤ m := Nat.le_floor (by
      rw [Nat.cast_one, le_div_iff₀ hδ, one_mul]
      exact hδ'.le.trans hd₂)
    have a : (m : ℝ) * δ ≤ log 2 :=
      (le_div_iff₀ hδ).mp (Nat.floor_le (by positivity))
    have b : log 2 < ((m : ℝ)+1) * δ :=
      (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one _)
    refine ⟨m*q,m*j+1,by positivity,?_,?_⟩
    · apply sub_pos.mpr
      apply lt_of_le_of_ne _ (separated (Nat.succ_pos (m*j)) (m*q)).symm
      push_cast
      dsimp [δ] at a
      linarith
    · push_cast
      dsimp [δ] at b hδ'
      linarith
  · exact ⟨q,j,hq,sub_pos.mpr h,by linarith⟩

/-- A sufficiently small positive gap can be scaled into the interval,
with the scaling factor itself larger than the cutoff. -/
lemma gaps {l r : ℝ} (hl : 0 < l) (hr : l < r) (B : ℕ) :
    ∃ q k : ℕ, B < q ∧ l < k * log 2 - q * log 3 ∧ k * log 2 - q * log 3 < r := by
  obtain ⟨q,k,hq,hg,h⟩ := small_gap (lt_min (sub_pos.mpr hr)
    (div_pos hl (by positivity : 0 < (B : ℝ)+1)))
  let g := k * log 2 - q * log 3
  let n := ⌊l / g⌋₊
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp h
  have a : (n : ℝ) * g ≤ l := (le_div_iff₀ hg).mp (Nat.floor_le (div_pos hl hg).le)
  have b : l < ((n : ℝ) + 1) * g := (div_lt_iff₀ hg).mp (Nat.lt_floor_add_one _)
  have c : g * ((B : ℝ) + 1) < l := (lt_div_iff₀ (by positivity)).mp h₂
  have d : B ≤ n := Nat.le_floor ((le_div_iff₀ hg).mpr (by unfold g at c; nlinarith))
  refine ⟨(n+1)*q,(n+1)*k,lt_of_lt_of_le (Nat.lt_succ_of_le d)
    (Nat.le_mul_of_pos_right _ hq),?_⟩
  push_cast
  unfold g at a b
  constructor <;> linarith

/-- Work with 1 + 1/v and 1 + 1/w, for w the midpoint, leaving
enough room at the lower end for the (2/3)^q correction. -/
lemma in_interval {u v : ℝ} (hu : 0 < u) (hv : u < v) (B : ℕ) :
    ∃ q k : ℕ, B < q ∧ 3^q < (2 : ℕ)^k ∧
      u * ((2 : ℝ)^k - 3^q) < 3^q - 2^q ∧ 3^q - 2^q < v * ((2 : ℝ)^k - 3^q) := by
  let w := (u+v)/2
  have huw : u < w := by unfold w; linarith
  have hwv : w < v := by unfold w; linarith
  have hw : 0 < w := hu.trans huw
  have hv' := hu.trans hv
  obtain ⟨N,hN⟩ := exists_pow_lt_of_lt_one (div_pos (sub_pos.mpr huw) hw)
    (by norm_num : (2:ℝ)/3 < 1)
  have h₁ : 1 < 1+1/v := lt_add_of_pos_right _ (by positivity)
  have h₂ : 1+1/v < 1+1/w := by gcongr
  obtain ⟨q,k,hq,lo,hi⟩ := gaps (log_pos h₁)
    (log_lt_log (by positivity) h₂) (max B N)
  have eq : k * log 2 - q * log 3 = log ((2:ℝ)^k / 3^q) := by
    rw [log_div (by positivity) (by positivity), log_pow, log_pow]
  rw [eq, log_lt_log_iff (by positivity) (by positivity)] at lo hi
  have h₃ : (0 : ℝ) < 3^q := by positivity
  have h₄ : (3 : ℝ)^q < 2^k := (one_lt_div h₃).mp (h₁.trans lo)
  have a := (lt_div_iff₀ h₃).mp lo
  have b := (div_lt_iff₀ h₃).mp hi
  rw [add_mul, one_mul, one_div, inv_mul_eq_div] at a b
  have A := (div_lt_iff₀ hv').mp (lt_sub_iff_add_lt'.mpr a)
  have D := (lt_div_iff₀ hw).mp (sub_lt_iff_lt_add'.mpr b)
  have hNq : N ≤ q := (le_max_right _ _).trans hq.le
  have small := lt_of_le_of_lt
    (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num) hNq) hN
  rw [div_pow] at small
  have E := (div_lt_div_iff₀ h₃ hw).mp small
  refine ⟨q,k,(le_max_left _ _).trans_lt hq,by exact_mod_cast h₄,?_,?_⟩
  · have h₅ := mul_lt_mul_of_pos_left D hu
    apply lt_of_mul_lt_mul_right _ hw.le
    linarith
  · linarith [show (0:ℝ) < 2^q by positivity]

/-- This version of the parity-word argument only uses a cross product,
so it still works after cancelling all common factors of x and d. -/
lemma word {x d q k : ℕ} (hd : d%2 = 1) (hx : 0 < x) (hq : 0 < q) (hk : q < k)
    (eq : 3^q * (x+d) = 2^k * x + 2^q * d) :
    2^q ≤ x+d ∧ (T3d d)^[k] x = x ∧ oddCount (T3d d) x k = q ∧
      (∀ i, 0 < i → i < k → x < (T3d d)^[i] x) ∧
      ((Finset.range k).filter
        (fun i => (T3d d)^[i] x % 2 = 0 ∧ (T3d d)^[i+1] x % 2 = 1)) = {k-1} := by
  let r := k-q
  have qr : q+r = k := Nat.add_sub_of_le hk.le
  have cp : Nat.Coprime (2^q) (3^q) :=
    ((show Nat.Coprime 2 3 by decide).pow_left q).pow_right q
  have dv : 2^q ∣ x+d := by
    apply cp.dvd_of_dvd_mul_left
    rw [eq]
    exact dvd_add (dvd_mul_of_dvd_left (pow_dvd_pow 2 hk.le) x) (dvd_mul_right _ d)
  refine ⟨Nat.le_of_dvd (by omega) dv,?_⟩
  obtain ⟨c,hc⟩ := dv
  have top : (T3d d)^[q] x = 2^r * x := by
    have h := (rising hd hc q le_rfl).1
    rw [Nat.sub_self, pow_zero, one_mul] at h
    have e : 3^q*c = 2^r*x + d := by
      apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^q)
      rw [mul_left_comm, ← hc, eq, mul_add, ← mul_assoc, ← pow_add, qr]
    exact Nat.add_right_cancel (h.trans e)
  have fall := falling hx top (rising hd hc q le_rfl).2.1
  have last := fall r le_rfl
  rw [qr, Nat.sub_self, pow_zero, one_mul] at last
  refine ⟨last.1,last.2.1,?_,?_⟩
  · intro i hi hik
    by_cases h : i ≤ q
    · exact (rising hd hc i h).2.2.2 hi
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : q ≤ i)
    exact (fall j (by omega)).2.2 (by omega)
  have count (i : ℕ) (hi : i ≤ k) : oddCount (T3d d) x i = min i q := by
    by_cases h : i ≤ q
    · rw [min_eq_left h]
      exact (rising hd hc i h).2.1
    rw [min_eq_right (by omega : q ≤ i)]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : q ≤ i)
    exact (fall j (by omega)).2.1
  have parity (i : ℕ) (hi : i < k) :
      (T3d d)^[i] x % 2 = if i < q then 1 else 0 := by
    have h := count (i+1) hi
    rw [oddCount, count i hi.le] at h
    split <;> omega
  have first := parity 0 (by omega)
  simp [hq] at first
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
  constructor
  · rintro ⟨hi,a,b⟩
    by_contra h
    rw [parity i hi] at a
    rw [parity (i+1) (by omega)] at b
    split_ifs at a b
    omega
  · rintro rfl
    refine ⟨by omega,?_,?_⟩
    · rw [parity _ (by omega)]
      simp [show ¬ k-1 < q by omega]
    · rw [Nat.sub_add_cancel (by omega : 1 ≤ k),last.1,first]

/-- Clearing the reduced denominator recovers the same exact equation. -/
private lemma reduce {q k : ℕ} (hq : 0 < q) (cross : 3^q < (2:ℕ)^k)
    {u v : ℝ} (lo : u * ((2:ℝ)^k - 3^q) < 3^q - 2^q)
    (hi : 3^q - 2^q < v * ((2:ℝ)^k - 3^q)) :
    ∃ x d : ℕ, 0 < x ∧ d%2 = 1 ∧ d%3 ≠ 0 ∧ Nat.Coprime x d ∧
      u * d < x ∧ (x:ℝ) < v * d ∧ 3^q * (x+d) = 2^k * x + 2^q * d := by
  have h : (2 : ℕ)^q < 3^q := Nat.pow_lt_pow_left (by decide) hq.ne'
  have hk : 0 < k := by
    by_contra! he
    rw [show k = 0 by omega,pow_zero] at cross
    have : 0 < (3 : ℕ)^q := by positivity
    omega
  let a := 3^q - 2^q
  let b := 2^k - 3^q
  let g := Nat.gcd a b
  let x := a / g
  let d := b / g
  have ha : 0 < a := Nat.sub_pos_of_lt h
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ ha
  have hx : g*x = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have hd : g*d = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have db : d ∣ b := ⟨g,by rw [mul_comm,hd]⟩
  have h₂ : 2^k%2 = 0 := Nat.even_iff.mp (Nat.even_pow.mpr ⟨even_two,hk.ne'⟩)
  have h₃ : 3^q%2 = 1 := Nat.odd_iff.mp ((show Odd (3 : ℕ) by decide).pow)
  have h₄ : 3 ∣ 3^q := dvd_pow_self _ hq.ne'
  have h₅ : ¬ 3 ∣ 2^k := Nat.prime_three.coprime_iff_not_dvd.mp
    ((show Nat.Coprime 3 2 by decide).pow_right k)
  refine ⟨x,d,Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left _ _)) hg,?_,?_,
    Nat.coprime_div_gcd_div_gcd hg,?_,?_,?_⟩
  · by_contra hc
    have h₆ := Nat.mod_eq_zero_of_dvd (dvd_trans
      (show 2 ∣ d by omega) db)
    unfold b at h₆
    omega
  · intro hc
    apply h₅
    have h₆ := dvd_trans (Nat.dvd_of_mod_eq_zero hc) db
    simpa [b,Nat.sub_add_cancel cross.le] using dvd_add h₆ h₄
  · apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ g by positivity)
    rw [mul_left_comm, ← Nat.cast_mul, ← Nat.cast_mul, hx, hd]
    simpa [a,b,Nat.cast_sub h.le,Nat.cast_sub cross.le] using lo
  · apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ g by positivity)
    rw [mul_left_comm _ v, ← Nat.cast_mul, ← Nat.cast_mul, hx, hd]
    simpa [a,b,Nat.cast_sub h.le,Nat.cast_sub cross.le] using hi
  · have t : (2^k - 3^q) * x = (3^q - 2^q) * d := by
      change b*x = a*d
      rw [← hd, ← hx]
      ring
    rw [Nat.sub_mul,Nat.sub_mul] at t
    have a₁ := Nat.mul_le_mul_right x cross.le
    have a₂ := Nat.mul_le_mul_right d h.le
    rw [mul_add]
    omega

/-- Arbitrarily long one-run cycles have dense *reduced* rational minima.
The lower bound 2^q ≤ x+d holds for the reduced fraction as well, and
forces the denominator to grow exponentially for bounded minima. -/
theorem dense {u v : ℝ} (hu : 0 < u) (hv : u < v) (B : ℕ) :
    ∃ d x k : ℕ, d%2 = 1 ∧ d%3 ≠ 0 ∧ Nat.Coprime x d ∧
      u * d < x ∧ (x:ℝ) < v * d ∧ 0 < k ∧ (T3d d)^[k] x = x ∧
      (∀ i, 0 < i → i < k → x < (T3d d)^[i] x) ∧
      B < oddCount (T3d d) x k ∧ 2 ^ oddCount (T3d d) x k ≤ x+d ∧
      ((Finset.range k).filter
        (fun i => (T3d d)^[i] x % 2 = 0 ∧ (T3d d)^[i+1] x % 2 = 1)).card = 1 := by
  obtain ⟨q,k,hB,cross,lo,hi⟩ := in_interval hu hv B
  have hq : 0 < q := by omega
  have hk : q < k := by
    by_contra! h
    exact cross.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) h).trans
      (Nat.pow_le_pow_left (by decide) q))
  obtain ⟨x,d,hx,hd,hm,cp,a,b,eq⟩ := reduce hq cross lo hi
  obtain ⟨bound,ret,count,strict,localMin⟩ := word hd hx hq hk eq
  exact ⟨d,x,k,hd,hm,cp,a,b,by omega,ret,strict,by rw [count]; exact hB,
    by rw [count]; exact bound,by rw [localMin,Finset.card_singleton]⟩

end Collatz.P.S0217Aux

theorem Collatz.P.S0217 : Collatz.S.S0217 := by
  intro B
  obtain ⟨d,x,k,hd,hm,_,lo,_,hk,ret,_,count,_,localMin⟩ :=
    Collatz.P.S0217Aux.dense (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) < 3) B
  exact ⟨d,x,k,hd,hm,by exact_mod_cast lo.le,hk,ret,count,localMin⟩
