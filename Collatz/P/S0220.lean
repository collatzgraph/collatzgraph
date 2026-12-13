import Collatz.S.S0220
import Collatz.Known.Sol.T003
import Collatz.Known.Sol.T004
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A logarithmic bound for cycles with few descents

Rotate to a minimum and apply the three supplied estimates there.
The resulting bound is uniform for any fixed slope c with
c log(log₂ 3) < 1. The period need not be minimal.
-/

namespace Collatz.P.S0220Aux

open Collatz Collatz.Loop Real Finset

def turns (x p : ℕ) := ((range p).filter
    (fun i => T^[i] x % 2 = 0 ∧ T^[i + 1] x % 2 = 1)).card

lemma turns_add (x i j : ℕ) : turns x (i+j) = turns x i + turns (T^[i] x) j := by
  simp only [turns, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_range_add]
  congr 1
  apply sum_congr rfl
  intro a _
  rw [← Function.iterate_add_apply,← Function.iterate_add_apply,add_comm a i,
      add_comm (a+1) i,add_assoc]

private lemma step_bound (y j : ℕ) :
    T^[j] y ≤ 2^j * y ∧ (y ≤ 2 → T^[j] y ≤ 2) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply',T,pow_succ',mul_assoc]
    split <;> constructor <;> omega

/-- At a minimum we retain the complete period counts, even if p is
a multiple of a smaller period. We can recover x in at most p steps. -/
theorem rotate {x p : ℕ} (hx : 3 ≤ x) (hp : 0 < p) (cy : T^[p] x = x) :
    ∃ y, 3 ≤ y ∧ T^[p] y = y ∧ (∀ j, y ≤ T^[j] y) ∧
      oddCount T y p = oddCount T x p ∧ turns y p = turns x p ∧ x ≤ 2^p*y := by
  classical
  have ex : ∃ y, Reaches T x y := ⟨x,0,rfl⟩
  let y := Nat.find ex
  have e : ∃ i, T^[i] x = y := Nat.find_spec ex
  let i := Nat.find e
  have h : T^[i] x = y := Nat.find_spec e
  have hi : i ≤ p := by
    by_contra! lt
    have q : T^[i-p] x = y := by
      have w : T^[i-p+p] x = y := by rw [Nat.sub_add_cancel lt.le,h]
      rwa [Function.iterate_add_apply,cy] at w
    have r : i ≤ i-p := Nat.find_min' e q
    omega
  have back : T^[p-i] y = x := by
    rw [← h,← Function.iterate_add_apply,Nat.sub_add_cancel hi,cy]
  have high : 3 ≤ y := by
    by_contra! l
    have a := (step_bound y (p-i)).2 (by omega)
    omega
  have cp : T^[p] y = y := by
    rw [← h,← Function.iterate_add_apply,add_comm,Function.iterate_add_apply,cy]
  refine ⟨y,high,cp,fun j => Nat.find_min' ex ⟨j+i,by rw [Function.iterate_add_apply,h]⟩,?_,?_,?_⟩
  · have a := oddCount_add x i p
    rw [h,add_comm i p,oddCount_add x p i,cy] at a
    omega
  · have a := turns_add x i p
    rw [h,add_comm i p,turns_add x p i,cy] at a
    omega
  · exact back ▸ ((step_bound y (p-i)).1.trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))))

theorem minimum_bound (rhin : Collatz.S.S0035) {y p : ℕ} (hy : 0 < y) (hp : 2 ≤ p)
    (cy : T^[p] y = y) (low : ∀ j, y ≤ T^[j] y) : y < p^15 := by
  let a := oddCount T y p
  have ha : a ≤ p := by
    suffices ∀ k, oddCount T y k ≤ k from this p
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih => rw [oddCount]; omega
  have hy' : 0 < (y : ℝ) := by exact_mod_cast hy
  have hp' : 2 ≤ (p : ℝ) := by exact_mod_cast hp
  have ha' : (a : ℝ) ≤ p := by exact_mod_cast ha
  have hpos : 0 < (p : ℝ) * log 2 - a * log 3 := by
    have hpow : (3 : ℝ)^a < 2^p := by
      exact_mod_cast ((T003_proved.2 y p hy (by omega)).mp cy).1
    rw [sub_pos, ← log_pow, ← log_pow]
    exact log_lt_log (by positivity) hpow
  have hmax : max |(p : ℤ)| |-(a : ℤ)| = (p : ℤ) := by
    rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg p), abs_of_nonneg (Int.natCast_nonneg a)]
    exact max_eq_left (by exact_mod_cast ha)
  have hr := rhin 0 p (-(a : ℤ)) (by rw [hmax]; exact_mod_cast hp)
  rw [hmax] at hr
  push_cast at hr
  rw [zero_add, neg_mul, ← sub_eq_add_neg, abs_of_pos hpos] at hr
  have hg := growth_bound y y low p
  rw [cy] at hg
  have hg' : (2 : ℝ)^p * (y : ℝ)^a ≤ (3 * (y : ℝ) + 1)^a := by
    exact_mod_cast Nat.le_of_mul_le_mul_right hg hy
  have hl := log_le_log (by positivity) hg'
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow] at hl
  have he : log (3 * (y : ℝ) + 1) - (log 3 + log y) ≤ 1 / (3 * y) := by
    rw [← log_mul (by positivity) (by positivity), ← log_div (by positivity) (by positivity)]
    refine (log_le_sub_one_of_pos (by positivity)).trans ?_
    apply le_of_eq
    field_simp
    ring
  have hbound : 1 / (p : ℝ)^14 ≤ p / (3 * (y : ℝ)) := by
    calc
      1 / (p : ℝ)^14 = (p : ℝ) ^ (-((14 : ℕ) : ℝ)) := by
        rw [rpow_neg (by positivity), rpow_natCast, one_div]
      _ ≤ (p : ℝ) ^ (-(133 / 10 : ℝ)) :=
        rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ ≤ (p : ℝ) * log 2 - a * log 3 := hr
      _ ≤ a * (log (3 * (y : ℝ) + 1) - (log 3 + log y)) := by linarith only [hl]
      _ ≤ (a : ℝ) * (1 / (3 * y)) := mul_le_mul_of_nonneg_left he (by positivity)
      _ ≤ (p : ℝ) * (1 / (3 * y)) := mul_le_mul_of_nonneg_right ha' (by positivity)
      _ = _ := by rw [← mul_div_assoc, mul_one]
  have hp0 : 0 < (p : ℝ) := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_succ'] at hbound
  have h : (y : ℝ) < (p : ℝ)^15 := lt_of_lt_of_le (by linarith only [hy']) hbound
  exact_mod_cast h

/-- Two elementary logarithm estimates. -/
lemma delta_bounds :
    3/2 ≤ logb 2 3 ∧ log (logb 2 3) < 4606/10000 := by
  have lo : 3/2 ≤ logb 2 3 := (le_div_iff₀ (log_pos (by norm_num : (1:ℝ)<2))).mpr
    (by linarith only [log_three_gt_d9,log_two_lt_d9])
  have hi : logb 2 3 < 1585/1000 := (div_lt_iff₀ (log_pos (by norm_num : (1:ℝ)<2))).mpr
    (by linarith only [log_three_lt_d9,log_two_gt_d9])
  refine ⟨lo,(log_lt_iff_lt_exp (by linarith)).mpr (hi.trans_le ?_)⟩
  refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 4606/10000) 7)
  norm_num [Finset.sum_range_succ,Nat.factorial]

/-- K is the odd count, m the number of descents. -/
lemma log_estimate {y p K m : ℕ} (hk : 0 < K) (hp : p ≤ 2*K) (hy : y < p^15)
    (sharp : (logb 2 3 - 1) * (K:ℝ) ≤
          (logb 2 3 ^ m - 1) * logb 2 ((y:ℝ) + 1)) :
    log K ≤ (m:ℝ)*log (logb 2 3) + log 60 + log (1 + log K) := by
  have hk' : (1:ℝ) ≤ K := by exact_mod_cast hk
  have kp : 0 ≤ log K := log_nonneg hk'
  have u : (y:ℝ)+1 ≤ (2*K:ℝ)^15 := by
    exact_mod_cast (show y+1 ≤ (2*K)^15 from
      (Nat.succ_le_of_lt hy).trans (Nat.pow_le_pow_left hp _))
  have e := log_le_log (by positivity) u
  rw [log_pow,log_mul (by norm_num) (by positivity)] at e
  have tall : logb 2 ((y:ℝ)+1) ≤ 30*(1+log K) := by
    apply (div_le_iff₀ (log_pos (by norm_num : (1:ℝ)<2))).mpr
    norm_num only [Nat.cast_ofNat] at e
    linarith only [e, kp, log_two_gt_d9, mul_le_mul_of_nonneg_right log_two_gt_d9.le kp]
  have pos : 0 < logb 2 3 := by linarith [delta_bounds.1]
  have nonneg : 0 ≤ logb 2 ((y:ℝ)+1) :=
    div_nonneg (log_nonneg (by simp)) (log_nonneg (by norm_num))
  have est : (K:ℝ) ≤ logb 2 3 ^ m * 60 * (1+log K) := by
    linarith only [sharp, mul_le_mul_of_nonneg_right delta_bounds.1 (Nat.cast_nonneg K),
      mul_le_mul_of_nonneg_left tall (pow_nonneg pos.le m),nonneg]
  have z := log_le_log (by positivity) est
  rwa [log_mul (by positivity) (by positivity),log_mul (by positivity) (by norm_num),log_pow] at z

/-- Solve the self-referential bound on log K with a logarithmic
tangent of slope half the available margin. -/
theorem absorption (c : ℝ) (hc : c*log (logb 2 3) < 1) :
    ∃ M : ℕ, ∀ K m : ℕ, 0 < K →
      log K ≤ (m:ℝ)*log (logb 2 3) + log 60 + log (1+log K) →
      (m:ℝ) ≤ c*log K → K ≤ M := by
  let ε := (1-c*log (logb 2 3))/2
  have ep : 0<ε := by unfold ε; linarith
  obtain ⟨M,hM⟩ := exists_nat_gt (exp ((log 60 + ε - log ε)/ε))
  refine ⟨M,fun K m hK est few => ?_⟩
  have a := log_nonneg (show (1:ℝ) ≤ K by exact_mod_cast hK)
  have b := log_le_sub_one_of_pos (show 0 < ε*(1+log K) by positivity)
  rw [log_mul ep.ne' (by positivity)] at b
  have d := log_nonneg (show 1 ≤ logb 2 3 by linarith [delta_bounds.1])
  have g : log K ≤ (log 60 + ε - log ε)/ε := by
    rw [le_div_iff₀ ep]
    have t : ε+ε = 1-c*log (logb 2 3) := by unfold ε; ring
    linarith only [est,b,mul_le_mul_of_nonneg_right few d,
      congrArg (fun z : ℝ => z*log K) t]
  exact_mod_cast ((log_le_iff_le_exp (by positivity : (0:ℝ)<K)).mp g).trans hM.le

/-- For any fixed slope below the reciprocal of log(log₂ 3), the
elements of all cycles with that few descents form a bounded set. -/
theorem uniform (sharp : S.S0219) (rhin : S.S0035) (dense : S.S0004)
    (c : ℝ) (hc : c*log (logb 2 3) < 1) :
    ∃ B : ℕ, ∀ x p : ℕ, 3 ≤ x → 0 < p → T^[p] x = x →
      (turns x p:ℝ) ≤ c*log (oddCount T x p) → x ≤ B := by
  obtain ⟨M,hM⟩ := absorption c hc
  refine ⟨2^(2*M) * (2*M)^15,?_⟩
  intro x p hx hp cy few
  have p2 : 2 ≤ p := by
    by_contra! l
    rw [show p=1 by omega] at cy
    change T x=x at cy
    rw [T] at cy
    split at cy <;> omega
  have d : 5*p < 8*oddCount T x p := by
    by_contra! w
    have := dense x p (by omega) hp cy w
    omega
  obtain ⟨y,hy,cp,low,a,m,v⟩ := rotate hx hp cy
  have b := minimum_bound rhin (show 0<y by omega) p2 cp low
  have t := sharp y p hy hp cp
  change (logb 2 3-1)*(oddCount T y p:ℝ) ≤
    (logb 2 3 ^ turns y p - 1) * logb 2 ((y:ℝ)+1) at t
  rw [a,m] at t
  have est := log_estimate (by omega) (by omega) b t
  have h := hM (oddCount T x p) (turns x p) (by omega) est few
  have pm : p ≤ 2*M := by omega
  exact v.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) pm)
    (b.le.trans (Nat.pow_le_pow_left pm _)))

theorem slope_2171 : 2171/1000*log (logb 2 3) < 1 := by
  linarith only [delta_bounds.2]

end Collatz.P.S0220Aux

open Collatz Collatz.P.S0220Aux Real in
theorem Collatz.P.S0220 : Collatz.S.S0220 := by
  intro sharp rhin dense
  obtain ⟨B,h⟩ := uniform sharp rhin dense (2171/1000) slope_2171
  refine ⟨B,fun x p hx hp cy _ few => h x p hx hp cy ?_⟩
  change (turns x p:ℝ) < 2 * log (oddCount T x p) at few
  linarith only [few,Nat.cast_nonneg (α:=ℝ) (turns x p)]
