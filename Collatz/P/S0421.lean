import Collatz.S.S0421
import Collatz.P.S0007
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
Use five Farey intervals. For an upper endpoint p/q with positive error
and the lower endpoint r/t, a < q+t forces k/a ≥ p/q. Unless equality
holds, integer separation forces a < 100q/966. This bound is small enough
to skip most of the intermediate fractions, even at the large partial
quotient 23. The analytic input is just S0007 and log(1+x) ≤ x.
-/

namespace Collatz.P.S0421Aux

open Real

private noncomputable def E (k a : ℕ) : ℝ := k * log 2 - a * log 3

-- The series trick for 4/3 and 9/8 is from S0008 and S0203.
set_option maxRecDepth 4096 in
private theorem logs :
    693147180559945309 / 10^18 ≤ log 2 ∧ log 2 ≤ 693147180559945310 / 10^18 ∧
    1098612288668109691 / 10^18 ≤ log 3 ∧ log 3 ≤ 1098612288668109692 / 10^18 := by
  have l := sum_range_le_log_div (x := 1 / 7) (by norm_num) (by norm_num) 12
  have u := log_div_le_sum_range_add (x := 1 / 7) (by norm_num) (by norm_num) 12
  have l' := sum_range_le_log_div (x := 1 / 17) (by norm_num) (by norm_num) 9
  have u' := log_div_le_sum_range_add (x := 1 / 17) (by norm_num) (by norm_num) 9
  norm_num [Finset.sum_range_succ] at l u l' u'
  have x : log ((4:ℝ)/3) = 2 * log 2 - log 3 := by
    rw [log_div (by norm_num) (by norm_num), show (4:ℝ) = 2^2 by norm_num, log_pow]
    norm_num
  have y : log ((9:ℝ)/8) = 2 * log 3 - 3 * log 2 := by
    rw [log_div (by norm_num) (by norm_num), show (9:ℝ) = 3^2 by norm_num,
      show (8:ℝ) = 2^3 by norm_num, log_pow, log_pow]
    norm_num
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [l,u,l',u',x,y]

private theorem estimate {a k n : ℕ} (hn : 0 < n) (hnk : 2 * k^2 ≤ n)
    (hc : 3^a < 2^k) (h : 2^k * n^a ≤ (3*n+1)^a) :
    0 < a ∧ 0 < E k a ∧ E k a * (3 * n) ≤ a ∧ (a:ℝ) * E k a < 1/14 := by
  have pos : 0 < E k a := by
    have b := log_lt_log (by positivity : (0:ℝ) < 3^a) (show (3:ℝ)^a < 2^k by exact_mod_cast hc)
    rw [log_pow, log_pow] at b
    exact sub_pos.mpr b
  have lim : E k a * (3 * n) ≤ a := by
    have logh := log_le_log (by positivity : (0:ℝ) < 2^k * (n:ℝ)^a)
      (show (2:ℝ)^k * (n:ℝ)^a ≤ (3*n+1)^a by exact_mod_cast h)
    rw [log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow] at logh
    have b : E k a ≤ (a:ℝ) * log ((3 * (n:ℝ) + 1) / (3*n)) := by
      rw [log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity)]
      unfold E
      linarith
    have u := log_le_sub_one_of_pos (show (0:ℝ) < (3 * (n:ℝ) + 1) / (3*n) by positivity)
    rw [← le_div_iff₀ (by positivity)]
    refine b.trans ?_
    apply le_trans (mul_le_mul_of_nonneg_left u (Nat.cast_nonneg a))
    field_simp
    linarith
  have ha : (0:ℝ) < a := lt_of_lt_of_le (by positivity) lim
  have hk : 19 * (a:ℝ) < 12 * k := by
    obtain ⟨_,u,l,_⟩ := logs
    have hd : 19 * log 2 < 12 * log 3 := by linarith
    unfold E at pos
    apply lt_of_mul_lt_mul_right _ (log_pos (by norm_num : (1:ℝ) < 2)).le
    linarith only [pos, mul_lt_mul_of_pos_left hd ha]
  have hn' : (2:ℝ) * k^2 ≤ n := by exact_mod_cast hnk
  have sc : 14 * (a:ℝ)^2 < 3 * n := by
    nlinarith only [hn', pow_lt_pow_left₀ hk (by positivity) (by decide : 2 ≠ 0), sq_nonneg (a:ℝ)]
  refine ⟨by exact_mod_cast ha, pos, lim, ?_⟩
  apply lt_of_mul_lt_mul_left _ ha.le
  linarith only [mul_lt_mul_of_pos_right sc pos,lim]

private theorem split_bound {k a : ℕ} (ha : 0 < a) (pos : 0 < E k a)
    (small : (a:ℝ) * E k a < 1/14) (p q r t : ℕ) (hq : 0 < q) (ht : 0 < t)
    (det : p*t = q*r+1) (cap : a < q+t) (up : 0 < E p q) (lo : E r t < 0) :
    (p*a = q*k ∧ q ≤ a) ∨ 966*a < 100*q := by
  have hl : 69/100 ≤ log 2 := by linarith only [logs.1]
  have sep : r*a < t*k := by
    have h : (r:ℝ)*a*log 2 < (t:ℝ)*k*log 2 := by
      unfold E at pos lo
      linarith only [mul_pos (Nat.cast_pos.mpr ht) pos, mul_neg_of_pos_of_neg (Nat.cast_pos.mpr ha) lo]
    exact_mod_cast lt_of_mul_lt_mul_right h (by linarith only [hl])
  have hs : (r:ℝ)*a + 1 ≤ t*k := by exact_mod_cast Nat.succ_le_of_lt sep
  have hd : (p:ℝ)*t*a = ((q:ℝ)*r+1)*a := by
    exact_mod_cast congrArg (fun x => x*a) det
  have x := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) q)
  rcases lt_trichotomy (p*a) (q*k) with h | h | h
  · have he : (p:ℝ)*a + 1 ≤ q*k := by exact_mod_cast Nat.succ_le_of_lt h
    have hgap : 69/100 ≤ (q:ℝ)*E k a := by
      unfold E at up ⊢
      linarith only [hl, mul_le_mul_of_nonneg_right he (show 0 ≤ log 2 by linarith only [hl]),
        mul_pos (Nat.cast_pos.mpr ha) up]
    have v : 966 * (a:ℝ) < 100 * q := by
      linarith only [mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg a),
        mul_lt_mul_of_pos_left small (Nat.cast_pos.mpr hq)]
    exact Or.inr (by exact_mod_cast v)
  · have he : (p:ℝ)*a = q*k := by exact_mod_cast h
    have v : (q:ℝ) ≤ a := by linarith only [x, hd, congrArg (fun z : ℝ => z * t) he]
    exact Or.inl ⟨h, by exact_mod_cast v⟩
  · have he : (q:ℝ)*k + 1 ≤ p*a := by exact_mod_cast Nat.succ_le_of_lt h
    have hm : (a:ℝ) < q + (t:ℝ) := by exact_mod_cast cap
    linarith only [hm,x,hd,mul_le_mul_of_nonneg_right he (Nat.cast_nonneg t)]

private theorem cut {k a : ℕ} (ha : 0 < a) (pos : 0 < E k a)
    (small : (a:ℝ) * E k a < 1/14) (p q r t : ℕ) (hq : 0 < q) (ht : 0 < t)
    (det : p*t = q*r+1) (cap : a < q+t) (up : 1/14 < (q:ℝ)*E p q) (lo : E r t < 0) :
    966*a < 100*q := by
  have hp : 0 < E p q := pos_of_mul_pos_right (lt_trans (by norm_num) up) (Nat.cast_nonneg q)
  rcases split_bound ha pos small p q r t hq ht det cap hp lo with ⟨h,hq'⟩ | lt
  · have he : (p:ℝ)*a = q*k := by exact_mod_cast h
    have hq'' : (q:ℝ) ≤ a := by exact_mod_cast hq'
    have eq : (q:ℝ)*E k a = (a:ℝ)*E p q := by
      unfold E
      rw [mul_sub, mul_sub, ← mul_assoc, ← he, mul_comm (p:ℝ), mul_assoc]
      ring
    linarith only [small, up, eq, mul_le_mul_of_nonneg_right hq'' pos.le,
      mul_le_mul_of_nonneg_right hq'' hp.le]
  · exact lt

set_option maxHeartbeats 800000 in
private theorem isolate {a k : ℕ} (ha : 0 < a) (pos : 0 < E k a)
    (small : (a:ℝ) * E k a < 1/14) (cap : a < 10781274) :
    301994*a = 190537*k := by
  obtain ⟨l,u,l',u'⟩ := logs
  rcases split_bound ha pos small 301994 190537 16785921 10590737 (by decide) (by decide)
      (by decide) cap (by unfold E; norm_num; linarith) (by unfold E; norm_num; linarith) with h|h
  · exact h.1
  have h₁ := cut ha pos small 24727 15601 50508 31867 (by decide) (by decide)
    (by decide) (by omega) (by unfold E; norm_num; linarith) (by unfold E; norm_num; linarith)
  have h₂ := cut ha pos small 1539 971 1054 665 (by decide) (by decide)
    (by decide) (by omega) (by unfold E; norm_num; linarith) (by unfold E; norm_num; linarith)
  have h₃ := cut ha pos small 149 94 84 53 (by decide) (by decide)
    (by decide) (by omega) (by unfold E; norm_num; linarith) (by unfold E; norm_num; linarith)
  have h₄ := cut ha pos small 8 5 19 12 (by decide) (by decide)
    (by decide) (by omega) (by unfold E; norm_num; linarith) (by unfold E; norm_num; linarith)
  omega

private theorem multiples {a k : ℕ} (ha : 0 < a) (ah : a < 571611)
    (h : 301994*a = 190537*k) :
    (k = 301994 ∧ a = 190537) ∨ (k = 603988 ∧ a = 381074) := by
  have cop : Nat.Coprime 190537 301994 := by decide
  obtain ⟨b, hb⟩ : 190537 ∣ a := cop.dvd_of_dvd_mul_left ⟨k, h⟩
  have hk : k = 301994 * b := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 190537)
    rw [← h, hb, Nat.mul_left_comm]
  have choices : ∀ j : ℕ, 0 < 190537 * j → 190537 * j < 571611 → j = 1 ∨ j = 2 := by
    intro j hj hj'
    clear h hb hk
    omega
  rw [hb] at ha ah
  rcases choices b ha ah with h₁ | h₂
  · rw [hb, hk, h₁]
    exact Or.inl ⟨rfl,rfl⟩
  · rw [hb, hk, h₂]
    exact Or.inr ⟨rfl,rfl⟩

private theorem finish {a k n : ℕ} (ha : 0 < a) (pos : 0 < E k a)
    (lim : E k a * (3 * n) ≤ a) (small : (a:ℝ) * E k a < 1/14)
    (h : 301994*a = 190537*k) :
    ((k = 301994 ∧ a = 190537) ∨ (k = 603988 ∧ a = 381074)) ∧ n < 985000000000 := by
  have he : 301994 * (a:ℝ) = 190537 * (k:ℝ) := by exact_mod_cast h
  have g : (a:ℝ) * (645/10^10) ≤ 190537 * E k a := by
    have u : 645/10^10 ≤ 301994*log 2 - 190537*log 3 := by
      linarith only [logs.1, logs.2.2.2]
    unfold E
    linarith only [mul_le_mul_of_nonneg_left u (Nat.cast_nonneg a),
      congrArg (fun z : ℝ => z * log 2) he]
  have ah : a < 571611 := by
    by_contra! high
    have b : (571611:ℝ) ≤ a := by exact_mod_cast high
    linarith only [small, b, g, mul_le_mul_of_nonneg_right b pos.le]
  have nh : n < 985000000000 := by
    by_contra! high
    have b : (985000000000:ℝ) ≤ n := by exact_mod_cast high
    linarith only [lim, g, mul_le_mul_of_nonneg_right b pos.le, (Nat.cast_pos (α:=ℝ)).mpr ha]
  exact ⟨multiples ha ah h, nh⟩

theorem result : Collatz.S.S0421 := by
  intro n k hn hnk cap hc nd
  have hn' : 0 < n := by omega
  obtain ⟨ha,pos,lim,small⟩ := estimate hn' hnk hc (Collatz.P.S0007 n k hn' nd)
  exact finish ha pos lim small (isolate ha pos small cap)

end Collatz.P.S0421Aux

theorem Collatz.P.S0421 : Collatz.S.S0421 := Collatz.P.S0421Aux.result
