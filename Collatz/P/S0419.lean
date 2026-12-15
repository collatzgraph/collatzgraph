import Collatz.S.S0419
import Collatz.P.S0008
import Collatz.P.S0418
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
Two successive one-sided Diophantine bounds for a non-dropping prefix.

With at most 25 switches we get a < 118000000 by sharp telescoping and
S0008. The Farey pair with upper denominator 64497107 then puts n below
2^32. Telescoping again puts a below 10781274, so a different Farey pair
bounds n by 15510000 times the number of runs allowed. This argument does
not need any finite verification of stopping times.
-/

namespace Collatz.P.S0419Aux

open Real

-- As in S0421, use the two rapidly converging series for 4/3 and 9/8.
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

private noncomputable def E (k a : ℕ) : ℝ := k * log 2 - a * log 3

/-- Between the two rays, the least possible denominator is q+s.
On the upper side, both terms in the determinant identity are nonnegative. -/
private theorem sep (p q r s : ℕ) {k a : ℕ} (hs : 0 < s)
    (det : p*s = q*r + 1) (lo : E r s ≤ 0) (hi : 0 ≤ E p q)
    (pos : 0 < E k a) (cap : a < q+s) : E p q ≤ E k a := by
  have u : r*a+1 ≤ s*k := by
    by_contra! h
    have lt : s*k ≤ r*a := by omega
    have ll : (s:ℝ)*k ≤ (r:ℝ)*a := by exact_mod_cast lt
    have w := mul_pos ((Nat.cast_pos (α:=ℝ)).mpr hs) pos
    have z := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg a) lo
    unfold E at w z
    linarith only [w,z,mul_le_mul_of_nonneg_right ll (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))]
  have v : p*a ≤ q*k := by
    by_contra! h
    have h1 := Nat.mul_le_mul_left q u
    have h2 := Nat.mul_le_mul_left s (show q*k+1 ≤ p*a by omega)
    have h3 := congrArg (fun t : ℕ => t*a) det
    change p*s*a = (q*r+1)*a at h3
    linarith only [h1,h2,h3,cap]
  have u' : 1 ≤ (s:ℝ)*k - (r:ℝ)*a := by
    rw [le_sub_iff_add_le, add_comm]
    exact_mod_cast u
  have v' : 0 ≤ (q:ℝ)*k - (p:ℝ)*a := sub_nonneg.mpr (by exact_mod_cast v)
  have d : (p:ℝ)*s - (q:ℝ)*r = 1 := by
    rw [sub_eq_iff_eq_add, add_comm]
    exact_mod_cast det
  calc
    E p q ≤ ((s:ℝ)*k - (r:ℝ)*a) * E p q +
        ((q:ℝ)*k - (p:ℝ)*a) * (-E r s) :=
      le_add_of_le_of_nonneg (le_mul_of_one_le_left hi u') (mul_nonneg v' (neg_nonneg.mpr lo))
    _ = ((p:ℝ)*s - (q:ℝ)*r) * E k a := by unfold E; ring
    _ = E k a := by rw [d, one_mul]

private theorem coarse {k a : ℕ} (pos : 0 < E k a) (cap : a < 118000000) :
    1 / 125000000 ≤ E k a := by
  obtain ⟨l,u,l',u'⟩ := logs
  have low : E 85137581 53715833 ≤ 0 := by
    unfold E; push_cast; linarith only [u,l']
  have high : 1 / 125000000 ≤ E 102225496 64497107 := by
    unfold E; push_cast; linarith only [l,u']
  exact high.trans (sep 102225496 64497107 85137581 53715833 (by decide) (by decide) low
      ((by norm_num : (0:ℝ) ≤ 1 / 125000000).trans high) pos (by omega))

private theorem fine {k a : ℕ} (pos : 0 < E k a) (cap : a < 10781274) :
    1 / 15510000 ≤ E k a := by
  obtain ⟨l,u,l',u'⟩ := logs
  have low : E 16785921 10590737 ≤ 0 := by
    unfold E; push_cast; linarith only [u,l']
  have high : 1 / 15510000 ≤ E 301994 190537 := by
    unfold E; push_cast; linarith only [l,u']
  exact high.trans (sep 301994 190537 16785921 10590737 (by decide) (by decide) low
    ((by norm_num : (0:ℝ) ≤ 1 / 15510000).trans high) pos cap)

private theorem telescope {n a t : ℕ} (ht : t ≤ 26)
    (h : (logb 2 3 - 1) * (a:ℝ) ≤
      (logb 2 3 ^ t - 1) * logb 2 ((n:ℝ)+1)) :
    (a:ℝ) ≤ 274000 * logb 2 ((n:ℝ)+1) := by
  obtain ⟨l,u,l',u'⟩ := logs
  have L : 0 < log 2 := by linarith only [l]
  have b : 0 ≤ logb 2 ((n:ℝ)+1) :=
    Real.logb_nonneg (by norm_num) (by linarith only [Nat.cast_nonneg (α:=ℝ) n])
  have d : (19:ℝ)/12 ≤ logb 2 3 := by
    rw [logb, le_div_iff₀ L]; linarith only [u,l']
  have D : logb 2 3 ≤ (65:ℝ)/41 := by
    rw [logb, div_le_iff₀ L]; linarith only [l,u']
  have e : logb 2 3 ^ t ≤ 159800 := calc
    _ ≤ logb 2 3 ^ 26 := pow_le_pow_right₀ (by linarith only [d]) ht
    _ ≤ (65/41:ℝ)^26 := pow_le_pow_left₀ (by linarith only [d]) D _
    _ ≤ 159800 := by norm_num
  linarith only [h,b,mul_le_mul_of_nonneg_right d (Nat.cast_nonneg a),
    mul_le_mul_of_nonneg_right e b]

private theorem firstCap {a n : ℕ} (size : n + 1 ≤ (2*a)^15)
    (h : (a:ℝ) ≤ 274000 * logb 2 ((n:ℝ)+1)) : a < 118000000 := by
  by_contra! big
  have B : (118000000:ℝ) ≤ a := by exact_mod_cast big
  have pos : (0:ℝ) < 2*a := by linarith only [B]
  have U : (n:ℝ)+1 ≤ (2*(a:ℝ))^15 := by exact_mod_cast size
  have v := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) U
  rw [logb_pow] at v
  unfold logb at h v
  have L : (1/2:ℝ) ≤ log 2 := by linarith only [logs.1]
  have L' : 0 < log 2 := by linarith only [L]
  have w : (a:ℝ) ≤ 4110000 * (log (2*(a:ℝ)) / log 2) := by
    push_cast at v
    linarith only [h,v]
  rw [← mul_div_assoc, le_div_iff₀ L'] at w
  have t := log_le_sub_one_of_pos (div_pos pos (by norm_num : (0:ℝ)<2^27))
  rw [log_div pos.ne' (by norm_num), log_pow] at t
  push_cast at t
  have c := mul_le_mul_of_nonneg_left L
    (show 0 ≤ (a:ℝ)-4110000*27 by linarith only [B])
  linarith only [t,c,w,B]

private theorem nextCap {a n b : ℕ} (size : n < 2^b)
    (h : (a:ℝ) ≤ 274000 * logb 2 ((n:ℝ)+1)) : a ≤ 274000*b := by
  have U : (n:ℝ)+1 ≤ (2:ℝ)^b := by exact_mod_cast (show n+1 ≤ 2^b from size)
  have v := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) U
  rw [logb_pow, logb_self_eq_one (by norm_num), mul_one] at v
  have out : (a:ℝ) ≤ 274000*b := by linarith only [h,v]
  exact_mod_cast out

private theorem upper {a k n t c : ℕ} (hn : 0 < n) (hc : 0 < c)
    (run : E k a < (t:ℝ)/n) (low : 1/(c:ℝ) ≤ E k a) : n < c*t := by
  have x := (div_lt_div_iff₀ (by positivity) (by positivity)).mp (low.trans_lt run)
  rw [one_mul,mul_comm (t:ℝ)] at x
  exact_mod_cast x

private theorem length {n k a : ℕ} (hn : 0 < n)
    (h : 2^k * n^a ≤ (3*n+1)^a) : k ≤ 2*a := by
  have hpow : 2^k * n^a ≤ 2^(2*a) * n^a := calc
    _ ≤ (3*n+1)^a := h
    _ ≤ (2^2*n)^a := Nat.pow_le_pow_left (by omega) a
    _ = _ := by rw [mul_pow, pow_mul]
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (Nat.le_of_mul_le_mul_right hpow (by positivity))

-- A direct integer run estimate. Round odd values up to the next even
-- number. The only loss then occurs at even-to-odd transitions.
private def height (x : ℕ) : ℕ := x + x%2
private def extra (x : ℕ) : ℕ := if x%2 = 0 ∧ T x % 2 = 1 then 1 else 0
def turns (n k : ℕ) : ℕ :=
  ((Finset.range k).filter
    (fun i => T^[i] n % 2 = 0 ∧ T^[i+1] n % 2 = 1)).card

private theorem more (n k : ℕ) : turns n (k+1) = turns n k + extra (T^[k] n) := by
  unfold turns extra
  rw [Finset.range_add_one, Finset.filter_insert]
  simp only [Function.iterate_succ_apply']
  split <;> simp

private theorem charge (x n : ℕ) (hy : n ≤ T x) :
    2 * height (T x) * n ^ extra x ≤ 3 ^ (x%2) * height x * (n+1) ^ extra x := by
  rcases (show x%2 = 0 ∨ x%2 = 1 by omega) with e | o
  · have h : 2*T x = x := by simp [T,e]; omega
    rcases (show T x % 2 = 0 ∨ T x % 2 = 1 by omega) with a | b
    · simp [height,extra,e,a,h]
    · simp only [extra,e,b,and_self,ite_true,pow_one,height,pow_zero,one_mul,add_zero]
      calc
        _ = (2*T x)*n + 2*n := by ring
        _ ≤ x*n + x := by rw [h]; omega
        _ = _ := by ring
  · have h : 2*T x = 3*x+1 := by simp [T,o]; omega
    simp [height,extra,o]
    omega

private theorem budget (n k : ℕ) (nd : ∀ j, j ≤ k → n ≤ T^[j] n) :
    2 ^ k * height (T^[k] n) * n ^ turns n k ≤
      3 ^ oddCount T n k * (n+1) ^ (turns n k + 1) := by
  induction k with
  | zero =>
    have emp : turns n 0 = 0 := by
      unfold turns
      rw [Finset.range_zero, Finset.filter_empty, Finset.card_empty]
    simp [height,emp,oddCount]
    omega
  | succ k ih =>
    have b := ih (fun j hj => nd j (by omega))
    have h := nd (k+1) le_rfl
    rw [Function.iterate_succ_apply'] at h
    rw [Function.iterate_succ_apply', oddCount, more, pow_succ (2:ℕ), pow_add n]
    set x := T^[k] n
    set r := turns n k
    calc
      _ = (2^k * n^r) * (2 * height (T x) * n ^ extra x) := by ring
      _ ≤ (2^k * n^r) * (3 ^ (x%2) * height x * (n+1) ^ extra x) :=
        Nat.mul_le_mul_left _ (charge x n h)
      _ = (2^k * height x * n^r) * (3^(x%2) * (n+1)^extra x) := by ring
      _ ≤ (3 ^ oddCount T n k * (n+1) ^ (r+1)) * (3^(x%2) * (n+1)^extra x) :=
        Nat.mul_le_mul_right _ b
      _ = _ := by
        rw [pow_add (3:ℕ), show r + extra x + 1 = r+1 + extra x by omega,
          pow_add (n+1) (r+1)]
        ring

theorem product (n k : ℕ) (nd : ∀ j, j ≤ k → n ≤ T^[j] n) :
    2 ^ k * n ^ (turns n k + 1) ≤ 3 ^ oddCount T n k * (n+1) ^ (turns n k + 1) := by
  have le : n ≤ height (T^[k] n) := (nd k le_rfl).trans (Nat.le_add_right _ _)
  calc
    _ = 2^k * n * n ^ turns n k := by rw [pow_succ]; ring
    _ ≤ 2^k * height (T^[k] n) * n ^ turns n k :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ le)
    _ ≤ _ := budget n k nd

private theorem runs {n k a t : ℕ} (hn : 0 < n) (ht : 0 < t)
    (b : 2^k * n^t ≤ 3^a * (n+1)^t) : E k a < (t:ℝ)/n := by
  have r : (2:ℝ)^k * n^t ≤ 3^a * ((n:ℝ)+1)^t := by exact_mod_cast b
  have l := log_le_log (by positivity) r
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_pow, log_pow, log_pow] at l
  have s : E k a ≤ (t:ℝ)*log (((n:ℝ)+1)/n) := by
    rw [log_div (by positivity) (by positivity)]
    unfold E
    linarith only [l]
  have gt : 1 < ((n:ℝ)+1)/n := (one_lt_div (by positivity)).mpr (by linarith)
  have z := log_lt_sub_one_of_pos (by positivity) gt.ne'
  rw [show ((n:ℝ)+1)/n - 1 = 1/(n:ℝ) by field_simp; ring] at z
  have y := mul_lt_mul_of_pos_left z ((Nat.cast_pos (α:=ℝ)).mpr ht)
  rw [← mul_div_assoc, mul_one] at y
  exact s.trans_lt y

/-- The switch-dependent bound also holds for 20 through 25 switches. -/
theorem stronger (n k : ℕ) (hn : 2 ≤ n) (hc : 3 ^ oddCount T n k < 2 ^ k)
    (nd : ∀ j, j ≤ k → n ≤ T^[j] n)
    (t : ℕ) (ht : t = ((Finset.range k).filter
      (fun i => T^[i] n % 2 = 0 ∧ T^[i+1] n % 2 = 1)).card + 1)
    (few : t ≤ 26) : n < 15510000*t ∧ oddCount T n k ≤ 7946000 := by
  set a := oddCount T n k
  have hpos : 0 < n := by omega
  have hk : 1 ≤ k := by
    by_contra! h
    have hk0 : k = 0 := by omega
    rw [hk0, pow_zero] at hc
    have one : 0 < 3^a := by positivity
    omega
  have pos : 0 < E k a := by
    have h := log_lt_log (by positivity : (0:ℝ) < 3^a)
      (show (3:ℝ)^a < 2^k by exact_mod_cast hc)
    rw [log_pow, log_pow] at h
    exact sub_pos.mpr h
  have size : n+1 ≤ (2*a)^15 := by
    have hka : k ≤ 2*a := length hpos (Collatz.P.S0007 n k hpos nd)
    have hnk : n < k^15 := by
      by_contra! h
      obtain ⟨j,hj,drop⟩ := Collatz.P.S0008 n k hn hk h hc
      exact (nd j hj).not_gt drop
    exact hnk.trans_le (Nat.pow_le_pow_left hka 15)
  have tel : (a:ℝ) ≤ 274000 * logb 2 ((n:ℝ)+1) := by
    apply telescope few
    rw [ht]
    exact Collatz.P.S0418 n k
  have run : E k a < (t:ℝ)/n := by
    rw [ht]
    exact runs hpos (by omega) (product n k nd)
  have n₁ := upper hpos (by decide : 0 < 125000000) run
    (by push_cast; exact coarse pos (firstCap size tel))
  have a₁ := nextCap (show n < 2^32 by omega) tel
  have n₂ := upper hpos (by decide : 0 < 15510000) run
    (by push_cast; exact fine pos (by omega))
  exact ⟨n₂, nextCap (show n < 2^29 by omega) tel⟩

end Collatz.P.S0419Aux

theorem Collatz.P.S0419 : Collatz.S.S0419 := by
  intro n k hn hc nd few
  obtain ⟨h1,h2⟩ := Collatz.P.S0419Aux.stronger n k hn hc nd _ rfl (by omega)
  constructor <;> omega
