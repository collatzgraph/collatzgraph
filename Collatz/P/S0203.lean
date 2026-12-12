import Collatz.S.S0203
import Collatz.P.S0007
import Collatz.P.S0008
import Collatz.P.S0022
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! A switching bound using the height at each even-to-odd transition.
Small entries can add only L odd steps. Large entries can amplify the
height, but contribute very little to the logarithmic discrepancy.
All lengths count shortcut steps. -/

namespace Collatz.P.S0203Aux

open Collatz Real

def sw (n k : ℕ) : ℕ :=
  ((Finset.range k).filter (fun i => T^[i] n % 2 = 0 ∧ T^[i+1] n % 2 = 1)).card

theorem sw_step (n k : ℕ) :
    sw n (k+1) = sw n k + if T^[k] n % 2 = 0 ∧ T^[k+1] n % 2 = 1 then 1 else 0 := by
  unfold sw
  rw [Finset.range_add_one, Finset.filter_insert]
  split
  · rw [Finset.card_insert_of_notMem]
    exact fun h => (Nat.lt_irrefl k) (Finset.mem_range.mp (Finset.mem_filter.mp h).1)
  · simp

/-- An integer majorant for 65*(65/41)^b. -/
def rank : ℕ → ℕ
  | 0 => 65
  | b+1 => rank b + (24*rank b + 40)/41

theorem rank_le {b c : ℕ} (h : b ≤ c) : rank b ≤ rank c := by
  induction h with
  | refl => exact le_rfl
  | step h ih => exact ih.trans (by rw [rank]; omega)

/-- r is a possible length of the pending odd run. The first component
bounds the height including its growth during that run, the second the
total odd count including that run. b and s count large and small entries. -/
def Budget (L a y b s : ℕ) : Prop :=
  ∀ r : ℕ, 2^r ∣ y+1 →
    (y+1)^41 * 2^(24*r) ≤ 2^(rank b*L) ∧
    24*(a+r)+41*L ≤ rank b*L + 24*s*L

theorem low_height {L y r : ℕ} (hy : y < 2^L) (hr : 2^r ∣ y+1) :
    (y+1)^41 * 2^(24*r) ≤ 2^(65*L) ∧ r ≤ L := by
  have h : 2^r ≤ 2^L := (Nat.le_of_dvd (by omega) hr).trans hy
  have le := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h
  refine ⟨?_,le⟩
  calc
    _ ≤ (2^L)^41 * 2^(24*L) := Nat.mul_le_mul (Nat.pow_le_pow_left hy _)
        (Nat.pow_le_pow_right (by decide) (by omega))
    _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; omega

theorem start {L n : ℕ} (hn : n < 2^L) : Budget L 0 n 0 0 := by
  intro r hr
  obtain ⟨h,l⟩ := low_height hn hr
  exact ⟨h,by rw [rank]; omega⟩

theorem Budget.odd {L a y b s : ℕ} (h : Budget L a y b s) (hy : y%2 = 1) :
    Budget L (a+1) (T y) b s := by
  intro r hr
  have eq : 2*(T y+1) = 3*(y+1) := by simp [T,hy]; omega
  have div : 2^(r+1) ∣ y+1 := by
    apply (Nat.Coprime.pow_left (r+1) (by decide : Nat.Coprime 2 3)).dvd_of_dvd_mul_left
    rw [← eq, pow_succ']
    exact Nat.mul_dvd_mul_left _ hr
  obtain ⟨ht,ct⟩ := h (r+1) div
  refine ⟨?_,by omega⟩
  apply Nat.le_of_mul_le_mul_left (c := 2^41) _ (by positivity)
  calc
    _ = (2*(T y+1))^41 * 2^(24*r) := by rw [mul_pow, Nat.mul_assoc]
    _ = 3^41 * (y+1)^41 * 2^(24*r) := by rw [eq,mul_pow]
    _ ≤ 2^65 * (y+1)^41 * 2^(24*r) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
    _ = 2^41 * ((y+1)^41 * 2^(24*(r+1))) := by
      rw [show 65 = 41+24 by rfl, pow_add (2:ℕ) 41, Nat.mul_succ, pow_add]
      have shift (a b c d : ℕ) : a*b*c*d = a*(c*(d*b)) := by ring
      exact shift _ _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ ht

theorem Budget.even {L a y b s : ℕ} (h : Budget L a y b s)
    (hy : y%2 = 0) (hz : T y%2 = 0) : Budget L a (T y) b s := by
  intro r hr
  have z : r = 0 := by
    by_contra! ne
    have := dvd_trans (dvd_pow_self 2 ne) hr
    omega
  subst r
  obtain ⟨ht,ct⟩ := h 0 (by simp)
  have le : T y+1 ≤ y+1 := by simp [T,hy]; omega
  exact ⟨(Nat.mul_le_mul_right _ (Nat.pow_le_pow_left le _)).trans ht,ct⟩

theorem Budget.small {L a y b s z : ℕ} (h : Budget L a y b s)
    (lo : z < 2^L) : Budget L a z b (s+1) := by
  intro r hr
  obtain ⟨ht,lt⟩ := low_height lo hr
  have up : 65 ≤ rank b := rank_le (Nat.zero_le _)
  have ct := (h 0 (by simp)).2
  refine ⟨ht.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ up)),?_⟩
  rw [Nat.mul_succ, Nat.add_mul]
  omega

theorem Budget.large {L a y b s : ℕ} (h : Budget L a y b s)
    (hy : y%2 = 0) : Budget L a (T y) (b+1) s := by
  intro r hr
  obtain ⟨ht,ct⟩ := h 0 (by simp)
  simp only [Nat.mul_zero,pow_zero,mul_one] at ht
  have le : T y+1 ≤ y+1 := by simp [T,hy]; omega
  have h' := (Nat.pow_le_pow_left le 41).trans ht
  have len : r*41 ≤ rank b*L := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [pow_mul]
    exact (Nat.pow_le_pow_left (Nat.le_of_dvd (by omega) hr) _).trans h'
  have up := Nat.mul_le_mul_right L
    (show 24*rank b ≤ 41*((24*rank b + 40)/41) by omega)
  rw [Nat.mul_assoc, Nat.mul_assoc 41] at up
  have inc : rank b*L + 24*r ≤ rank (b+1)*L := by rw [rank,Nat.add_mul]; omega
  refine ⟨?_,by omega⟩
  exact (Nat.mul_le_mul_right (2^(24*r)) h').trans
    (by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) inc)

/-- Add one on the odd inputs only. With this convention an odd step
costs nothing in logarithmic error. All costs after the initial one
accrue on an even-to-odd transition. -/
def z (y : ℕ) : ℝ := (y:ℝ) + (y%2 : ℕ)

theorem z_pos {y : ℕ} (h : 0 < y) : 0 < z y := by unfold z; positivity

theorem entry {N x : ℕ} (p : 0 < N) (le : N ≤ x) :
    log (z x) ≤ log x + 1 / (N : ℝ) := by
  have xp : 0 < x := by omega
  have t : z x ≤ (x:ℝ)+1 := by
    unfold z
    exact_mod_cast (show x+x%2 ≤ x+1 by omega)
  have xn : (N:ℝ) ≤ x := by exact_mod_cast le
  have np : (0:ℝ) < N := by exact_mod_cast p
  have r := Real.log_le_sub_one_of_pos (by positivity : 0 < ((x:ℝ)+1)/x)
  rw [Real.log_div (by positivity) (by positivity)] at r
  have e : ((x:ℝ)+1)/x - 1 = 1/(x:ℝ) := by field_simp; ring
  rw [e] at r
  linarith only [r, Real.log_le_log (z_pos xp) t, one_div_le_one_div_of_le np xn]

theorem odd_free {y : ℕ} (hy : y%2 = 1) :
    log 2 + log (z (T y)) ≤ log 3 + log (z y) := by
  have eq : 2*(T y+1) = 3*(y+1) := by simp [T,hy]; omega
  have le : 2*z (T y) ≤ 3*z y := by
    unfold z
    exact_mod_cast (show 2*(T y + T y%2) ≤ 3*(y+y%2) by omega)
  have pt := z_pos (show 0 < T y by omega)
  have py := z_pos (show 0 < y by omega)
  rw [← log_mul (by norm_num) pt.ne', ← log_mul (by norm_num) py.ne']
  exact log_le_log (by positivity) le

theorem even_base {y : ℕ} (hy : 0 < y) (he : y%2 = 0) :
    log (z y) = log 2 + log (T y) := by
  have eq : 2*T y = y := by simp [T,he]; omega
  have hp : 0 < T y := by omega
  have e : z y = 2*(T y:ℝ) := by
    unfold z
    exact_mod_cast (show y+y%2 = 2*T y by omega)
  rw [e,log_mul (by norm_num) (by positivity)]

def Charge (n k b s : ℕ) (L : ℕ) : Prop :=
  ∀ N : ℕ, 0 < N → N ≤ n →
    (k:ℝ) * log 2 - oddCount T n k * log 3 + log (z (T^[k] n)) ≤
      log n + ((s:ℝ)+1)/N + (b:ℝ)/2^L

theorem account {n L k : ℕ} (pn : 0 < n) (low : n < 2^L)
    (stay : ∀ j, j ≤ k → n ≤ T^[j] n) :
    ∃ b s : ℕ, b+s = sw n k ∧ Budget L (oddCount T n k) (T^[k] n) b s ∧
      Charge n k b s L := by
  induction k with
  | zero =>
    refine ⟨0,0,by unfold sw; rw [Finset.range_zero,Finset.filter_empty,Finset.card_empty],start low,?_⟩
    intro N p le
    simpa [oddCount] using entry p le
  | succ k ih =>
    obtain ⟨b,s,num,bd,cost⟩ := ih (fun j hj => stay j (by omega))
    have x := stay k (by omega)
    have y := stay (k+1) le_rfl
    rw [Function.iterate_succ_apply'] at y
    have step := Function.iterate_succ_apply' T k n
    rw [sw_step,step,oddCount]
    rcases Nat.mod_two_eq_zero_or_one (T^[k] n) with he | ho
    · have eq := even_base (by omega) he
      rw [he,Nat.add_zero]
      rcases Nat.mod_two_eq_zero_or_one (T (T^[k] n)) with hz | hz
      · refine ⟨b,s,by simp [hz,num],bd.even he hz,?_⟩
        intro N p le
        have ze : z (T (T^[k] n)) = (T (T^[k] n) : ℝ) := by simp [z,hz]
        rw [step,ze,oddCount,he]
        push_cast
        linarith only [cost N p le,eq]
      · by_cases sm : T (T^[k] n) < 2^L
        · refine ⟨b,s+1,by simp [hz,← num,Nat.add_assoc],bd.small sm,?_⟩
          intro N p le
          rw [step,oddCount,he]
          push_cast
          have add := entry p (le.trans y)
          rw [add_div ((s:ℝ)+1) 1]
          linarith only [cost N p le,eq,add]
        · refine ⟨b+1,s,by simp [hz,← num]; omega,bd.large he,?_⟩
          intro N p le
          rw [step,oddCount,he]
          push_cast
          have add := entry (by positivity : 0 < (2:ℕ)^L) (le_of_not_gt sm)
          push_cast at add
          rw [add_div (b:ℝ) 1]
          linarith only [cost N p le,eq,add]
    · rw [ho]
      refine ⟨b,s,by simp [num],bd.odd ho,?_⟩
      intro N p le
      rw [step,oddCount,ho]
      push_cast
      linarith only [cost N p le,odd_free ho]

/-- The two simultaneous estimates at the end of the prefix. -/
theorem counts {n k L : ℕ} (pn : 0 < n) (low : n < 2^L)
    (stay : ∀ j, j ≤ k → n ≤ T^[j] n) :
    ∃ b s : ℕ, b+s = sw n k ∧
      24 * oddCount T n k + 41*L ≤ rank b*L + 24*s*L ∧
      ∀ N : ℕ, 0 < N → N ≤ n →
        (k:ℝ)*log 2 - oddCount T n k * log 3 ≤ ((s:ℝ)+1)/N + (b:ℝ)/2^L := by
  obtain ⟨b,s,eq,bd,c⟩ := account pn low stay
  refine ⟨b,s,eq,by simpa using (bd 0 (by simp)).2,?_⟩
  intro N p le
  have h : (n:ℝ) ≤ z (T^[k] n) := by
    unfold z
    exact_mod_cast (stay k le_rfl).trans (Nat.le_add_right _ _)
  linarith only [c N p le,log_le_log (by positivity) h]

/- As in S0008 use the rapidly converging series for 4/3 and 9/8. -/
set_option maxRecDepth 4096 in
theorem logs :
    6931471805599453094172321 / 10^25 ≤ log 2 ∧
    log 2 ≤ 6931471805599453094172322 / 10^25 ∧
    10986122886681096913952452 / 10^25 ≤ log 3 ∧
    log 3 ≤ 10986122886681096913952453 / 10^25 := by
  have hl₁ := Real.sum_range_le_log_div (x := 1 / 7) (by norm_num) (by norm_num) 17
  have hu₁ := Real.log_div_le_sum_range_add (x := 1 / 7) (by norm_num) (by norm_num) 17
  have hl₂ := Real.sum_range_le_log_div (x := 1 / 17) (by norm_num) (by norm_num) 12
  have hu₂ := Real.log_div_le_sum_range_add (x := 1 / 17) (by norm_num) (by norm_num) 12
  norm_num [Finset.sum_range_succ] at hl₁ hu₁ hl₂ hu₂
  have h₁ : log ((4:ℝ)/3) = 2*log 2-log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (4:ℝ)=2^2 by norm_num, Real.log_pow]
    norm_num
  have h₂ : log ((9:ℝ)/8) = 2*log 3-3*log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (9:ℝ)=3^2 by norm_num,
      show (8:ℝ)=2^3 by norm_num, Real.log_pow, Real.log_pow]
    norm_num
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [hl₁,hu₁,hl₂,hu₂,h₁,h₂]

/-- Consecutive rational bounds with determinant one give a basis.
A positive gap smaller than the left generator's gap must use both
generators at least once. This is the lattice argument in S0008. -/
theorem lattice {k a : ℕ} (p q r t : ℕ)
    (det : p*t = r*q + 1) (tp : 0 < t)
    (pos : 0 < (k:ℝ)*log 2 - a*log 3)
    (left : (k:ℝ)*log 2 - a*log 3 < (p:ℝ)*log 2 - q*log 3)
    (right : (r:ℝ)*log 2 - t*log 3 < 0) : q+t ≤ a := by
  let u : ℤ := (t:ℤ)*k - (r:ℤ)*a
  let v : ℤ := (p:ℤ)*a - (q:ℤ)*k
  have di : (p:ℤ)*t = (r:ℤ)*q+1 := by exact_mod_cast det
  have ek : (k:ℤ) = u*p + v*r := by
    dsimp [u,v]
    linear_combination - (k:ℤ)*di
  have ea : (a:ℤ) = u*q + v*t := by
    dsimp [u,v]
    linear_combination - (a:ℤ)*di
  have kre : (k:ℝ) = (u:ℝ)*p + (v:ℝ)*r := by exact_mod_cast ek
  have are : (a:ℝ) = (u:ℝ)*q + (v:ℝ)*t := by exact_mod_cast ea
  let E := (p:ℝ)*log 2 - q*log 3
  let F := (r:ℝ)*log 2 - t*log 3
  have id : (k:ℝ)*log 2 - a*log 3 = u*E + v*F := by rw [kre,are]; dsimp [E,F]; ring
  have ep : 0 < E := pos.trans left
  have hu : 1 ≤ u := by
    have h : 0 < (u:ℝ)*log 2 := by
      dsimp [u]; push_cast
      linarith only [mul_pos (show (0:ℝ)<t by positivity) pos,
        mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg a) right.le]
    have ht := pos_of_mul_pos_left h (Real.log_pos (by norm_num : (1:ℝ)<2)).le
    have : (0:ℤ) < u := by exact_mod_cast ht
    omega
  have hv : 1 ≤ v := by
    by_contra! h
    have hn : (v:ℝ) ≤ 0 := by exact_mod_cast (show v ≤ 0 by omega)
    have hp : (1:ℝ) ≤ u := by exact_mod_cast hu
    change (k:ℝ)*log 2 - a*log 3 < E at left
    change F < 0 at right
    linarith only [id,left,mul_le_mul_of_nonneg_right hp ep.le,
      mul_nonneg_of_nonpos_of_nonpos hn right.le]
  have hq := mul_le_mul_of_nonneg_right hu (Int.natCast_nonneg q)
  have ht := mul_le_mul_of_nonneg_right hv (Int.natCast_nonneg t)
  simp only [one_mul] at hq ht
  omega

/-- Explicit lower bounds on the odd count for progressively smaller gaps. -/
theorem gap1 {k a : ℕ} (pos : 0 < (k:ℝ)*log 2 - a*log 3)
    (le : (k:ℝ)*log 2 - a*log 3 ≤ 34/1500000000 + 33/2^39) : 10781274 ≤ a := by
  obtain ⟨l₂,u₂,l₃,u₃⟩ := logs
  exact lattice 301994 190537 16785921 10590737 (by decide) (by decide) pos
    (by norm_num only [Nat.cast_ofNat]; linarith only [le,l₂,u₃]) (by norm_num only [Nat.cast_ofNat]; linarith only [u₂,l₃])

theorem gap2 {k a : ℕ} (pos : 0 < (k:ℝ)*log 2 - a*log 3)
    (le : (k:ℝ)*log 2 - a*log 3 ≤ 9/1500000000 + 33/2^39) : 118212940 ≤ a := by
  obtain ⟨l₂,u₂,l₃,u₃⟩ := logs
  exact lattice 102225496 64497107 85137581 53715833 (by decide) (by decide) pos
    (by norm_num only [Nat.cast_ofNat]; linarith only [le,l₂,u₃]) (by norm_num only [Nat.cast_ofNat]; linarith only [u₂,l₃])

theorem gap3 {k a : ℕ} (pos : 0 < (k:ℝ)*log 2 - a*log 3)
    (le : (k:ℝ)*log 2 - a*log 3 ≤ 4/1500000000 + 33/2^39) : 171928773 ≤ a := by
  obtain ⟨l₂,u₂,l₃,u₃⟩ := logs
  exact lattice 187363077 118212940 85137581 53715833 (by decide) (by decide) pos
    (by norm_num only [Nat.cast_ofNat]; linarith only [le,l₂,u₃]) (by norm_num only [Nat.cast_ofNat]; linarith only [u₂,l₃])

theorem gap4 {k a : ℕ} (pos : 0 < (k:ℝ)*log 2 - a*log 3)
    (le : (k:ℝ)*log 2 - a*log 3 ≤ 2/1500000000 + 33/2^39) : 397573379 ≤ a := by
  obtain ⟨l₂,u₂,l₃,u₃⟩ := logs
  exact lattice 272500658 171928773 357638239 225644606 (by decide) (by decide) pos
    (by norm_num only [Nat.cast_ofNat]; linarith only [le,l₂,u₃]) (by norm_num only [Nat.cast_ofNat]; linarith only [u₂,l₃])

theorem gap5 {k a : ℕ} (pos : 0 < (k:ℝ)*log 2 - a*log 3)
    (le : (k:ℝ)*log 2 - a*log 3 ≤ 1/34359738368 + 33/2^39) : 6586818670 ≤ a := by
  obtain ⟨l₂,u₂,l₃,u₃⟩ := logs
  exact lattice 630138897 397573379 9809721694 6189245291 (by decide) (by decide) pos
    (by norm_num only [Nat.cast_ofNat]; linarith only [le,l₂,u₃]) (by norm_num only [Nat.cast_ofNat]; linarith only [u₂,l₃])

theorem cap {n L k : ℕ} (pn : 0 < n) (low : n < 2^L)
    (stay : ∀ j, j ≤ k → n ≤ T^[j] n) (few : sw n k ≤ 33) :
    oddCount T n k ≤ 11052000 * L := by
  obtain ⟨b,s,eq,count,_⟩ := counts pn low stay
  have h : rank b ≤ 265224334 := (rank_le (show b ≤ 33 by omega)).trans (by decide +kernel)
  have h₁ := Nat.mul_le_mul_right L h
  have h₂ := Nat.mul_le_mul_right L (show 24*s ≤ 792 by omega)
  omega

theorem coarse_arith {k a : ℕ} (pos : 0 < k) (klen : k ≤ 2*a)
    (ct : a ≤ 11052000*((Nat.log 2 k + 1)*15)) : a < 6586818670 := by
  have step (d : ℕ) : 2*11052000*((34+d+1)*15) < 2^(34+d) := by
    have hd : d+1 ≤ 2^d := Nat.lt_two_pow_self
    rw [pow_add, show (2:ℕ)^34 = 17179869184 by decide]
    omega
  have big := Nat.pow_log_le_self 2 pos.ne'
  by_cases lt : Nat.log 2 k < 34
  · omega
  obtain ⟨d,eq⟩ := Nat.exists_eq_add_of_le (le_of_not_gt lt)
  rw [eq] at big ct
  have := step d
  omega

theorem coarse {n k : ℕ} (hn : 2 ≤ n) (pos : 0 < k)
    (cross : 3^oddCount T n k < 2^k)
    (stay : ∀ j, j ≤ k → n ≤ T^[j] n) (few : sw n k ≤ 33) :
    oddCount T n k < 6586818670 := by
  have small : n < k^15 := by
    by_contra! big
    obtain ⟨j,hj,lt⟩ := Collatz.P.S0008 n k hn pos big cross
    exact lt.not_ge (stay j hj)
  have hp := (Collatz.P.S0007 n k (by omega) stay).trans
    (Nat.pow_le_pow_left (by omega : 3*n+1 ≤ 4*n) _)
  rw [mul_pow] at hp
  have klen : k ≤ 2 * oddCount T n k := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [pow_mul]
    exact Nat.le_of_mul_le_mul_right hp (by positivity)
  have h : n < 2^((Nat.log 2 k + 1)*15) := by
    rw [pow_mul]
    exact small.trans_le (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide) k).le _)
  have ct := cap (by omega) h stay few
  exact coarse_arith pos klen ct

/-- Once the head is below 2^39, alternate upper bounds on the
number of small entries with lower bounds on the odd count.
Each round forces more large entries, hence less error. -/
theorem tighten {k a b s : ℕ} (pos : 0 < (k:ℝ)*log 2 - a*log 3)
    (few : b+s ≤ 33) (count : 24*a+41*39 ≤ rank b*39+24*s*39)
    (mass : (k:ℝ)*log 2 - a*log 3 ≤ ((s:ℝ)+1)/1500000000 + (b:ℝ)/2^39) :
    397573379 ≤ a ∧ s = 0 := by
  have bd (m : ℕ) (hs : s+1 ≤ m) :
      (k:ℝ)*log 2 - a*log 3 ≤ (m:ℝ)/1500000000 + 33/2^39 := by
    have hb : (b:ℝ) ≤ 33 := by exact_mod_cast (show b ≤ 33 by omega)
    have v : (s:ℝ)+1 ≤ m := by exact_mod_cast hs
    linarith only [mass,v,hb]
  have h1 := gap1 pos (by simpa only [Nat.cast_ofNat] using bd 34 (by omega))
  have b1 : 25 ≤ b := by
    by_contra! h
    have u : rank b ≤ 4192256 := (rank_le (show b ≤ 24 by omega)).trans (by decide +kernel)
    omega
  have h2 := gap2 pos (by simpa only [Nat.cast_ofNat] using bd 9 (by omega))
  have b2 : 31 ≤ b := by
    by_contra! h
    have u : rank b ≤ 66561770 := (rank_le (show b ≤ 30 by omega)).trans (by decide +kernel)
    omega
  have h3 := gap3 pos (by simpa only [Nat.cast_ofNat] using bd 4 (by omega))
  have b3 : 32 ≤ b := by
    by_contra! h
    have u : rank b ≤ 105524758 := (rank_le (show b ≤ 31 by omega)).trans (by decide +kernel)
    omega
  have h4 := gap4 pos (by simpa only [Nat.cast_ofNat] using bd 2 (by omega))
  refine ⟨h4,?_⟩
  by_contra! h
  have u : rank b ≤ 167295349 := (rank_le (show b ≤ 32 by omega)).trans (by decide +kernel)
  omega

theorem no_large {n k : ℕ} (pos : 0 < (k:ℝ)*log 2 - oddCount T n k*log 3)
    (stay : ∀ j, j ≤ k → n ≤ T^[j] n) (few : sw n k ≤ 33)
    (top : oddCount T n k < 6586818670) : n < 2^39 := by
  by_contra! big
  obtain ⟨b,s,eq,_,cost⟩ := counts (by omega) (Nat.lt_two_pow_self (n := n)) stay
  have mass := cost (2^39) (by decide) big
  push_cast at mass
  have hn : 39 ≤ n := by omega
  have lo : (b:ℝ)/2^n ≤ b/2^39 := div_le_div_of_nonneg_left (by positivity)
    (by positivity) (pow_le_pow_right₀ (by norm_num) hn)
  have st : (b:ℝ)+s ≤ 33 := by exact_mod_cast (show b+s ≤ 33 by omega)
  exact top.not_ge (gap5 pos (by linarith only [mass,lo,st]))

/-- Coefficient stopping implies an actual drop within the prefix
whenever it has at most 33 even-to-odd switches, including the
possible switch into the endpoint. -/
theorem thirty_three {n k : ℕ} (hn : 2 ≤ n)
    (cross : 3^oddCount T n k < 2^k) (few : sw n k ≤ 33) :
    ∃ j, j ≤ k ∧ T^[j] n < n := by
  by_cases short : k ≤ 100000
  · exact Collatz.P.S0022 n k hn short cross
  by_contra! stay
  have big : 1500000000 < n := by
    by_contra! le
    obtain ⟨j,hj,lt⟩ := Collatz.P.S0022Aux.drops_1500000000_400 n hn le
    exact lt.not_ge (stay j (by omega))
  have pos : 0 < (k:ℝ)*log 2 - oddCount T n k*log 3 := by
    have h := log_lt_log (by positivity : (0:ℝ)<3^oddCount T n k)
      (show (3:ℝ)^oddCount T n k < 2^k by exact_mod_cast cross)
    rw [log_pow,log_pow] at h
    exact sub_pos.mpr h
  have top := coarse hn (by omega) cross stay few
  have low := no_large pos stay few top
  obtain ⟨b,s,eq,ct,c⟩ := counts (by omega) low stay
  have mass := c 1500000000 (by decide) big.le
  simp only [Nat.cast_ofNat] at mass
  obtain ⟨lb,zs⟩ := tighten pos (eq.le.trans few) ct mass
  have lo : 2^35 ≤ n := by
    by_contra! h
    have := cap (by omega) h stay few
    omega
  have m := c (2^35) (by decide) lo
  rw [zs] at m
  push_cast at m
  have bt : (b:ℝ) ≤ 33 := by exact_mod_cast (show b ≤ 33 by omega)
  exact top.not_ge (gap5 pos (by linarith only [m,bt]))

end Collatz.P.S0203Aux

theorem Collatz.P.S0203 : Collatz.S.S0203 := by
  intro n k hn cross few
  exact Collatz.P.S0203Aux.thirty_three hn cross (few.trans (by decide))
