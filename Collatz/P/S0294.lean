import Collatz.S.S0294
import Collatz.P.S0249
import Collatz.P.S0203
import Collatz.P.S0220

/-!
A cycle minimum below 1,990,657 cannot sustain arbitrarily many repeats
by the small-input harmonic estimate. Above this floor, split the period
at entries below 2^30. For each piece control the first ten odd runs
in pairs by a simultaneous test of binary shifts. After that, apply
the elementary height inequality with ratio 65/41.
-/

namespace Collatz.P.S0294Aux

open Collatz Collatz.Loop

noncomputable def bits (n : ℕ) : ℝ := Real.log n / Real.log 2

theorem bits_le {m n : ℕ} (hm : 0 < m) (h : m ≤ n) : bits m ≤ bits n :=
  div_le_div_of_nonneg_right (Real.log_le_log (by positivity) (by exact_mod_cast h))
    (Real.log_pos (by norm_num)).le

theorem bits_lt {m n : ℕ} (hm : 0 < m) (h : m < n) : bits m < bits n :=
  div_lt_div_of_pos_right (Real.log_lt_log (by positivity) (by exact_mod_cast h))
    (Real.log_pos (by norm_num))

theorem bits_nonneg (n : ℕ) : 0 ≤ bits n := by
  rcases Nat.eq_zero_or_pos n with e | p
  · simp [e,bits]
  · exact le_trans (by simp [bits] : 0 ≤ bits 1) (bits_le (by decide) p)

theorem bits_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) : bits (m*n) = bits m + bits n := by
  unfold bits
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity),add_div]

theorem bits_pow (n i : ℕ) : bits (n^i) = i*bits n := by
  unfold bits
  rw [Nat.cast_pow,Real.log_pow,mul_div_assoc]

@[simp] theorem bits_two (i : ℕ) : bits (2^i) = i := by
  rw [bits_pow,show bits 2=1 from by
    unfold bits
    rw [Nat.cast_ofNat, div_self (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'],mul_one]

theorem log_three : 3/2 ≤ bits 3 ∧ bits 3 ≤ 65/41 := by
  have lo := bits_le (by decide : 0 < 2^3) (by decide : 2^3 ≤ 3^2)
  have hi := bits_le (by decide : 0 < 3^41) (by decide : 3^41 ≤ 2^65)
  rw [bits_two,bits_pow] at lo
  rw [bits_two,bits_pow] at hi
  constructor <;> norm_num at * <;> linarith

variable {r s t e f u v w : ℕ}

/-- At a valley x write x+1 = 2^r u. After r odd steps and e
halvings, y+1 = 2^s v. Here y is the next valley. -/
structure Link (r e s u v : ℕ) : Prop where
  ep : 0 < e
  sp : 0 < s
  up : 0 < u
  vp : 0 < v
  path : 3^r*u + (2^e-1) = 2^(e+s)*v

theorem Link.mass (h : Link r e s u v) :
    (e:ℝ)+s+bits v ≤ 65/41*r + bits u + 1 := by
  have eg := h.ep
  have up := h.up
  have vp := h.vp
  have pow : 2 ≤ 2^s := Nat.one_lt_two_pow h.sp.ne'
  have dx : 2^e * 2 ≤ 2^(e+s)*v := by
    rw [pow_add]
    exact (Nat.mul_le_mul_left _ pow).trans (Nat.le_mul_of_pos_right _ vp)
  have main : 2^(e+s)*v ≤ 2^1*(3^r*u) := by have := h.path; omega
  have a := bits_le (by positivity) main
  rw [bits_mul (by positivity) vp,bits_mul (by positivity) (by positivity),bits_two,bits_two,
    bits_mul (by positivity) up,bits_pow,Nat.cast_add,Nat.cast_one] at a
  linarith only [a,mul_le_mul_of_nonneg_left log_three.2 (Nat.cast_nonneg (α:=ℝ) r)]

theorem Link.grow (h : Link r e s u v) :
    (s:ℝ)+bits v ≤ 65/41*r + bits u := by
  have one : (1:ℝ) ≤ e := by exact_mod_cast h.ep
  linarith only [one,h.mass]

def sw (n k : ℕ) : ℕ :=
  ((Finset.range k).filter (fun i => T^[i] n % 2 = 0 ∧ T^[i+1] n % 2 = 1)).card

@[simp] theorem sw_zero (n : ℕ) : sw n 0 = 0 := by
  unfold sw
  rw [Finset.range_zero,Finset.filter_empty,Finset.card_empty]

theorem sw_step (n k : ℕ) :
    sw n (k+1) = sw n k + if T^[k] n % 2 = 0 ∧ T^[k+1] n % 2 = 1 then 1 else 0 := by
  unfold sw
  rw [Finset.range_add_one, Finset.filter_insert]
  split
  · rw [Finset.card_insert_of_notMem]
    exact fun h => (Nat.lt_irrefl k) (Finset.mem_range.mp (Finset.mem_filter.mp h).1)
  · simp

theorem step_add (n i j : ℕ) : T^[i+j] n = T^[j] (T^[i] n) := by
  rw [Nat.add_comm, Function.iterate_add_apply]

theorem sw_add (n i j : ℕ) : sw n (i+j) = sw n i + sw (T^[i] n) j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc,sw_step,sw_step (T^[i] n),ih,Nat.add_assoc,
      step_add n i j, Nat.add_assoc, step_add n i (j+1)]


def OddBlock (x r : ℕ) := ∀ j, j < r → T^[j] x % 2 = 1

theorem OddBlock.totals {x r : ℕ} (o : OddBlock x r) :
    oddCount T x r = r ∧ sw x r = 0 ∧
    2^r * (T^[r] x + 1) = 3^r * (x+1) := by
  induction r with
  | zero => simp [oddCount]
  | succ r ih =>
    obtain ⟨a,b,c⟩ := ih (fun i hi => o i (by omega))
    have odd := o r (by omega)
    have step : 2 * (T^[r+1] x+1) = 3*(T^[r] x+1) := by
      rw [Function.iterate_succ_apply']
      simp [T,odd]
      omega
    refine ⟨by rw [oddCount,a,odd], by rw [sw_step,b]; simp [odd],?_⟩
    rw [pow_succ, Nat.mul_assoc, step,Nat.mul_left_comm, c,pow_succ', Nat.mul_assoc]

theorem OddBlock.powers {x r : ℕ} (o : OddBlock x r) :
    2^r ∣ x+1 ∧ 3^r ∣ T^[r] x+1 := by
  have co : Nat.Coprime (2^r) (3^r) := Nat.Coprime.pow _ _ (by decide)
  have eq := o.totals.2.2
  exact ⟨co.dvd_of_dvd_mul_left ⟨_,eq.symm⟩,co.symm.dvd_of_dvd_mul_left ⟨_,eq⟩⟩


/-- If there is no switch and the endpoint is even, a single odd
run is followed by halvings. We include the endpoint only as a test. -/
theorem flat {n j : ℕ} (hn : n%2 = 1) (hj : T^[j] n%2 = 0) (few : sw n j = 0) :
    ∃ r d, 0 < r ∧ j = r+d ∧ OddBlock n r ∧
      T^[r] n = 2^d*T^[j] n ∧ oddCount T n j = r := by
  induction j with
  | zero => rw [Function.iterate_zero_apply] at hj; omega
  | succ j ih =>
    have old : sw n j = 0 := by rw [sw_step] at few; omega
    rcases Nat.mod_two_eq_zero_or_one (T^[j] n) with a | a
    · obtain ⟨r,d,p,b,o,eq,ct⟩ := ih a old
      have ev : 2 * T^[j+1] n = T^[j] n := by
        rw [Function.iterate_succ_apply']
        simp [T,a]; omega
      refine ⟨r,d+1,p,by omega,o,?_,by rw [oddCount,a,ct,Nat.add_zero]⟩
      rw [pow_succ, Nat.mul_assoc,ev,eq]
    · have all : OddBlock n (j+1) := by
        intro i hi
        by_contra! bad
        have z : T^[i] n%2 = 0 := by omega
        have propagate (t : ℕ) (it : i ≤ t) (tj : t ≤ j) : T^[t] n%2 = 0 := by
          induction t, it using Nat.le_induction with
          | base => exact z
          | succ t it ih =>
            have e := ih (by omega)
            have v : sw n (t+1) = 0 := by
              have w := sw_add n (t+1) (j-(t+1))
              rw [Nat.add_sub_of_le tj,old] at w
              omega
            rw [sw_step,e] at v
            split at v <;> omega
        have := propagate j (by omega) le_rfl
        omega
      exact ⟨j+1,0,by omega,rfl,all,by simp,all.totals.1⟩


theorem flat_div {n k : ℕ} (odd : n%2=1) (no : sw n k = 0) :
    2^oddCount T n k ∣ n+1 := by
  rcases Nat.mod_two_eq_zero_or_one (T^[k] n) with a | a
  · obtain ⟨r,_,_,_,run,_,eq⟩ := flat odd a no
    rw [eq]
    exact run.powers.1
  · have run : OddBlock n k := by
      intro i hi
      by_contra! bad
      have z : T^[i] n%2 = 0 := by omega
      have propagate (t : ℕ) (it : i ≤ t) (tj : t ≤ k) : T^[t] n%2 = 0 := by
        induction t, it using Nat.le_induction with
        | base => exact z
        | succ t it ih =>
          have e := ih (by omega)
          have v : sw n (t+1) = 0 := by
            have w := sw_add n (t+1) (k-(t+1))
            rw [Nat.add_sub_of_le tj,no] at w
            omega
          rw [sw_step,e] at v
          split at v <;> omega
      have := propagate k (by omega) le_rfl
      omega
    rw [run.totals.1]
    exact run.powers.1

theorem cut {n k b : ℕ} (p : 0 < b) (enough : b ≤ sw n k) :
    ∃ i, i < k ∧ sw n i + 1 = b ∧ T^[i] n%2=0 ∧ T^[i+1] n%2=1 ∧ sw n (i+1) = b := by
  induction k with
  | zero => rw [sw_zero] at enough; omega
  | succ k ih =>
    by_cases le : b ≤ sw n k
    · obtain ⟨i,h,a⟩ := ih le
      exact ⟨i,by omega,a⟩
    rw [sw_step] at enough
    split at enough
    · rename_i e
      exact ⟨k,by omega,by omega,e.1,e.2,by rw [sw_step,ite_eq_left e]; omega⟩
    · omega

/-- Peel off a complete odd block and the subsequent nonempty
sequence of halvings. The index i includes the last halving. -/
theorem peel {n k : ℕ} (hn : n%2 = 1) (pos : 0 < sw n k) :
    ∃ i r e u, i ≤ k ∧ 0 < r ∧ 0 < e ∧ 0 < u ∧ u%2 = 1 ∧
      n+1 = 2^r*u ∧ 3^r*u + (2^e-1) = 2^e*(T^[i] n+1) ∧ T^[i] n%2 = 1 ∧
      oddCount T n k = r+oddCount T (T^[i] n) (k-i) ∧
      sw n k = 1+sw (T^[i] n) (k-i) := by
  obtain ⟨j,lt,z,hj,next,ct⟩ := cut (by decide : 0 < 1) pos
  have few : sw n j = 0 := by omega
  obtain ⟨r,d,rp,rj,first,route,oc⟩ := flat hn hj few
  obtain ⟨u,hu⟩ := first.powers.1
  have up : 0 < u := Nat.pos_of_ne_zero (by intro h; rw [h,Nat.mul_zero] at hu; omega)
  have peak : T^[r] n + 1 = 3^r*u := by
    have f := first.totals.2.2
    rw [hu,Nat.mul_left_comm (3^r)] at f
    exact Nat.eq_of_mul_eq_mul_left (by positivity) f
  have ev : 2*T^[j+1] n = T^[j] n := by
    rw [Function.iterate_succ_apply']
    simp [T,hj]; omega
  have route' : T^[r] n = 2^(d+1)*T^[j+1] n := by rw [pow_succ,Nat.mul_assoc,ev,route]
  have odd : u%2 = 1 := by
    have ep : T^[r] n%2 = 0 :=
      Nat.mod_eq_zero_of_dvd (by rw [route',pow_succ']; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    have three : 3^r % 2 = 1 := by rw [Nat.pow_mod]; simp
    have eq := congrArg (fun t => t%2) peak
    rw [Nat.mul_mod,three] at eq
    omega
  refine ⟨j+1,r,d+1,u,lt,rp,by omega,up,odd,hu,?_,next,?_,?_⟩
  · rw [← peak,route',Nat.mul_succ]
    have : 0 < 2^(d+1) := by positivity
    omega
  · have a := oddCount_add n (j+1) (k-(j+1))
    rwa [Nat.add_sub_of_le lt,oddCount,oc,hj,Nat.add_zero] at a
  · have a := sw_add n (j+1) (k-(j+1))
    rwa [Nat.add_sub_of_le lt,ct] at a

theorem Link.build {r s e u v y : ℕ} (ep : 0 < e) (sp : 0 < s)
    (up : 0 < u) (a : 3^r*u + (2^e-1) = 2^e*(y+1)) (b : y+1 = 2^s*v) : Link r e s u v :=
  ⟨ep,sp,up,by by_contra! z; rw [show v=0 by omega,Nat.mul_zero] at b; omega,
    by rw [a,b,pow_add,Nat.mul_assoc]⟩

theorem flat_cost {n k : ℕ} (hn : n%2=1) (flat : sw n k = 0) :
    (oddCount T n k : ℝ) ≤ bits (n+1) := by
  have h := bits_le (by positivity) (Nat.le_of_dvd (Nat.succ_pos n) (flat_div hn flat))
  rwa [bits_two] at h

theorem two_cost {n k : ℕ} (hn : n%2=1) (few : sw n k ≤ 1) :
    41*(oddCount T n k : ℝ) ≤ 106*bits (n+1) := by
  by_cases p : sw n k = 0
  · linarith only [flat_cost hn p,bits_nonneg (n+1)]
  obtain ⟨i,r,e,u,_,_,ep,up,_,eq,a,odd,tot,swc⟩ := peel hn (by omega : 0 < sw n k)
  have flat : sw (T^[i] n) (k-i) = 0 := by omega
  let s := oddCount T (T^[i] n) (k-i)
  obtain ⟨v,hv⟩ := flat_div odd flat
  rw [tot,Nat.cast_add,eq,bits_mul (by positivity) up,bits_two]
  change 41*((r:ℝ)+s) ≤ _
  rcases Nat.eq_zero_or_pos s with h | h
  · rw [h,Nat.cast_zero]
    linarith only [bits_nonneg u,Nat.cast_nonneg (α:=ℝ) r]
  have link := Link.build ep h up a hv
  linarith only [link.grow, bits_nonneg u, bits_nonneg v]

theorem valley_growth {n y : ℕ} (ep : 0 < e) (rp : 0 < r) (up : 0 < u)
    (start : n+1 = 2^r*u) (endpt : 3^r*u+(2^e-1) = 2^e*(y+1)) :
    bits (y+1)+1/2 ≤ bits (n+1)+24/41*r := by
  have E := Nat.one_lt_two_pow ep.ne'
  have big : 3 ≤ 3^r*u := by
    apply le_trans _ (Nat.le_mul_of_pos_right _ up)
    simpa using Nat.pow_le_pow_right (by decide : 0<3) (show 1 ≤ r from rp)
  have lin : 3*(y+1) ≤ 2*(3^r*u) := by
    rw [Nat.mul_succ] at endpt
    have := Nat.mul_le_mul_right y E
    omega
  have p : 2^1*(y+1)^2 ≤ (3^r*u)^2 := by
    have l := Nat.pow_le_pow_left lin 2
    rw [mul_pow,mul_pow] at l
    omega
  have h := bits_le (by positivity) p
  rw [bits_mul (by positivity) (by positivity),bits_two,bits_pow,bits_pow,
    bits_mul (by positivity) up,bits_pow] at h
  push_cast at h
  rw [start,bits_mul (by positivity) up,bits_two]
  linarith only [h,mul_le_mul_of_nonneg_left log_three.2 (Nat.cast_nonneg (α:=ℝ) r)]


variable {n k : ℕ}

noncomputable def speed : ℝ := 65/41
noncomputable def lead : ℝ := 65/24
theorem speed_one : 1 ≤ speed := by norm_num [speed]
theorem lead_one : 1 ≤ lead := by norm_num [lead]

theorem adapt_odd (n k : ℕ) (odd : n%2=1) :
    (oddCount T n k:ℝ)+41/24*bits (n+1) ≤ lead*speed^(sw n k)*bits (n+1) := by
  induction k using Nat.strong_induction_on generalizing n with
  | _ k ih =>
    by_cases z : sw n k = 0
    · rw [z,pow_zero,mul_one,lead]
      linarith only [flat_cost odd z]
    obtain ⟨i,r,e,u,ik,rp,ep,up,_,eq,a,o,tot,num⟩ := peel odd (by omega : 0 < sw n k)
    have ip : 0 < i := by
      by_contra! le
      rw [show i = 0 by omega,Function.iterate_zero_apply,Nat.sub_zero] at num
      omega
    have rest := ih (k-i) (by omega) _ o
    have run : (r:ℝ) ≤ bits (n+1) := by
      rw [eq,bits_mul (by positivity) up,bits_two]
      exact le_add_of_nonneg_right (bits_nonneg u)
    have inc := valley_growth ep rp up eq a
    have avail : (r:ℝ) + 41/24*bits (n+1) ≤ 41/24*(bits (n+1) + 24/41*r) := by linarith
    let F := lead*speed^(sw (T^[i] n) (k-i))
    have hF : 41/24 ≤ F := (show 41/24 ≤ lead by norm_num [lead]).trans
      (le_mul_of_one_le_right (by norm_num [lead]) (one_le_pow₀ speed_one))
    have ht : bits (T^[i] n+1) ≤ bits (n+1) + 24/41*r := by linarith only [inc]
    have bound : bits (n+1) + 24/41*r ≤ speed * bits (n+1) := by
      unfold speed
      linarith only [run]
    rw [tot,num,Nat.cast_add,pow_add,pow_one]
    have mul := mul_nonneg (sub_nonneg.mpr hF) (sub_nonneg.mpr ht)
    have endpt := mul_le_mul_of_nonneg_left bound ((by norm_num : (0:ℝ) ≤ 41/24).trans hF)
    unfold F at mul endpt
    linarith only [avail,rest,mul,endpt]

noncomputable def pref (L : ℕ) : ℝ := lead * L

theorem pref_nn (L : ℕ) : 0 ≤ pref L :=
  mul_nonneg (zero_le_one.trans lead_one) (Nat.cast_nonneg L)

theorem start_cap {L : ℕ} (odd : n%2=1) (low : n < 2^L) :
    (oddCount T n k:ℝ) ≤ pref L * speed^(sw n k) := by
  have cnt := adapt_odd n k odd
  have ceil := bits_le (Nat.succ_pos n) (show n+1 ≤ 2^L by omega)
  rw [bits_two] at ceil
  have m := mul_le_mul_of_nonneg_left ceil (mul_nonneg (zero_le_one.trans lead_one)
    (pow_nonneg (zero_le_one.trans speed_one) (sw n k)))
  unfold pref
  linarith only [cnt,m,bits_nonneg (n+1)]


open Real
open Collatz.P.S0203Aux (z z_pos odd_free even_base entry gap5 logs lattice)

def CleanL (L n k : ℕ) := ∀ i, i < k → T^[i] n%2=0 → T^[i+1] n%2=1 → 2^L ≤ T^[i+1] n

theorem clean_charge {L : ℕ} (h : CleanL L n k) (high : ∀ i, i ≤ k → 0 < T^[i] n) :
    (k:ℝ)*log 2 - oddCount T n k * log 3 + log (z (T^[k] n)) ≤
      log (z n) + (sw n k:ℝ)/2^L := by
  induction k with
  | zero => simp [oddCount]
  | succ k ih =>
    have prev := ih (fun i hi => h _ (by omega)) (fun i hi => high _ (by omega))
    have xp := high k (by omega)
    have step := Function.iterate_succ_apply' T k n
    rw [oddCount,sw_step,step]
    rcases Nat.mod_two_eq_zero_or_one (T^[k] n) with ev | od
    · have eq := even_base xp ev
      rw [ev,Nat.add_zero]
      rcases Nat.mod_two_eq_zero_or_one (T (T^[k] n)) with hz | hz
      · have ze : z (T (T^[k] n)) = (T (T^[k] n) : ℝ) := by simp [z,hz]
        rw [ze,ite_eq_right (by omega : ¬ ((0:ℕ)=0 ∧ T (T^[k] n)%2=1)),Nat.add_zero]
        push_cast
        simp only [add_zero]
        linarith only [prev,eq]
      · have large := h k (by omega) ev (by rw [step,hz])
        rw [step] at large
        have charge := entry (by positivity : 0 < (2:ℕ)^L) large
        rw [ite_eq_left ⟨rfl,hz⟩]
        push_cast at charge ⊢
        rw [add_div]
        linarith only [charge,prev,eq]
    · rw [od,ite_eq_right (by omega : ¬ ((1:ℕ)=0 ∧ T (T^[k] n)%2=1))]
      push_cast
      simp only [add_zero]
      linarith only [prev,odd_free od]


def «matches» (N q p : ℕ) : ℕ → ℕ
  | 0 => 2^N - 1
  | m + 1 =>
    (if p % 2 = 1 then q else (2^N - 1) ^^^ q) &&& «matches» N (q >>> 1) (p / 2) m

private theorem matches_of_bits {N q p i m : ℕ} (hi : i < N)
    (bits : ∀ j < m, q.testBit (j + i) = p.testBit j) :
    («matches» N q p m).testBit i = true := by
  induction m generalizing q p with
  | zero => simp [«matches», hi]
  | succ m ih =>
    rw [«matches», Nat.testBit_and, Bool.and_eq_true]
    constructor
    · have head : q.testBit i = decide (p % 2 = 1) := by
        simpa using bits 0 (Nat.zero_lt_succ m)
      by_cases hp : p % 2 = 1 <;> simp [hp, hi, head]
    · apply ih
      intro j hj
      rw [Nat.testBit_shiftRight, Nat.testBit_div_two, ← Nat.add_assoc, Nat.add_comm 1 j]
      exact bits (j + 1) (Nat.succ_lt_succ hj)

theorem matches_on {N q p i m : ℕ} (hi : i < N)
    (eq : q / 2^i % 2^m = p % 2^m) : («matches» N q p m).testBit i = true := by
  apply matches_of_bits hi
  intro j hj
  simpa [hj, Nat.testBit_div_two_pow] using congrArg (fun x : ℕ => x.testBit j) eq

theorem exclude {N q p i m b h : ℕ} (hi : i < N) (lo : b ≤ i) (up : i < b + h)
    (ok : («matches» N q p m >>> b) % 2^h = 0) : q / 2^i % 2^m ≠ p % 2^m := by
  intro eq
  have lt : i - b < h := by omega
  have hz := congrArg (fun x : ℕ => x.testBit (i - b)) ok
  simp [lt, Nat.add_sub_of_le lo, matches_on hi eq] at hz



private theorem shift_div {q a e E : ℕ} (he : e ≤ E) :
    (q * 2^E) / 2^(E+a-e) = 2^e*q / 2^a := by
  have hp : (2 : ℕ)^E = 2^e * 2^(E-e) := by
    rw [← pow_add, Nat.add_sub_of_le he]
  rw [show E+a-e = E-e+a by omega, pow_add, ← Nat.div_div_eq_div_mul,
    hp, ← Nat.mul_assoc, Nat.mul_div_cancel _ (by positivity), Nat.mul_comm q]

private theorem div_carry {x u b : ℕ} (hb : 0 < b) (hu : u ≤ b) :
    (x + u) / b = x / b ∨ (x + u) / b = x / b + 1 := by
  have hlo : x / b ≤ (x + u) / b := Nat.div_le_div_right (Nat.le_add_right _ _)
  have hhi : (x + u) / b ≤ x / b + 1 := by
    rw [← Nat.add_div_right x hb]
    exact Nat.div_le_div_right (Nat.add_le_add_left hu x)
  omega

theorem shifted_digits {q u a m e E : ℕ} (he : e ≤ E) (hu : u ≤ 2^a)
    (same : 2^e*q + u ≡ q [MOD 2^(a+m)]) :
    (q * 2^E) / 2^(E+a-e) % 2^m = q / 2^a % 2^m ∨
    (q * 2^E) / 2^(E+a-e) % 2^m = (q / 2^a + (2^m - 1)) % 2^m := by
  rw [shift_div he]
  have hd : (2^e*q + u) / 2^a ≡ q / 2^a [MOD 2^m] := by
    rw [pow_add] at same
    simpa only [Nat.ModEq, Nat.mod_mul_right_div_self] using
      congrArg (fun x : ℕ => x / 2^a) same
  rcases div_carry (x := 2^e*q) (by positivity) hu with h | h
  · rw [h] at hd
    exact Or.inl hd
  · right
    have hc := hd.add_right (2^m - 1)
    have hm : 0 < (2 : ℕ)^m := by positivity
    rw [h, Nat.add_assoc, Nat.add_sub_of_le (Nat.succ_le_of_lt hm)] at hc
    exact Nat.add_modulus_modEq_iff.mp hc

namespace LowStart

/-- The row for a fixed r compares all possible shifts e in parallel.
The unshifted and shifted digits must agree, up to the one-bit carry
from the low part, if the combined length reaches L + m - 1. -/
def row (L m a q : ℕ) : Bool :=
  if 65*(L-a) < 41*(m-1) then true else
    let E := 2*L
    let p := q / 2^a
    let v := q * 2^E
    decide ((«matches» (3*L+1) v p m >>> a) % 2^E = 0) &&
      decide ((«matches» (3*L+1) v (p+(2^m-1)) m >>> a) % 2^E = 0)

/-- Inverse of 3^r modulo B, updated with just a division by three.
Check the update as well as the exclusion on each row. -/
def sweep (L m B : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | a+1, q =>
    let v := (q+(q%3)*B)/3
    decide (3*v%B = q%B) && row L m a v && sweep L m B a v

def width (L m : ℕ) := 2*((L+m)/2)+1
def check (L m : ℕ) := sweep L m (2^width L m) L 1

theorem pick {L m B R d q : ℕ} (eq : d+R = L) (lo : R < r) (hi : r ≤ L)
    (iv : 3^R*q ≡ 1 [MOD B]) (ok : sweep L m B d q = true) :
    ∃ v, 3^r*v ≡ 1 [MOD B] ∧ row L m (L-r) v = true := by
  induction d generalizing R q with
  | zero => omega
  | succ a ih =>
    let v := (q+(q%3)*B)/3
    simp only [sweep, Bool.and_eq_true, decide_eq_true_eq] at ok
    have step : 3*v ≡ q [MOD B] := ok.1.1
    have inv : 3^(R+1)*v ≡ 1 [MOD B] := by
      rw [pow_succ,mul_assoc]
      exact (step.mul_left _).trans iv
    by_cases h : R+1 = r
    · subst r
      exact ⟨v,inv,by rw [show L-(R+1) = a by omega]; exact ok.1.2⟩
    exact ih (by omega) (by omega) inv ok.2

theorem at_floor {L m : ℕ} (tab : check L m = true)
    (pr : 0 < r) (h : Link r e s u v) (small : 2^r*u ≤ 2^L) :
    r+s+2 ≤ L+m := by
  have up := h.up
  have rp : r ≤ L := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.le_mul_of_pos_right _ up).trans small)
  have cap := bits_le (by positivity) small
  rw [bits_mul (by positivity) up,bits_two,bits_two] at cap
  have eb : (e:ℝ) ≤ 2*L := by
    have sp : (1:ℝ) ≤ s := by exact_mod_cast h.sp
    have rb : (r:ℝ) ≤ L := by exact_mod_cast rp
    linarith only [h.mass,cap,rb,bits_nonneg v,sp,Nat.cast_nonneg (α:=ℝ) L]
  have en : e ≤ 2*L := by exact_mod_cast eb
  have ep := h.ep
  by_contra! z
  have notsmall : ¬65*(L-(L-r)) < 41*(m-1) := by
    intro sm
    have low : 65*(r:ℝ) < 41*((m:ℝ)-1) := by
      rw [mul_sub,mul_one,lt_sub_iff_add_lt]
      exact_mod_cast (show 65*r+41 < 41*m by omega)
    have high : (L:ℝ)+m ≤ r+s+1 := by
      exact_mod_cast (show L+m ≤ r+s+1 by omega)
    linarith only [h.grow,cap,high,low,bits_nonneg v]
  obtain ⟨q,inv,ok⟩ := pick (R:=0) (q:=1) (d:=L) (m:=m) (B:=2^width L m)
    (by omega) pr rp (by rw [pow_zero,one_mul]) tab
  let a := L-r
  have iv : 3^r*q ≡ 1 [MOD 2^(a+m)] :=
    Nat.ModEq.of_dvd (Nat.pow_dvd_pow 2 (by unfold a width; omega)) inv
  have div : 2^(e+s) ∣ 3^r*u+(2^e-1) := ⟨v,h.path⟩
  have reach : 3^r*u+(2^e-1) ≡ 0 [MOD 2^(a+m)] :=
    Nat.modEq_zero_iff_dvd.mpr ((Nat.pow_dvd_pow 2 (by unfold a; omega)).trans div)
  have same : 2^e*q+u ≡ q [MOD 2^(a+m)] := by
    have t := (reach.mul_right q).add_right q
    rw [Nat.add_mul,Nat.mul_right_comm (3^r),Nat.add_assoc,← Nat.succ_mul,
        Nat.succ_eq_add_one,Nat.sub_add_cancel (show 1 ≤ 2^e by exact one_le_pow₀ (by decide)),zero_mul,zero_add] at t
    have co := (iv.mul_right u).add_right (2^e*q)
    rw [one_mul] at co
    rw [add_comm (2^e*q) u]
    exact co.symm.trans t
  have ub : u ≤ 2^a := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^r)
    rwa [← pow_add,show r+a = L by unfold a; omega]
  simp only [row, ite_eq_right notsmall, Bool.and_eq_true, decide_eq_true_eq] at ok
  have hi : 2*L+a-e < 3*L+1 := by unfold a; omega
  have lo : a ≤ 2*L+a-e := by omega
  have top : 2*L+a-e < a+2*L := by omega
  exact (shifted_digits en ub same).elim (exclude hi lo top ok.1) (exclude hi lo top ok.2)

/-- Reserve two units per bit of the current ceiling. This pays
for the two removed runs each time the ceiling is raised. -/
def Cap (L J b : ℕ) : Prop :=
  ∀ n k, n%2=1 → n < 2^L →
    (oddCount T n k:ℝ)+2*L ≤ pref J / speed^b * speed^(sw n k) + 4*J

theorem last_cap (J : ℕ) : Cap J J 0 := by
  intro n k odd low
  have c := start_cap (k:=k) odd low
  rw [pow_zero, div_one]
  linarith only [c,Nat.cast_nonneg (α:=ℝ) J]

theorem pair_cap {L J b m N : ℕ} (tab : check L m = true)
    (room : 5*L ≤ 4*J) (pay : L+m+2*L ≤ 2*N+2)
    (size : 41*L+24*(L+m) ≤ 41*(N+1)+48) (tail : Cap N J b) : Cap L J (b+2) := by
  intro n k odd low
  have ceil := bits_le (Nat.succ_pos n) (show n+1 ≤ 2^L by omega)
  rw [bits_two] at ceil
  by_cases small : sw n k ≤ 1
  · have c := two_cost odd small
    have h : 5*(L:ℝ) ≤ 4*J := by exact_mod_cast room
    have pos := mul_nonneg (div_nonneg (pref_nn J)
      (pow_nonneg (zero_le_one.trans speed_one) (b+2)))
      (pow_nonneg (zero_le_one.trans speed_one) (sw n k))
    linarith only [ceil,c,h,pos,Nat.cast_nonneg (α:=ℝ) J]
  obtain ⟨i,r,e,u,ik,rp,ep,up,_,eq,a,o,tot,num⟩ := peel odd (by omega : 0 < sw n k)
  obtain ⟨j,s,f,v,jk,sp,fp,vp,_,q,g,od,t,nu⟩ :=
    peel o (by omega : 0 < sw (T^[i] n) (k-i))
  let y := T^[j] (T^[i] n)
  let d := k-i-j
  have link := Link.build ep sp up a q
  have p := valley_growth ep rp up eq a
  have w : bits (y+1)+1/2 ≤ bits (T^[i] n+1)+24/41*s := valley_growth fp sp vp q g
  have cap := at_floor tab rp link (by omega)
  have rs : (r:ℝ)+s+2 ≤ L+m := by exact_mod_cast cap
  have cost : (r:ℝ)+s+2*L ≤ 2*N := by exact_mod_cast (show r+s+2*L ≤ 2*N by omega)
  have sz : 41*(L:ℝ)+24*(L+(m:ℝ)) ≤ 41*(N+1)+48 := by exact_mod_cast size
  have estimate : bits (y+1) ≤ N := by linarith only [rs,w,p,ceil,sz]
  have sm : y < 2^N := by
    by_contra! h
    have z := bits_lt (by positivity : 0 < 2^N) (show 2^N < y+1 by omega)
    rw [bits_two] at z
    exact z.not_ge estimate
  have rest := tail y d od sm
  have e' : sw n k = 2+sw y d := by unfold y d; omega
  have a' : oddCount T n k = r+s+oddCount T y d := by unfold y d; omega
  rw [e',a',Nat.cast_add,Nat.cast_add,pow_add,pow_add,← div_div,
      ← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ (zero_lt_one.trans_le speed_one).ne')]
  linarith only [cost,rest]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
theorem ok30 : check 30 11 = true := by decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
theorem ok52 : check 52 13 = true := by decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
theorem ok88 : check 88 13 = true := by decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
theorem ok145 : check 145 16 = true := by decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
theorem ok238 : check 238 17 = true := by decide +kernel

theorem checked : Cap 30 386 10 :=
  pair_cap (N:=52) (b:=8) ok30 (by decide) (by decide) (by decide)
    (pair_cap (N:=88) (b:=6) ok52 (by decide) (by decide) (by decide)
    (pair_cap (N:=145) (b:=4) ok88 (by decide) (by decide) (by decide)
    (pair_cap (N:=238) (b:=2) ok145 (by decide) (by decide) (by decide)
    (pair_cap (N:=386) (b:=0) ok238 (by decide) (by decide) (by decide)
    (last_cap 386)))))

noncomputable def coef : ℝ := 10.5
theorem coef_pos : 0 < coef := by norm_num [coef]

theorem start_cap (odd : n%2=1) (low : n < 2^30) :
    (oddCount T n k:ℝ) ≤ coef * speed^(sw n k) + 1544 := by
  have b := checked n k odd low
  have c : pref 386 / speed^10 ≤ coef := by norm_num [pref, lead, speed, coef]
  norm_num only [Nat.cast_ofNat] at b
  linarith only [b,mul_le_mul_of_nonneg_right c
    (pow_nonneg (zero_le_one.trans speed_one) (sw n k))]

/-- Split at an entry below 2^30. At the shared even input the two
logarithmic comparisons match, with only the cost of that entry.
The count budget restarts from a value below 2^30. -/
theorem split_account (n k : ℕ) (odd : n%2=1) (low : n < 2^30)
    (high : ∀ i, i ≤ k → 1990656 ≤ T^[i] n) :
    ∃ b s : ℕ, b+s = sw n k ∧
      (oddCount T n k : ℝ) ≤ coef*(speed^b+s)+1544*(s+1) ∧
      (k:ℝ)*log 2 - oddCount T n k * log 3 + log (z (T^[k] n)) ≤
        log (z n) + (s:ℝ)/1990656 + (b:ℝ)/2^30 := by
  induction k using Nat.strong_induction_on generalizing n with
  | _ k ih =>
    by_cases ok : CleanL 30 n k
    · refine ⟨sw n k,0,by omega,?_,?_⟩
      · simpa using start_cap (k:=k) odd low
      · simpa using clean_charge ok (fun i hi => (by decide : 0 < 1990656).trans_le (high i hi))
    unfold CleanL at ok
    push Not at ok
    obtain ⟨j,jk,ev,o,small⟩ := ok
    let d := k-(j+1)
    have eq : j+1+d = k := by unfold d; omega
    obtain ⟨b,s,l,h₁,c₁⟩ := ih j jk n odd low (fun i hi => high i (by omega))
    obtain ⟨b',s',r,h₂,c₂⟩ := ih d (by omega) (T^[j+1] n) o small (by
      intro i hi
      rw [← step_add]
      exact high _ (by omega))
    have total := oddCount_add n (j+1) d
    have cnt := sw_add n (j+1) d
    rw [eq,oddCount,ev,Nat.add_zero] at total
    rw [eq,sw_step,ite_eq_left ⟨ev,o⟩] at cnt
    refine ⟨b+b',s+s'+1,by omega,?_,?_⟩
    · rw [total,Nat.cast_add,pow_add]
      push_cast
      have save := mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (n:=b) speed_one))
        (sub_nonneg.mpr (one_le_pow₀ (n:=b') speed_one))
      linarith only [h₁,h₂,mul_nonneg coef_pos.le save]
    · have pos := high j jk.le
      have jump := even_base (by omega : 0 < T^[j] n) ev
      rw [← Function.iterate_succ_apply' T j n] at jump
      have add := entry (by decide : 0 < 1990656) (high (j+1) jk)
      rw [← step_add n (j+1) d,eq] at c₂
      rw [total]
      have time : (j:ℝ)+1+d=k := by exact_mod_cast eq
      push_cast at add ⊢
      rw [add_div (b:ℝ)]
      linarith only [c₁,c₂,jump,add,congrArg (fun x => x*log 2) time]


theorem gapa {k a : ℕ} (pos : 0 < (k:ℝ)*log 2 - a*log 3)
    (le : (k:ℝ)*log 2 - a*log 3 ≤ 22/1990656 + 22/2^30) : 47468 ≤ a := by
  obtain ⟨l₂,u₂,l₃,u₃⟩ := logs
  exact lattice 24727 15601 50508 31867 (by decide) (by decide) pos
    (by norm_num only [Nat.cast_ofNat]; linarith only [le,l₂,u₃]) (by norm_num only [Nat.cast_ofNat]; linarith only [u₂,l₃])

theorem gapb {k a : ℕ} (pos : 0 < (k:ℝ)*log 2 - a*log 3)
    (le : (k:ℝ)*log 2 - a*log 3 ≤ 7/1990656 + 22/2^30) : 190537 ≤ a := by
  obtain ⟨l₂,u₂,l₃,u₃⟩ := logs
  exact lattice 125743 79335 176251 111202 (by decide) (by decide) pos
    (by norm_num only [Nat.cast_ofNat]; linarith only [le,l₂,u₃]) (by norm_num only [Nat.cast_ofNat]; linarith only [u₂,l₃])

theorem narrow {a b s : ℕ} (pos : 0 < (k:ℝ)*log 2 - a*log 3)
    (num : b+s ≤ 22) (count : (a:ℝ) ≤ coef*(speed^b+s)+1544*(s+1))
    (mass : (k:ℝ)*log 2 - a*log 3 ≤ (s:ℝ)/1990656 + b/2^30) : False := by
  have low (q : ℕ) (le : s ≤ q) :
      (k:ℝ)*log 2 - a*log 3 ≤ (q:ℝ)/1990656 + 22/2^30 := by
    have hb : (b:ℝ) ≤ 22 := by exact_mod_cast (show b ≤ 22 by omega)
    have hs : (s:ℝ) ≤ q := by exact_mod_cast le
    linarith only [hb,hs,mass]
  have top (u v : ℕ) (le : b ≤ u) (sp : s ≤ v) :
      (a:ℝ) ≤ coef*(speed^u+v)+1544*(v+1) := by
    have hs : (s:ℝ) ≤ v := by exact_mod_cast sp
    have e := mul_le_mul_of_nonneg_left (add_le_add (pow_le_pow_right₀ speed_one le) hs)
      coef_pos.le
    linarith only [e,hs,count]
  have h1 := gapa pos (by simpa only [Nat.cast_ofNat] using low 22 (by omega))
  have b1 : 14 < b := by
    by_contra! le
    have a₀ : (47468:ℝ) ≤ a := by exact_mod_cast h1
    exact (not_lt_of_ge (a₀.trans (top 14 22 le (by omega)))) (by norm_num [coef,speed])
  have h2 := gapb pos (by simpa only [Nat.cast_ofNat] using low 7 (by omega))
  have b2 : 21 < b := by
    by_contra! le
    have a₀ : (190537:ℝ) ≤ a := by exact_mod_cast h2
    exact (not_lt_of_ge (a₀.trans (top 21 7 le (by omega)))) (by norm_num [coef,speed])
  have h3 := low 0 (by omega)
  norm_num only [Nat.cast_zero] at h3
  have h4 := S0203Aux.gap1 pos (by linarith only [h3])
  have a₀ : (10781274:ℝ) ≤ a := by exact_mod_cast h4
  exact (not_lt_of_ge (a₀.trans (top 22 0 (by omega) (by omega)))) (by norm_num [coef,speed])

end LowStart


open S0224Aux

theorem valley_large {n p : ℕ} (hn : 3 ≤ n) (hp : 0 < p) (cy : T^[p] n = n)
    (low : ∀ j, n ≤ T^[j] n) : 1990656 < n := by
  by_contra! h
  have pos : 0 < n := by omega
  have odd : n % 2 = 1 := by
    have step : n ≤ T n := low 1
    unfold T at step
    split at step <;> omega
  -- Each period starts at the odd minimum and contributes at least 1/n.
  have pay (k : ℕ) : (k : ℝ) / n ≤ H n (p * k) := by
    induction k with
    | zero => simp [H, mass, odds]
    | succ k ih =>
      rw [Nat.mul_succ, Nat.cast_succ, add_div]
      refine le_trans ?_ (Growth.H_mono n (Nat.add_le_add_left hp (p * k)))
      rw [H_step, Function.iterate_mul, Function.iterate_fixed cy, fee, ite_eq_left odd]
      exact add_le_add_left ih _
  have bound := S0249Aux.small n (p * n) pos h (fun j _ => lt_of_lt_of_le (by omega) (low j))
  have full := pay n
  rw [div_self (by positivity : (n : ℝ) ≠ 0)] at full
  linarith only [full, bound]


theorem period_bound {x p : ℕ} (hx : 3 ≤ x) (hp : 0 < p) (cy : T^[p] x = x) :
    23 ≤ sw x p := by
  obtain ⟨y,hy,loop,low,_,rot,_⟩ := S0220Aux.rotate hx hp cy
  change sw y p = sw x p at rot
  rw [← rot]
  have big := valley_large hy hp loop low
  have yp : 0 < y := by omega
  have odd : y%2=1 := by
    have s : y ≤ T y := low 1
    unfold T at s
    split at s <;> omega
  have cross := ((T003_proved.2 y p yp hp).mp loop).1
  have pos : 0 < (p:ℝ)*log 2 - oddCount T y p*log 3 := by
    have gap := log_lt_log (by positivity : (0:ℝ)<3^oddCount T y p)
      (show (3:ℝ)^oddCount T y p < 2^p by exact_mod_cast cross)
    rw [log_pow,log_pow] at gap
    exact sub_pos.mpr gap
  by_contra! h
  have few : sw y p ≤ 22 := by omega
  by_cases small : y < 2^30
  · obtain ⟨b,s,eq,c,m⟩ := LowStart.split_account y p odd small
      (fun i _ => big.le.trans (low i))
    rw [loop] at m
    exact LowStart.narrow pos (eq.le.trans few) c (by linarith only [m])
  have stay : ∀ j, j ≤ p → y ≤ T^[j] y := fun j _ => low j
  have top := S0203Aux.coarse (by omega : 2 ≤ y) hp cross stay
    (few.trans (by decide : 22 ≤ 33))
  have short := S0203Aux.no_large pos stay (few.trans (by decide : 22 ≤ 33)) top
  obtain ⟨b,s,eq,count,cost⟩ := S0203Aux.counts yp short stay
  change b+s = sw y p at eq
  have bill := cost (2^30) (by decide) (by omega)
  have cap : (b:ℝ)+s ≤ 22 := by exact_mod_cast (show b+s ≤ 22 by omega)
  push_cast at bill
  have lo := S0203Aux.gap1 pos (by linarith only [bill,cap,Nat.cast_nonneg (α:=ℝ) b])
  have hi : S0203Aux.rank b ≤ 1700000 := (S0203Aux.rank_le
    (show b ≤ 22 by omega)).trans (by decide +kernel)
  omega

end Collatz.P.S0294Aux

theorem Collatz.P.S0294 : Collatz.S.S0294 := by
  intro x p hx hp cy
  exact le_trans (by decide : 21 ≤ 23) (Collatz.P.S0294Aux.period_bound hx hp cy)
