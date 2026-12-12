import Collatz.S.S0213
import Collatz.P.S0070

/-!
# A run-sensitive gap estimate for paradoxical segments

An odd run starting at u costs at most 1/u in the logarithmic discrepancy,
independently of its length. If it is long it forces u to be large. If it
is short, its contribution to the odd count is small. We use both facts
with one common count of short runs.

We cut at the minimum odd input, use S0070 once and bound the suffix and
prefix in cyclic order. The boundary into the minimum is charged once.
Determinant-one bounds for (log 3)/(log 2) then allow **32**
even-to-odd switches. No bound on the initial value or on the length is
assumed. This refines the prefix and suffix estimates of S0114 and S0117.
-/

namespace Collatz.P.S0213Aux

open Real

set_option maxHeartbeats 1200000

/-! A one-sided approximation bound. The proof follows the two-dimensional
lattice argument in S0008. All the numerical comparisons use the same
short rational certificates for log(4/3) and log(9/8). -/

private theorem lattice (k a P Q R S : ℕ) (δ : ℝ)
    (det : P*S = Q*R + 1)
    (hp : 0 < (k:ℝ)*log 2 - (a:ℝ)*log 3)
    (hm : (k:ℝ)*log 2 - (a:ℝ)*log 3 ≤ δ)
    (hE : δ < (P:ℝ)*log 2 - (Q:ℝ)*log 3)
    (hF : (R:ℝ)*log 2 - (S:ℝ)*log 3 < 0) : P + R ≤ k := by
  let u : ℤ := (k:ℤ)*S - (a:ℤ)*R
  let v : ℤ := (a:ℤ)*P - (k:ℤ)*Q
  have det' : (P:ℤ)*S = (Q:ℤ)*R + 1 := by exact_mod_cast det
  have idk : (k:ℤ) = u*P + v*R := by
    dsimp [u,v]
    linear_combination -(k:ℤ)*det'
  have ida : (a:ℤ) = u*Q + v*S := by
    dsimp [u,v]
    linear_combination -(a:ℤ)*det'
  have idk' : (k:ℝ) = (u:ℝ)*P + (v:ℝ)*R := by exact_mod_cast idk
  have ida' : (a:ℝ) = (u:ℝ)*Q + (v:ℝ)*S := by exact_mod_cast ida
  let E : ℝ := (P:ℝ)*log 2 - (Q:ℝ)*log 3
  let F : ℝ := (R:ℝ)*log 2 - (S:ℝ)*log 3
  change δ < E at hE
  change F < 0 at hF
  have repr : (k:ℝ)*log 2 - (a:ℝ)*log 3 = (u:ℝ)*E + (v:ℝ)*F := by
    rw [idk',ida']
    unfold E F
    ring
  rw [repr] at hp hm
  have ep := (hp.trans_le hm).trans hE
  have hu : 1 ≤ u := by
    by_contra! h
    have hu' : (u:ℝ) ≤ 0 := by exact_mod_cast (show u ≤ 0 by omega)
    have hv' : 0 ≤ (v:ℝ) := by
      by_contra! h'
      have hk : (k:ℝ) ≤ 0 := idk'.trans_le (add_nonpos
        (mul_nonpos_of_nonpos_of_nonneg hu' (by positivity))
        (mul_nonpos_of_nonpos_of_nonneg h'.le (by positivity)))
      have hd : (k:ℝ)*log 2 - (a:ℝ)*log 3 ≤ 0 :=
        sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg hk (log_nonneg (by norm_num))).trans
          (mul_nonneg (by positivity) (log_nonneg (by norm_num))))
      exact hp.not_ge (repr.symm.trans_le hd)
    exact hp.not_ge (add_nonpos (mul_nonpos_of_nonpos_of_nonneg hu' ep.le)
      (mul_nonpos_of_nonneg_of_nonpos hv' hF.le))
  have hv : 1 ≤ v := by
    by_contra! h
    have hv' : (v:ℝ) ≤ 0 := by exact_mod_cast (show v ≤ 0 by omega)
    have hu' : (1:ℝ) ≤ u := by exact_mod_cast hu
    exact hE.not_ge (le_trans (le_add_of_le_of_nonneg (le_mul_of_one_le_left ep.le hu')
      (mul_nonneg_of_nonpos_of_nonpos hv' hF.le)) hm)
  have hz : (P:ℤ) + R ≤ k := idk ▸ by
    exact add_le_add (le_mul_of_one_le_left (by positivity) hu)
      (le_mul_of_one_le_left (by positivity) hv)
  exact_mod_cast hz

set_option maxRecDepth 4096 in
private theorem logs :
    (69314718055994530941723 : ℝ)/10^23 < log 2 ∧
    log 2 < 69314718055994530941724/10^23 ∧
    (109861228866810969139524 : ℝ)/10^23 < log 3 ∧
    log 3 < 109861228866810969139525/10^23 := by
  have hl := Real.sum_range_le_log_div (x := 1 / 7) (by norm_num) (by norm_num) 16
  have hu := Real.log_div_le_sum_range_add (x := 1 / 7) (by norm_num) (by norm_num) 16
  have hl' := Real.sum_range_le_log_div (x := 1 / 17) (by norm_num) (by norm_num) 12
  have hu' := Real.log_div_le_sum_range_add (x := 1 / 17) (by norm_num) (by norm_num) 12
  norm_num [Finset.sum_range_succ] at hl hu hl' hu'
  have h₁ : log ((4:ℝ)/3) = 2*log 2-log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (4:ℝ)=2^2 by norm_num,Real.log_pow]
    norm_num
  have h₂ : log ((9:ℝ)/8) = 2*log 3-3*log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (9:ℝ)=3^2 by norm_num,
      show (8:ℝ)=2^3 by norm_num,Real.log_pow,Real.log_pow]
    norm_num
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [hl,hu,hl',hu',h₁,h₂]

noncomputable def gap (k a : ℕ) := (k:ℝ)*log 2 - (a:ℝ)*log 3

/-- A succession of one-sided lower bounds for the logarithmic discrepancy. -/
private theorem separation {k a : ℕ} (hp : 0 < gap k a) :
    (gap k a ≤ 1/10^10 → 10439860591 ≤ k) ∧
    (gap k a ≤ 17/10^10 → 630138897 ≤ k) ∧
    (gap k a ≤ 5/10^9 → 272500658 ≤ k) ∧
    (gap k a ≤ 85/10^10 → 187363077 ≤ k) ∧
    (gap k a ≤ 6/10^8 → 17087915 ≤ k) := by
  obtain ⟨l₂,u₂,l₃,u₃⟩ := logs
  refine ⟨fun h => lattice k a 630138897 397573379 9809721694 6189245291 _ (by decide) hp h ?_ ?_,
    fun h => lattice k a 272500658 171928773 357638239 225644606 _ (by decide) hp h ?_ ?_,
    fun h => lattice k a 187363077 118212940 85137581 53715833 _ (by decide) hp h ?_ ?_,
    fun h => lattice k a 102225496 64497107 85137581 53715833 _ (by decide) hp h ?_ ?_,
    fun h => lattice k a 301994 190537 16785921 10590737 _ (by decide) hp h ?_ ?_⟩ <;>
    norm_num <;> linarith only [l₂,u₂,l₃,u₃]


/-! Height accounting. Measure the initial height by any integer B with
(n+1)^94 ≤ 2^B. One odd step then costs at most 55 height units since
3^94 < 2^149. Grouping consecutive odd steps yields the factor 149/94. -/

private lemma xadd (x k l : ℕ) : T^[k+l] x = T^[l] (T^[k] x) := by
  rw [add_comm, Function.iterate_add_apply]

private lemma oc_add (x k l : ℕ) :
    oddCount T x (k+l) = oddCount T x k + oddCount T (T^[k] x) l := by
  induction l with
  | zero => simp [oddCount]
  | succ l ih => rw [← add_assoc,oddCount,ih,xadd x k l,oddCount,add_assoc]

def sw (x k : ℕ) : ℕ :=
  ((Finset.range k).filter (fun i => T^[i] x % 2 = 0 ∧ T^[i+1] x % 2 = 1)).card

private lemma sw_step (x k : ℕ) :
    sw x (k+1) = sw x k + if T^[k] x%2=0 ∧ T^[k+1] x%2=1 then 1 else 0 := by
  unfold sw
  rw [Finset.range_add_one,Finset.filter_insert]
  split
  · rw [Finset.card_insert_of_notMem]
    intro h
    exact Nat.lt_irrefl _ (Finset.mem_range.mp (Finset.mem_filter.mp h).1)
  · simp

private lemma sw_mono (x : ℕ) {k l : ℕ} (h : k ≤ l) : sw x k ≤ sw x l :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))

private lemma sw_add (x k l : ℕ) : sw x (k+l) = sw x k + sw (T^[k] x) l := by
  induction l with
  | zero => rw [add_zero,show sw (T^[k] x) 0 = 0 from rfl,add_zero]
  | succ l ih =>
    rw [← add_assoc,sw_step,ih,sw_step (T^[k] x),xadd x k l,
      add_assoc k l 1,xadd x k (l+1),add_assoc]

private lemma positive {x : ℕ} (hx : 0 < x) (k : ℕ) : 0 < T^[k] x := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    generalize T^[k] x = y at *
    unfold T
    split <;> omega

private lemma height (x k B : ℕ) (h : (x+1)^94 ≤ 2^B) :
    (T^[k] x + 1)^94 ≤ 2^(B + 55*oddCount T x k) := by
  induction k with
  | zero => simpa [oddCount]
  | succ k ih =>
    rw [oddCount,Function.iterate_succ_apply']
    generalize T^[k] x = y at *
    rcases Nat.mod_two_eq_zero_or_one y with he | ho
    · rw [he,add_zero]
      exact le_trans (Nat.pow_le_pow_left (by simp [T,he];omega) _) ih
    · rw [ho,mul_add,mul_one,← add_assoc,pow_add 2 (B+_)]
      have step : 2*(T y+1) = 3*(y+1) := by simp [T,ho];omega
      apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℕ)^94)
      calc
        _ = 3^94 * (y+1)^94 := by rw [← mul_pow,step,mul_pow]
        _ ≤ 2^(94+55) * 2^(B+55*oddCount T x k) :=
          Nat.mul_le_mul (by decide) ih
        _ = _ := by rw [pow_add 2 94 55]; ac_rfl

/-- h counts long odd runs and s counts runs with at most 37 odd steps. -/
def Bound (B a h s : ℕ) : Prop :=
  94^h * (B+55*a) ≤ 149^h * (B+55*37*s)

private lemma join {B a b h s p t : ℕ}
    (x : Bound B a h s) (y : Bound (B+55*a) b p t) :
    Bound B (a+b) (h+p) (s+t) := by
  unfold Bound at *
  have ht := Nat.mul_le_mul_right (55*37*t) (Nat.pow_le_pow_left (by decide : 94 ≤ 149) h)
  calc
    _ = 94^h * (94^p * (B+55*a+55*b)) := by rw [pow_add];ring
    _ ≤ 94^h * (149^p * (B+55*a+55*37*t)) := Nat.mul_le_mul_left _ y
    _ = 149^p * (94^h * (B+55*a) + 94^h * (55*37*t)) := by ring
    _ ≤ 149^p * (149^h * (B+55*37*s) + 149^h * (55*37*t)) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add x ht)
    _ = _ := by rw [pow_add];ring


/-! An additive logarithmic charge. A whole odd run costs at most the
reciprocal of its first value. This is where counting runs rather than
individual steps improves the bound. -/

noncomputable def charge (x k : ℕ) :=
  gap k (oddCount T x k) + log (T^[k] x) - log x

def FloorAt (x k m : ℕ) : Prop := ∀ i < k, T^[i] x%2=1 → m ≤ T^[i] x

lemma FloorAt.left {x k l m : ℕ} (f : FloorAt x k m) (hle : l ≤ k) : FloorAt x l m :=
  fun i hi => f i (hi.trans_le hle)

lemma FloorAt.right {x k l m : ℕ} (f : FloorAt x (k+l) m) : FloorAt (T^[k] x) l m := by
  intro i hi
  rw [← xadd]
  exact f _ (by omega)

structure Profile (x k m h s : ℕ) : Prop where
  all : charge x k ≤ ((h:ℝ)+s)/m
  short : charge x k ≤ (s:ℝ)/m + (h:ℝ)/2^37
  count : ∀ B, (x+1)^94 ≤ 2^B → Bound B (oddCount T x k) h s

lemma Profile.append {x k l m h s p t : ℕ} (f : Profile x k m h s)
    (g : Profile (T^[k] x) l m p t) : Profile x (k+l) m (h+p) (s+t) := by
  have hc : charge x (k+l) = charge x k + charge (T^[k] x) l := by
    unfold charge gap
    rw [oc_add,xadd]
    push_cast
    ring
  constructor
  · rw [hc]
    refine (add_le_add f.all g.all).trans_eq ?_
    push_cast
    ring
  · rw [hc]
    refine (add_le_add f.short g.short).trans_eq ?_
    push_cast
    ring
  · intro B hb
    rw [oc_add]
    exact join (f.count B hb) (g.count _ (height _ _ _ hb))

lemma empty_profile (x m : ℕ) : Profile x 0 m 0 0 := by
  constructor <;> simp [charge,gap,oddCount,Bound]

lemma even_profile {x : ℕ} (hx : 0 < x) (he : x%2=0) (m : ℕ) :
    Profile x 1 m 0 0 := by
  have eq : oddCount T x 1 = 0 := by simp [oddCount,he]
  have hT : 2*T x = x := by simp [T,he];omega
  have hp : 0 < T x := by omega
  have hlog : log 2 + log (T x) = log x := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    exact congrArg Real.log (by exact_mod_cast hT)
  have hc : charge x 1 = 0 := by simp [charge,gap,eq,hlog]
  constructor <;> simp [hc,eq,Bound]

lemma run {x l : ℕ} (ho : ∀ i < l, T^[i] x % 2 = 1) :
    oddCount T x l = l ∧ 2^l*(T^[l] x+1) = 3^l*(x+1) := by
  induction l with
  | zero => simp [oddCount]
  | succ l ih =>
    obtain ⟨count,pow⟩ := ih (fun i hi => ho i (by omega))
    have hx := ho l (by omega)
    have step : 2*(T^[l+1] x+1) = 3*(T^[l] x+1) := by
      rw [Function.iterate_succ_apply']
      generalize T^[l] x = y at hx ⊢
      simp [T,hx]
      omega
    refine ⟨by rw [oddCount,count,hx],?_⟩
    rw [pow_succ,mul_assoc,step,mul_left_comm, pow,pow_succ']
    ac_rfl

lemma odd_profile {x l m : ℕ} (hx : 0 < x) (hm : 0 < m) (hl : 0 < l)
    (ho : ∀ i < l, T^[i] x % 2 = 1) (floor : FloorAt x l m) :
    ∃ h s, h+s = 1 ∧ Profile x l m h s := by
  obtain ⟨count,pow⟩ := run ho
  have hdiv : 2^l ∣ 3^l*(x+1) := ⟨T^[l] x+1,pow.symm⟩
  have cop : Nat.Coprime (2^l) (3^l) := Nat.Coprime.pow l l (by decide : Nat.Coprime 2 3)
  have hsize : 2^l ≤ x+1 := Nat.le_of_dvd (by omega) (cop.dvd_of_dvd_mul_left hdiv)
  have hstart : m ≤ x := floor 0 hl (ho 0 hl)
  have top : charge x l ≤ 1/(x:ℝ) := by
    have ht := positive hx l
    have hh : (2:ℝ)^l * T^[l] x ≤ (3:ℝ)^l * (x+1:ℝ) := by
      exact_mod_cast (Nat.mul_le_mul_left (2^l) (Nat.le_succ (T^[l] x))).trans_eq pow
    have hlog := Real.log_le_log (by positivity) hh
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_pow,Real.log_pow] at hlog
    have hsmall := Real.log_le_sub_one_of_pos (by positivity : 0 < ((x:ℝ)+1)/x)
    rw [Real.log_div (by positivity) (by positivity)] at hsmall
    have he : ((x:ℝ)+1)/x - 1 = 1/x := by field_simp;ring
    unfold charge gap
    rw [count]
    linarith only [hlog,hsmall,he]
  have hall := top.trans (one_div_le_one_div_of_le (by positivity : (0:ℝ) < m)
    (by exact_mod_cast hstart))
  by_cases h : l ≤ 37
  · refine ⟨0,1,rfl,?_,?_,?_⟩
    · simpa using hall
    · simpa using hall
    · intro B _
      rw [count]
      simp only [Bound,pow_zero,one_mul,mul_one]
      omega
  · refine ⟨1,0,rfl,?_,?_,?_⟩
    · simpa using hall
    · have hmin : 2^37 ≤ x := by
        have : 2^38 ≤ (2:ℕ)^l := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      simpa using top.trans (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2^37)
        (by exact_mod_cast hmin))
    · intro B hb
      have ht : 2^(l*94) ≤ (2:ℕ)^B := by rw [pow_mul];exact (Nat.pow_le_pow_left hsize _).trans hb
      have hz := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ht
      rw [count]
      simp only [Bound,pow_one,mul_zero,add_zero]
      omega


/-- Beginning of the terminal odd run, in a nonempty prefix ending odd. -/
private lemma cut (x k : ℕ) (ho : T^[k] x%2=1) :
    ∃ i ≤ k, (∀ t, i ≤ t → t ≤ k → T^[t] x%2=1) ∧
      (∀ p, i = p+1 → T^[p] x%2=0) := by
  induction k with
  | zero =>
    refine ⟨0,le_rfl,?_,by omega⟩
    intro t _ h
    rwa [show t=0 by omega]
  | succ k ih =>
    by_cases h : T^[k] x%2=0
    · refine ⟨k+1,le_rfl,?_,?_⟩
      · intro t h₁ h₂
        rwa [le_antisymm h₂ h₁]
      · intro p hp
        rwa [show p=k by omega]
    obtain ⟨i,hi,ht,hp⟩ := ih (by omega)
    refine ⟨i,by omega,?_,hp⟩
    intro t h₁ h₂
    rcases Nat.eq_or_lt_of_le h₂ with rfl|h'
    · exact ho
    · exact ht t h₁ (by omega)

private lemma before_run {x i m : ℕ} (hx : 0 < x)
    (ho : T^[i] x%2=1) (hp : ∀ p, i = p+1 → T^[p] x%2=0)
    (prev : ∀ p, i = p+1 → ∃ h s, h+s ≤ sw x p+1 ∧ Profile x p m h s) :
    ∃ h s, h+s ≤ sw x i ∧ Profile x i m h s := by
  cases i with
  | zero => exact ⟨0,0,Nat.zero_le _,empty_profile x m⟩
  | succ i =>
    obtain ⟨h,s,hs,f⟩ := prev i rfl
    have he := hp i rfl
    refine ⟨h,s,?_,f.append (even_profile (positive hx i) he m)⟩
    rw [sw_step,ite_eq_left ⟨he,ho⟩]
    exact hs

theorem profile {x m : ℕ} (hx : 0 < x) (hm : 0 < m) (k : ℕ) (f : FloorAt x k m) :
    ∃ h s, h+s ≤ sw x k+1 ∧ Profile x k m h s := by
  induction k using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => exact ⟨0,0,Nat.zero_le _,empty_profile x m⟩
    | succ k =>
      by_cases e : T^[k] x%2=0
      · obtain ⟨h,s,hs,hp⟩ := ih k (by omega) (f.left (by omega))
        exact ⟨h,s,Nat.le_trans hs (Nat.add_le_add_right (sw_mono x (by omega)) 1),
          hp.append (even_profile (positive hx k) e m)⟩
      obtain ⟨i,hi,run,prev⟩ := cut x k (by omega)
      obtain ⟨h,s,hs,hp⟩ := before_run (m:=m) hx (run i le_rfl hi) prev
        (fun p h => ih p (by omega) (f.left (by omega)))
      let l := k+1-i
      have add : i+l=k+1 := by unfold l;omega
      have hf : FloorAt (T^[i] x) l m := FloorAt.right (by rwa [add] : FloorAt x (i+l) m)
      have odd (t : ℕ) (ht : t < l) : T^[t] (T^[i] x)%2=1 := by
        rw [← xadd]
        exact run _ (by omega) (by omega)
      obtain ⟨u,v,hv,p⟩ := odd_profile (positive hx i) hm (by omega : 0 < l) odd hf
      have hle := sw_mono x (by omega : i ≤ k+1)
      have pp := hp.append p
      rw [add] at pp
      exact ⟨h+u,s+v,by omega,pp⟩

/-- The minimum odd input exists by S0070, and has only even predecessors
within the segment. Starting the accounting there saves one whole run. -/
lemma dip {x k : ℕ} (hx : 0 < x) (hneg : 3^oddCount T x k < 2^k)
    (rise : x ≤ T^[k] x) :
    ∃ i < k, T^[i] x%2=1 ∧ T^[i] x < k^15 ∧ FloorAt x k (T^[i] x) ∧
      ∀ p, i=p+1 → T^[p] x%2=0 := by
  classical
  obtain ⟨j,hj,ho,hs⟩ := Collatz.P.S0070 x k hx hneg rise
  have ex : ∃ y : ℕ, ∃ i < k, T^[i] x%2=1 ∧ T^[i] x=y :=
    ⟨_,j,hj,ho,rfl⟩
  obtain ⟨i,hi,odd,eq⟩ := Nat.find_spec ex
  have f : FloorAt x k (T^[i] x) := by
    intro t ht h
    rw [eq]
    exact Nat.find_min' ex ⟨t,ht,h,rfl⟩
  refine ⟨i,hi,odd,lt_of_le_of_lt (f j hj ho) hs,f,?_⟩
  rintro p rfl
  by_contra h
  have prev := f p (by omega) (by omega)
  rw [Function.iterate_succ_apply'] at prev
  generalize T^[p] x = y at h prev
  simp [T,h] at prev
  omega


theorem account {x k : ℕ} (hx : 0 < x) (hneg : 3^oddCount T x k < 2^k)
    (rise : x ≤ T^[k] x) :
    ∃ m h s : ℕ, 0 < m ∧ m < k^15 ∧ (∃ i < k, T^[i] x%2=1 ∧ T^[i] x=m) ∧ h+s ≤ sw x k+1 ∧
      gap k (oddCount T x k) ≤ ((h:ℝ)+s)/m ∧
      gap k (oddCount T x k) ≤ (s:ℝ)/m + (h:ℝ)/2^37 ∧
      ∀ B : ℕ, (m+1)^94 ≤ 2^B → Bound B (oddCount T x k) h s := by
  obtain ⟨i,hi,oi,small,f,prev⟩ := dip hx hneg rise
  let l := k-i
  let m := T^[i] x
  have hm : 0 < m := positive hx i
  have add : i+l = k := by unfold l;omega
  have tail : FloorAt m l m := FloorAt.right (by rwa [add] : FloorAt x (i+l) m)
  obtain ⟨p,t,hpt,q⟩ := profile hm hm l tail
  obtain ⟨h,s,hhs,z⟩ := before_run (m:=m) hx oi prev
    (fun p hp => profile hx hm p (f.left (by omega)))
  have pp := z.append q
  have hs := sw_add x i l
  rw [add] at pp hs
  change sw x k = sw x i + sw m l at hs
  have hg : gap k (oddCount T x k) ≤ charge x k := by
    have ho : (x:ℝ) ≤ T^[k] x := by exact_mod_cast rise
    have hle := Real.log_le_log (by positivity) ho
    unfold charge
    linarith
  refine ⟨m,h+p,s+t,hm,small,⟨i,hi,oi,rfl⟩,by omega,hg.trans pp.all,hg.trans pp.short,?_⟩
  intro B hb
  have last : T^[l] m = T^[k] x := by rw [← add,xadd]
  have he : (x+1)^94 ≤ 2^(B+55*oddCount T m l) := by
    apply le_trans _ (height m l B hb)
    rw [last]
    exact Nat.pow_le_pow_left (by omega) _
  have both := join (q.count B hb) (z.count _ he)
  have ho : oddCount T x k = oddCount T m l + oddCount T x i := by
    rw [← add,oc_add,add_comm (oddCount T x i)]
  rw [ho,add_comm h p,add_comm s t]
  exact both

/-! Turning the run counts into length bounds. A short run can be
treated as a regular run when its length information is not needed. -/

lemma Bound.weaken {B a h s : ℕ} (b : Bound B a h (s+1)) (hb : 94*37 ≤ B+55*37*s) :
    Bound B a (h+1) s := by
  have aux : 94 * (B + 55*37*(s+1)) ≤ 149 * (B+55*37*s) := by omega
  unfold Bound at *
  rw [pow_succ,pow_succ]
  calc
    _ = 94 * (94^h * (B+55*a)) := by ac_rfl
    _ ≤ 94 * (149^h * (B+55*37*(s+1))) := Nat.mul_le_mul_left _ b
    _ = 149^h * (94 * (B+55*37*(s+1))) := by ac_rfl
    _ ≤ 149^h * (149 * (B+55*37*s)) := Nat.mul_le_mul_left _ aux
    _ = _ := by ac_rfl

lemma Bound.pad {B a h s t : ℕ} (b : Bound B a h s) (ht : h ≤ t) : Bound B a t s := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le ht
  unfold Bound at *
  rw [pow_add,pow_add]
  calc
    _ = 94^d * (94^h * (B+55*a)) := by ac_rfl
    _ ≤ 149^d * (149^h * (B+55*37*s)) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) b
    _ = _ := by ac_rfl

lemma Bound.reduce {B a h s S H : ℕ} (b : Bound B a h s)
    (hs : S ≤ s) (ht : h+s ≤ H+S) (hb : 94*37 ≤ B+55*37*S) :
    Bound B a H S := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hs
  clear hs
  induction d generalizing h with
  | zero => exact b.pad (by omega)
  | succ d ih =>
    rw [← add_assoc] at b
    exact ih (b.weaken (by omega)) (by omega)


private lemma coarse {m a h s k : ℕ} (hk : 0 < k) (hm : m < k^15) (heads : h+s ≤ 33)
    (slope : 94*k ≤ 149*a+94)
    (bound : ∀ B : ℕ, (m+1)^94 ≤ 2^B → Bound B a h s) :
    k < 10439860591 := by
  let b := Nat.log 2 k
  have hz : 2^b ≤ k := Nat.pow_log_le_self 2 hk.ne'
  have up : k < 2^(b+1) := Nat.lt_pow_succ_log_self (by decide) _
  have power : (m+1)^94 ≤ 2^((b+1)*15*94) := by
    rw [pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (le_trans hm (Nat.pow_le_pow_left up.le 15)) _
  by_contra! big
  have hb : 33 ≤ b := by
    by_contra! small
    have : 2^(b+1) ≤ (2:ℕ)^33 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have t := (bound _ power).reduce (S:=0) (H:=33) (Nat.zero_le _) (by omega) (by omega)
  unfold Bound at t
  norm_num at t
  have est : k ≤ 200000000*(b+1) := by omega
  have not_small (u : ℕ) (hu : 33 ≤ u) : 200000000*(u+1) < 2^u := by
    induction u,hu using Nat.le_induction with
    | base => decide
    | succ u _ ih => rw [pow_succ]; omega
  exact (not_small b hb).not_ge (hz.trans est)

private lemma power_bound {m e : ℕ} (h : m < 2^e) : (m+1)^94 ≤ 2^(e*94) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left h _

private lemma slope_bound {k a : ℕ} (hd : gap k a ≤ 6/10^8) :
    94*k ≤ 149*a+94 := by
  obtain ⟨lo,_,_,hi⟩ := logs
  have hr : (94:ℝ)*k ≤ 149*a+94 := by
    unfold gap at hd
    have l := mul_le_mul_of_nonneg_left lo.le (Nat.cast_nonneg k)
    have u := mul_le_mul_of_nonneg_left hi.le (Nat.cast_nonneg a)
    linarith only [hd,l,u, Nat.cast_nonneg (α:=ℝ) a]
  exact_mod_cast hr

/-- The coarse estimate first gives m < 2^39. The next lattice bound
forces m < 2^35 and at least three short runs. These in turn make the
length less than 272500658, forcing at least eight short runs, then
thirteen. The remaining length is below the first admissible lattice point. -/
private lemma no_large_min {m a h s k : ℕ} (hk : 0 < k) (hm : m < k^15) (heads : h+s ≤ 33)
    (large : 1500000000 < m)
    (hp : 0 < gap k a) (all : gap k a ≤ ((h:ℝ)+s)/m)
    (mixed : gap k a ≤ (s:ℝ)/m + (h:ℝ)/2^37)
    (bound : ∀ B : ℕ, (m+1)^94 ≤ 2^B → Bound B a h s) : False := by
  obtain ⟨sep₁,sep₂,sep₃,sep₄,sep₅⟩ := separation hp
  have hpos : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have ht : (h:ℝ)+s ≤ 33 := by exact_mod_cast heads
  have hg : gap k a ≤ 6/10^8 := by
    apply all.trans
    rw [div_le_iff₀ hpos]
    have hi : (1500000000:ℝ) < m := by exact_mod_cast large
    linarith only [ht,hi]
  have slope := slope_bound hg
  have first := coarse hk hm heads slope bound
  have m39 : m < 2^39 := by
    by_contra! h
    apply first.not_ge
    apply sep₁
    apply all.trans
    rw [div_le_iff₀ hpos]
    have hh : (2:ℝ)^39 ≤ m := by exact_mod_cast h
    linarith only [hh,ht]
  have b39 := (bound _ (power_bound m39)).reduce (S:=0) (H:=33)
    (Nat.zero_le _) (by omega) (by decide)
  have second : k < 630138897 := by unfold Bound at b39;norm_num at b39;omega
  have m35 : m < 2^35 := by
    by_contra! h
    apply second.not_ge
    apply sep₂
    apply all.trans
    rw [div_le_iff₀ hpos]
    have hh : (2:ℝ)^35 ≤ m := by exact_mod_cast h
    linarith only [hh,ht]
  have cheap : gap k a ≤ (s:ℝ)/1500000000 + 33/2^37 := by
    refine mixed.trans (add_le_add ?_ ?_)
    · exact div_le_div_of_nonneg_left (by positivity) (by norm_num)
        (by exact_mod_cast large.le)
    · exact div_le_div_of_nonneg_right (by exact_mod_cast (show h ≤ 33 by omega)) (by positivity)
  have s3 : 3 ≤ s := by
    by_contra! h
    have hl : (s:ℝ) ≤ 2 := by exact_mod_cast (show s ≤ 2 by omega)
    exact second.not_ge (sep₂ (by linarith only [hl,cheap]))
  have base := bound _ (power_bound m35)
  have third : k < 272500658 := by
    have u := base.reduce (H:=30) s3 (by omega) (by decide)
    unfold Bound at u
    norm_num at u
    omega
  have s8 : 8 ≤ s := by
    by_contra! h
    have hl : (s:ℝ) ≤ 7 := by exact_mod_cast (show s ≤ 7 by omega)
    exact third.not_ge (sep₃ (by linarith only [hl,cheap]))
  have fourth : k < 187363077 := by
    have u := base.reduce (H:=25) s8 (by omega) (by decide)
    unfold Bound at u
    norm_num at u
    omega
  have s13 : 13 ≤ s := by
    by_contra! h
    have hl : (s:ℝ) ≤ 12 := by exact_mod_cast (show s ≤ 12 by omega)
    exact fourth.not_ge (sep₄ (by linarith only [hl,cheap]))
  have u := base.reduce (H:=20) s13 (by omega) (by decide)
  unfold Bound at u
  norm_num at u
  have := sep₅ hg
  omega


/-- Any paradoxical segment with at most 32 switches has a small odd input. -/
theorem thirty_two (n k : ℕ) (hn : 0 < n) (h : 3^oddCount T n k < 2^k)
    (rise : n ≤ T^[k] n) (heads : sw n k ≤ 32) :
    ∃ i, i < k ∧ T^[i] n % 2 = 1 ∧ T^[i] n ≤ 1500000000 := by
  have hk : 0 < k := by
    by_contra! hz
    obtain rfl : k=0 := by omega
    simp [oddCount] at h
  have hp : 0 < gap k (oddCount T n k) := by
    have hR : (3:ℝ)^oddCount T n k < 2^k := by exact_mod_cast h
    have u := Real.log_lt_log (by positivity) hR
    rw [Real.log_pow,Real.log_pow] at u
    exact sub_pos.mpr u
  obtain ⟨m,u,v,_,small,witness,runs,total,mixed,bound⟩ := account hn h rise
  have hmin : m ≤ 1500000000 := by
    by_contra! big
    exact no_large_min hk small (by omega : u+v ≤ 33) big hp total mixed bound
  obtain ⟨i,hi,oi,eq⟩ := witness
  exact ⟨i,hi,oi,eq.trans_le hmin⟩

end Collatz.P.S0213Aux

theorem Collatz.P.S0213 : Collatz.S.S0213 := by
  intro n k hn h rise heads
  exact Collatz.P.S0213Aux.thirty_two n k hn h rise (le_trans heads (by decide))
