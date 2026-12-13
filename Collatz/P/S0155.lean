import Collatz.S.S0155
import Collatz.P.S0153
import Mathlib.Data.Nat.Log
import Mathlib.Data.Set.Card
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Polynomially many slow descenders

The stationary inverse approach of lyapunov_weaver
(https://rstation.ai/problems/collatz/papers/127) and the conditional-digit
argument suggested by chj0850-ui in the S0155 notes motivate this proof.

Here all averages and predictors use finite blocks. Give a mod-81 inverse
rule a second choice of probability 1/512. If arbitrarily long blocks can
be expensive, average along one of them to produce a nearly invariant law
whose deep conditional digit distributions are seldom uniform.
The mean sum of squared conditional probabilities changes little at some
scale. At that scale, knowing the total time makes the next output digit
predictable, since two good predictions differing by a unit would force
near uniformity. But the time and output digits together identify the word
of choices, and no predictor can make so few mistakes on all this mass.

Thus a common block size gives a strict saving for every unit input.
Iterate the saving from 41, then spend it on independent four-step
branches to obtain the polynomial count at the exact ratio 14/29.
-/

namespace Collatz.P.S0155Aux

open Collatz Collatz.P.S0021Aux

def Unit3 (x : ℕ) : Prop := 3 ≤ x ∧ x % 3 ≠ 0

def First (n k : ℕ) : Prop := T^[k] n = 1 ∧ ∀ j, j < k → T^[j] n ≠ 1

def Slow (a b n : ℕ) : Prop := 0 < n ∧ Reaches T n 1 ∧
  ∀ k, T^[k] n = 1 → n ^ b * 3 ^ (a * k) ≤ 2 ^ (b * k)

def Family (a b x : ℕ) : Set ℕ := {n | Slow a b n ∧ n ≤ x}

def Many (a b : ℕ) : Prop := ∃ C D : ℕ, 0 < C ∧ ∀ x : ℕ,
  x ≤ C * (Family a b x).ncard ^ D

theorem dbl (x j : ℕ) : T^[j] (2 ^ j * x) = x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_assoc, Function.iterate_succ_apply, t2m, ih]

theorem Unit3.pow {x : ℕ} (hx : Unit3 x) (j : ℕ) : Unit3 (2 ^ j * x) := by
  induction j with
  | zero => simpa using hx
  | succ j ih =>
    rw [pow_succ', mul_assoc]
    unfold Unit3 at *
    omega

theorem select_odd {x : ℕ} (hx : Unit3 x) :
    ∃ j : ℕ, j ≤ 3 ∧ ((2^j*x)%9 = 2 ∨ (2^j*x)%9 = 8) := by
  obtain ⟨_, h⟩ := hx
  by_cases c0 : x%9 = 2 ∨ x%9 = 8
  · exact ⟨0, by decide, by simpa using c0⟩
  by_cases c1 : (2*x)%9 = 2 ∨ (2*x)%9 = 8
  · exact ⟨1, by decide, by simpa using c1⟩
  by_cases c2 : (4*x)%9 = 2 ∨ (4*x)%9 = 8
  · exact ⟨2, by decide, c2⟩
  refine ⟨3, by decide, ?_⟩
  change 8*x%9 = 2 ∨ 8*x%9 = 8
  have hm : x%9%3 ≠ 0 := by rwa [Nat.mod_mod_of_dvd x (by decide : 3 ∣ 9)]
  have hl := Nat.mod_lt x (by decide : 0 < 9)
  have e (a : ℕ) : a*x%9 = a*(x%9)%9 := by rw [Nat.mul_mod, Nat.mul_mod a (x%9) 9, Nat.mod_mod]
  rw [e 2] at c1
  rw [e 4] at c2
  rw [e 8]
  generalize x%9 = r at *
  interval_cases r <;> norm_num at *

theorem split_four {x : ℕ} (hx : Unit3 x) :
    ∃ y z, Unit3 y ∧ Unit3 z ∧ y ≠ z ∧ T^[4] y = x ∧ T^[4] z = x := by
  obtain ⟨j, hj, alt⟩ := select_odd hx
  let u := 2 ^ j * x
  have hu := (hx.pow j).1
  let v := (2*u - 1)/3
  have hv : Unit3 v := by unfold Unit3 v u; omega
  have odd : T v = u := tOi (by unfold u; omega)
  have ne : v ≠ 2*u := by unfold v u; omega
  have ev : Unit3 (2*u) := by simpa using (hx.pow j).pow 1
  refine ⟨2^(3-j)*v, 2^(3-j)*(2*u), hv.pow _, ev.pow _,
    fun eq => ne (Nat.eq_of_mul_eq_mul_left (by positivity) eq), ?_, ?_⟩
  · rw [show 4 = j + 1 + (3-j) by omega, Function.iterate_add_apply, dbl,
      Function.iterate_succ_apply, odd]
    exact dbl x j
  · rw [show 4 = j + 1 + (3-j) by omega, Function.iterate_add_apply, dbl,
      Function.iterate_succ_apply, t2m]
    exact dbl x j

theorem bush {x : ℕ} (hx : Unit3 x) (d : ℕ) :
    ∃ s : Finset ℕ, s.card = 2 ^ d ∧ ∀ y ∈ s, Unit3 y ∧ T^[4*d] y = x := by
  induction d generalizing x with
  | zero => exact ⟨{x}, by simp, by simpa using hx⟩
  | succ d ih =>
    obtain ⟨y,z,hy,hz,ne,ey,ez⟩ := split_four hx
    obtain ⟨s,hs,qs⟩ := ih hy
    obtain ⟨t,ht,qt⟩ := ih hz
    have dis : Disjoint s t := Finset.disjoint_left.mpr fun i hi hj =>
      ne ((qs i hi).2.symm.trans (qt i hj).2)
    refine ⟨s ∪ t, by rw [Finset.card_union_of_disjoint dis, hs, ht, pow_succ, mul_two], ?_⟩
    intro i hi
    rw [Nat.mul_succ, Nat.add_comm, Function.iterate_add_apply]
    rcases Finset.mem_union.mp hi with a | a
    · exact ⟨(qs i a).1, by rw [(qs i a).2, ey]⟩
    · exact ⟨(qt i a).1, by rw [(qt i a).2, ez]⟩

theorem one_two (j : ℕ) : T^[j] 1 ≤ 2 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    generalize T^[j] 1 = x at *
    unfold T
    split <;> omega

theorem First.prepend {n k y d : ℕ} (h : First n k)
    (big : 3 ≤ n) (reach : T^[d] y = n) : First y (d + k) := by
  refine ⟨by rw [Nat.add_comm, Function.iterate_add_apply, reach, h.1], ?_⟩
  intro j hj hit
  rcases le_total j d with le | le
  · have e : T^[d-j] 1 = n := by
      rw [← hit, ← Function.iterate_add_apply, Nat.sub_add_cancel le, reach]
    have := one_two (d-j)
    omega
  · exact h.2 (j-d) (by omega) (by
      rw [← reach, ← Function.iterate_add_apply, Nat.sub_add_cancel le, hit])

theorem size_pre {y k n : ℕ} (h : T^[k] y = n) : y ≤ 2^k * n := by
  have lo := powOcLe y k
  rw [h] at lo
  exact (Nat.le_mul_of_pos_left _ (by positivity)).trans lo

theorem slow_of_first {a b n t : ℕ} (base : 3^a ≤ 2^b)
    (pos : 0 < n) (h : First n t) (budget : a*t ≤ b*oddCount T n t) :
    Slow a b n := by
  refine ⟨pos, ⟨t,h.1⟩, ?_⟩
  intro k hk
  have early : t ≤ k := le_of_not_gt fun lt => h.2 k lt hk
  have endpt := powOcLe n t
  rw [h.1, mul_one] at endpt
  have bound : n ^ b * 3 ^ (a*t) ≤ 2 ^ (b*t) := calc
    _ ≤ n ^ b * 3 ^ (b*oddCount T n t) := by gcongr
    _ = (3 ^ oddCount T n t * n) ^ b := by
      rw [mul_pow, ← pow_mul, Nat.mul_comm b, Nat.mul_comm (n ^ b)]
    _ ≤ (2 ^ t) ^ b := Nat.pow_le_pow_left endpt _
    _ = _ := by rw [← pow_mul, Nat.mul_comm]
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le early
  rw [Nat.mul_add, Nat.mul_add, pow_add, pow_add, ← Nat.mul_assoc]
  apply Nat.mul_le_mul bound
  rw [pow_mul,pow_mul]
  exact Nat.pow_le_pow_left base _

theorem Family.finite (a b x : ℕ) : (Family a b x).Finite :=
  (Set.finite_Iic x).subset (fun _ h => h.2)

theorem Family.pos {a b x : ℕ} (base : 3^a ≤ 2^b) (hx : 0 < x) :
    0 < (Family a b x).ncard := by
  have f : First 1 0 := ⟨rfl, fun _ h => by omega⟩
  exact (Set.ncard_pos (Family.finite a b x)).mpr
    ⟨1, slow_of_first base (by decide) f (by simp), hx⟩

/-- At most 4a units of excess pay for one bit of branching. -/
theorem terminal_count {a b x n k d : ℕ} (base : 3^a ≤ 2^b)
    (unit : Unit3 n) (h : First n k)
    (budget : a*(4*d+k) ≤ b*oddCount T n k) (size : 2^(4*d)*n ≤ x) :
    2 ^ d ≤ (Family a b x).ncard := by
  obtain ⟨s,hs,all⟩ := bush unit d
  rw [← hs, ← Set.ncard_coe_finset]
  apply Set.ncard_le_ncard _ (Family.finite _ _ _)
  intro y hy
  obtain ⟨good,ey⟩ := all y (Finset.mem_coe.mp hy)
  have pos : 0 < y := lt_of_lt_of_le (by decide) good.1
  refine ⟨slow_of_first base pos (h.prepend unit.1 ey) ?_, (size_pre ey).trans size⟩
  rw [ocAdd, ey]
  exact budget.trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))

def Surplus (a b A K : ℕ) : Prop :=
  ∀ d : ℕ, ∃ n k : ℕ, Unit3 n ∧ First n k ∧
    a*(4*d+k) ≤ b*oddCount T n k ∧ n ≤ A * 2^(K*d)

theorem growth {a b A K : ℕ} (base : 3^a ≤ 2^b)
    (source : Surplus a b A K) (x : ℕ) :
    x ≤ A * 2^(4+K) * (Family a b x).ncard ^ (4+K) := by
  by_contra! lt
  have hp : 0 < x := by omega
  let N := (Family a b x).ncard
  have pn : 0 < N := Family.pos base hp
  let d := Nat.log 2 N + 1
  have ln : N < 2^d := Nat.lt_pow_succ_log_self (by decide) _
  have up : 2^d ≤ 2*N := by
    rw [show d = Nat.log 2 N + 1 from rfl, pow_succ']
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self _ pn.ne')
  obtain ⟨n,k,u,f,g,s⟩ := source d
  apply ln.not_ge
  apply terminal_count base u f g
  calc
    2^(4*d)*n ≤ 2^(4*d)*(A * 2^(K*d)) := Nat.mul_le_mul_left _ s
    _ = A * (2^d)^(4+K) := by
      rw [← pow_mul, Nat.mul_comm d, Nat.add_mul, pow_add]; ring
    _ ≤ A * (2*N)^(4+K) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left up _)
    _ = A * 2^(4+K) * N^(4+K) := by rw [mul_pow, Nat.mul_assoc]
    _ ≤ x := lt.le

theorem many_surplus {a b A K : ℕ} (base : 3^a ≤ 2^b) (pos : 0 < A)
    (source : Surplus a b A K) : Many a b :=
  ⟨A * 2^(4+K), 4+K, by positivity, growth base source⟩

theorem target_iff : Collatz.S.S0155 ↔ Many 14 29 := by
  have eq (x : ℕ) : Family 14 29 x = {n : ℕ | 0 < n ∧ n ≤ x ∧ Reaches T n 1 ∧
      ∀ k, T^[k] n = 1 → n ^ 29 * 3 ^ (14 * k) ≤ 2 ^ (29 * k)} := by
    ext n
    simp only [Family, Slow, Set.mem_ofPred_eq]
    tauto
  unfold Many Collatz.S.S0155
  simp_rw [eq]

/-- A bounded inverse step with a strictly positive amortized gain is
enough. It need not offer any second path, nor have fixed length. -/
def Gain (a b K : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ x, Unit3 x → ∃ y t, Unit3 y ∧ t ≤ K ∧ T^[t] y = x ∧
    a*t + f y + 1 ≤ b*oddCount T y t + f x

theorem iterate_gain {a b K : ℕ} {f : ℕ → ℕ} (g : Gain a b K f)
    (k : ℕ) :
    ∃ y t, Unit3 y ∧ First y t ∧ y ≤ 41 * 2^(K*k) ∧
      a*t + f y + k ≤ b*oddCount T y t + f 41 + a*69 := by
  induction k with
  | zero =>
    refine ⟨41,69,by unfold Unit3; decide, ⟨sdR, nh1Ok _ _ sdN⟩, by simp, ?_⟩
    omega
  | succ k ih =>
    obtain ⟨x,d,u,h,s,budget⟩ := ih
    obtain ⟨y,t,v,lt,e,gain⟩ := g x u
    refine ⟨y,t+d,v,h.prepend u.1 e,?_,?_⟩
    · calc
        y ≤ 2^t*x := size_pre e
        _ ≤ 2^K*(41*2^(K*k)) := Nat.mul_le_mul
          (Nat.pow_le_pow_right (by decide) lt) s
        _ = _ := by rw [Nat.mul_succ, pow_add]; ring
    · rw [Nat.mul_add, ocAdd, e, Nat.mul_add b]
      omega

theorem source_gain {a b K : ℕ} {f : ℕ → ℕ} (g : Gain a b K f) :
    Surplus a b (41 * 2^(K*(f 41+a*69))) (K*(a*4)) := by
  intro d
  obtain ⟨n,t,u,h,s,bal⟩ := iterate_gain g ((f 41+a*69) + a*4*d)
  refine ⟨n,t,u,h,?_,?_⟩
  · rw [Nat.mul_add, ← Nat.mul_assoc]
    omega
  · rw [Nat.mul_add K, ← Nat.mul_assoc K, pow_add, ← Nat.mul_assoc] at s
    exact s

theorem many_gain {a b K : ℕ} {f : ℕ → ℕ} (base : 3^a ≤ 2^b)
    (g : Gain a b K f) : Many a b :=
  many_surplus base (by positivity) (source_gain g)

theorem target_gain {K : ℕ} {f : ℕ → ℕ} (g : Gain 14 29 K f) : Collatz.S.S0155 :=
  target_iff.mpr (many_gain (by decide) g)

namespace Ladder

/-- Packed base-eight labels, indexed from the least significant digit. -/
def label (x : ℕ) : ℕ :=
  2661494379794135584223845406632562351417282748344944185250845893714878544 / 8^(x%81) % 8

/-- Base-256 potential, in units of 1/39 of a shortcut step. -/
def fee (x : ℕ) : ℕ :=
  331033337500772255850613899519992966058238161713263358447870208 / 256^(x%27) % 256

def back (x : ℕ) := (2^label x * x - 1) / 3

def bill (x : ℕ) := 39 * label x + fee (back x) - fee x

def test (r : ℕ) := decide (r % 3 = 0 ∨
    (1 ≤ label r ∧ label r ≤ 6 ∧ (2^(label r-1)*r%9 = 2 ∨ 2^(label r-1)*r%9 = 8) ∧
      fee r ≤ 39*label r + fee (back r) ∧ bill r ≤ 136))

theorem checked : cb test 81 = true := by decide +kernel

theorem label_shift (x h : ℕ) : label (x+81*h) = label x := by
  simp [label, Nat.add_mul_mod_self_left]

theorem back_shift {x : ℕ} (hx : 0 < x) (h : ℕ) :
    back (x+81*h) = back x + 27*(2^label x*h) := by
  unfold back
  rw [label_shift, Nat.mul_add, show 2^label x * (81*h) = 81*(2^label x*h) by ring]
  have : 0 < 2^label x*x := by positivity
  omega

theorem bill_shift {x : ℕ} (hx : 0 < x) (h : ℕ) :
    bill (x+81*h) = bill x := by
  unfold bill
  rw [back_shift hx, label_shift]
  simp only [fee, Nat.add_mul_mod_self_left, show 81*h = 27*(3*h) by ring]

theorem step {x : ℕ} (hx : Unit3 x) :
    Unit3 (back x) ∧ T^[label x] (back x) = x ∧
    oddCount T (back x) (label x) = 1 ∧
    bill x + fee x = 39*label x + fee (back x) ∧ bill x ≤ 136 := by
  have h := cbOk test 81 checked (x%81) (Nat.mod_lt _ (by decide))
  simp only [test, decide_eq_true_eq] at h
  obtain ⟨_,hx3⟩ := hx
  obtain ⟨p,_,a,b,c⟩ := h.resolve_left (by omega)
  have ex : x%81 + 81*(x/81) = x := Nat.mod_add_div _ _
  have hx' : 0 < x%81 := by omega
  have l : label (x%81) = label x := by simp [label]
  rw [← bill_shift hx' (x/81), ex] at c
  have z : fee (back (x%81)) = fee (back x) := by
    conv => rhs; rw [← ex, back_shift hx']
    simp [fee]
  rw [z,l,show fee (x%81) = fee x by simp [fee,Nat.mod_mod_of_dvd _ (by decide : 27 ∣ 81)]] at b
  refine ⟨?_,?_,?_,Nat.sub_add_cancel b,c⟩
  all_goals
    rw [l] at p a
    let j := label x - 1
    have lj : label x = j+1 := by unfold j; omega
    have act : 2^j*x%9 = 2 ∨ 2^j*x%9 = 8 := by
      have g : 2^j*x%9 = 2^j*(x%81)%9 := by
        rw [Nat.mul_mod, Nat.mul_mod (2^j) (x%81), Nat.mod_mod_of_dvd _ (by decide : 9 ∣ 81)]
      rwa [g]
    have bk : back x = (2*(2^j*x)-1)/3 := by unfold back; rw [lj,pow_succ',Nat.mul_assoc]
    have odd : T (back x) = 2^j*x := by rw [bk]; exact tOi (by omega)
  · have le := (Unit3.pow (x := x) ⟨by omega, hx3⟩ j).1
    unfold Unit3
    rw [bk]
    omega
  · rw [lj, Function.iterate_succ_apply,odd,dbl]
  · have ev (k : ℕ) : oddCount T (2^k*x) k = 0 := by
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ',Nat.mul_assoc,ocSL,t2m,ih]; omega
    rw [lj,ocSL,odd,ev,bk]
    omega

def act (x : ℕ) (b : Bool) := back (2^(if b then 6 else 0)*x)

def ticks (x : ℕ) (b : Bool) :=
  (if b then 6 else 0) + label (2^(if b then 6 else 0)*x)

def run (x : ℕ) : List Bool → ℕ
  | [] => x
  | b::w => run (act x b) w

def time (x : ℕ) : List Bool → ℕ
  | [] => 0
  | b::w => ticks x b + time (act x b) w

private theorem label_info {x : ℕ} (u : Unit3 x) :
    1 ≤ label x ∧ label x ≤ 6 ∧ back x % 2 = 1 := by
  have h := cbOk test 81 checked (x%81) (Nat.mod_lt _ (by decide))
  simp only [test, decide_eq_true_eq] at h
  have hx := u.2
  obtain ⟨p,q,a,_⟩ := h.resolve_left (by omega)
  rw [show label (x%81) = label x by simp [label]] at p q a
  refine ⟨p,q,?_⟩
  let j := label x - 1
  have g : 2^j*x%9 = 2^j*(x%81)%9 := by
    rw [Nat.mul_mod, Nat.mul_mod (2^j) (x%81), Nat.mod_mod_of_dvd _ (by decide : 9 ∣ 81)]
  have r : 2^j*x%9 = 2 ∨ 2^j*x%9 = 8 := by rwa [g]
  unfold back
  rw [show label x = j+1 by unfold j; omega, pow_succ', Nat.mul_assoc]
  omega

private theorem act_unit {x : ℕ} (u : Unit3 x) (b : Bool) : Unit3 (act x b) :=
  (step (u.pow (if b then 6 else 0))).1

theorem path {x : ℕ} (u : Unit3 x) (w : List Bool) :
    Unit3 (run x w) ∧ T^[time x w] (run x w) = x ∧
    oddCount T (run x w) (time x w) = w.length ∧ time x w ≤ 12*w.length := by
  induction w generalizing x with
  | nil => exact ⟨u,rfl,rfl,le_rfl⟩
  | cons b w ih =>
    let j : ℕ := if b then 6 else 0
    obtain ⟨v, reach, count, bound⟩ := ih (act_unit u b)
    obtain ⟨_, ts, os, _⟩ := step (u.pow j)
    have lim := (label_info (u.pow j)).2.1
    have hj : j ≤ 6 := by unfold j; split <;> decide
    have ev (k : ℕ) : oddCount T (2^k*x) k = 0 := by
      induction k with
      | zero => rfl
      | succ k hk => rw [pow_succ',Nat.mul_assoc,ocSL,t2m,hk]; omega
    have tr : T^[ticks x b] (act x b) = x := by
      change T^[j + label (2^j*x)] (back (2^j*x)) = x
      rw [Function.iterate_add_apply,ts,dbl]
    have oc : oddCount T (act x b) (ticks x b) = 1 := by
      change oddCount T (back (2^j*x)) (j + label (2^j*x)) = 1
      rw [Nat.add_comm,ocAdd,ts,os,ev]
    have ht : ticks x b ≤ 12 := by
      change j + label (2^j*x) ≤ 12
      omega
    rw [run,time,List.length_cons]
    refine ⟨v,?_,?_,by omega⟩
    · rw [Function.iterate_add_apply,reach,tr]
    · rw [Nat.add_comm,ocAdd,reach,count,oc]

private theorem act_shift {x : ℕ} (u : Unit3 x) (b : Bool) (h : ℕ) :
    ticks (x+81*h) b = ticks x b ∧
    act (x+81*h) b = act x b + 27*(2^ticks x b*h) := by
  let j : ℕ := if b then 6 else 0
  have pos : 0 < 2^j*x := lt_of_lt_of_le (by decide : 0 < 3) (u.pow j).1
  have sh : 2^j*(x+81*h) = 2^j*x + 81*(2^j*h) := by ring
  unfold ticks act
  rw [sh,label_shift,back_shift pos,pow_add]
  exact ⟨rfl,by ring⟩

theorem affine {x : ℕ} (u : Unit3 x) (w : List Bool) (h : ℕ) :
    time (x+27*3^w.length*h) w = time x w ∧
    run (x+27*3^w.length*h) w = run x w + 27*(2^time x w*h) := by
  induction w generalizing x h with
  | nil => simp [run,time]
  | cons b w ih =>
    have eq : 27*3^(w.length+1)*h = 81*(3^w.length*h) := by rw [pow_succ]; ring
    obtain ⟨a,c⟩ := act_shift u b (3^w.length*h)
    rw [show 27*(2^ticks x b*(3^w.length*h)) =
        27*3^w.length*(2^ticks x b*h) by ring] at c
    obtain ⟨d,e⟩ := ih (act_unit u b) (2^ticks x b*h)
    rw [List.length_cons,eq,time,time,run,run,a,c,d,e,pow_add]
    exact ⟨rfl,by ring⟩

/-- The affine correction is smaller than the modulus even when every step is odd. -/
private theorem correction (n k : ℕ) :
    ∃ c : ℕ, 2^k * T^[k] n = 3^oddCount T n k * n + c ∧ c + 2^k ≤ 3^k := by
  induction k with
  | zero => exact ⟨0,by simp [oddCount],by simp⟩
  | succ k ih =>
    obtain ⟨c,eq,bound⟩ := ih
    rw [Function.iterate_succ_apply',oddCount,pow_succ,pow_succ,Nat.mul_assoc]
    rcases Nat.mod_two_eq_zero_or_one (T^[k] n) with h | h
    · refine ⟨c,?_,by omega⟩
      rw [tTe h,h,Nat.add_zero,eq]
    · refine ⟨3*c + 2^k,?_,by omega⟩
      rw [tTo h,h,pow_succ]
      calc
        _ = 3*(2^k * T^[k] n) + 2^k := by ring
        _ = _ := by rw [eq]; ring

/-- At an odd point the count increases, so the count before it fixes its index. -/
private theorem odd_index {n i j : ℕ} (a : T^[i] n % 2 = 1) (b : T^[j] n % 2 = 1)
    (h : oddCount T n i = oddCount T n j) : i = j := by
  have strict {s t : ℕ} (odd : T^[s] n % 2 = 1) (lt : s < t) :
      oddCount T n s < oddCount T n t := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show s+1 ≤ t from lt)
    rw [ocAdd,oddCount,odd]
    omega
  exact le_antisymm (le_of_not_gt fun gt => (strict b gt).ne h.symm)
    (le_of_not_gt fun gt => (strict a gt).ne h)

private theorem recover {x : ℕ} (u : Unit3 x) {v w : List Bool} (l : v.length = w.length)
    (t : time x v = time x w) (e : run x v = run x w) : v = w := by
  induction v generalizing x w with
  | nil => cases w <;> simp_all only [List.length_nil,List.length_cons,Nat.zero_ne_add_one]
  | cons b v ih =>
    cases w with
    | nil => simp at l
    | cons c w =>
      rw [List.length_cons,List.length_cons,Nat.add_right_cancel_iff] at l
      rw [time,time] at t
      rw [run,run] at e
      obtain ⟨_,rv,ov,_⟩ := path (act_unit u b) v
      obtain ⟨_,rw',ow,_⟩ := path (act_unit u c) w
      have odd (d : Bool) : act x d % 2 = 1 :=
        (label_info (u.pow (if d then 6 else 0))).2.2
      have j : time (act x b) v = time (act x c) w := by
        apply odd_index (n := run (act x c) w)
        · rw [← e,rv,odd]
        · rw [rw',odd]
        · rw [ow,← e,ov,l]
      rw [j] at t
      have tb := Nat.add_right_cancel t
      have ne : ticks x false ≠ ticks x true := by
        have lo := (label_info (u.pow 6)).1
        have hi := (label_info (u.pow 0)).2.1
        change 0 + label (2^0*x) ≠ 6 + label (2^6*x)
        omega
      have bc : b = c := by
        cases b <;> cases c
        · rfl
        · exact (ne tb).elim
        · exact (ne tb.symm).elim
        · rfl
      subst c
      exact congrArg (List.cons b) (ih (act_unit u b) l j e)

theorem separate {x : ℕ} (u : Unit3 x) {v w : List Bool} (l : v.length = w.length)
    (t : time x v = time x w)
    (e : run x v % 3^(12*w.length) = run x w % 3^(12*w.length)) : v = w := by
  obtain ⟨_,rv,ov,_⟩ := path u v
  obtain ⟨_,rw',ow,bound⟩ := path u w
  obtain ⟨a,ha,ba⟩ := correction (run x v) (time x v)
  obtain ⟨b,hb,bb⟩ := correction (run x w) (time x w)
  rw [rv,ov,l,t] at ha
  rw [rw',ow] at hb
  rw [t] at ba
  have top := Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) bound
  have pos : 0 < (2 : ℕ)^time x w := by positivity
  have m : 3^w.length * run x v ≡ 3^w.length * run x w [MOD 3^(12*w.length)] :=
    mMod _ e
  have c : a ≡ b [MOD 3^(12*w.length)] := by
    apply Nat.ModEq.add_left_cancel m
    rw [← ha,← hb]
  have eq : a = b := c.eq_of_lt_of_lt (by omega) (by omega)
  rw [eq] at ha
  apply recover u l t
  exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (3 : ℕ)^w.length)
    (Nat.add_right_cancel (ha.symm.trans hb))

end Ladder
end Collatz.P.S0155Aux

namespace Collatz.P.S0155Aux.Noise

theorem scale (δ : ℝ) (hd : 0 < δ) (N : ℕ) :
    ∃ K : ℕ, ∀ v : ℕ → ℝ, (∀ i, 0 ≤ v i ∧ v i ≤ 1) →
      ∃ n : ℕ, 0 < n ∧ N ≤ n ∧ 13*n ≤ K ∧
        (∑ i ∈ Finset.range (12*n), (v (i+n) - v i)) ≤ δ * n := by
  obtain ⟨k, hk⟩ := exists_nat_gt (13 / δ)
  let K := (N + 1) * 13 ^ k
  refine ⟨K, ?_⟩
  intro v hv
  let S (m : ℕ) := ∑ i ∈ Finset.range m, v i
  by_contra hbad
  have step (n : ℕ) (hn : N + 1 ≤ n) (hK : 13 * n ≤ K) :
      δ * n < S (13 * n) - S n - S (12 * n) := by
    have h : δ * n < ∑ i ∈ Finset.range (12 * n), (v (i + n) - v i) :=
      lt_of_not_ge fun he => hbad ⟨n, by omega, by omega, hK, he⟩
    rw [Finset.sum_sub_distrib] at h
    unfold S
    rw [show 13 * n = n + 12 * n by omega, Finset.sum_range_add, add_sub_cancel_left]
    simpa only [Nat.add_comm n] using h
  -- At each scale the lower bound for the prefix average rises by δ / 13.
  have grow (j : ℕ) : ∀ m : ℕ, N + 1 ≤ m → m * 13 ^ j ≤ K →
      (j : ℝ) * δ * (↑(m * 13 ^ j : ℕ) : ℝ) ≤ 13 * S (m * 13 ^ j) := by
    induction j with
    | zero =>
      intro m _ _
      rw [Nat.cast_zero, zero_mul, zero_mul]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => (hv i).1)
    | succ j ih =>
      intro m hm hK
      have eq : m * 13 ^ (j + 1) = 13 * (m * 13 ^ j) := by
        rw [pow_succ, ← mul_assoc, mul_comm _ 13]
      rw [eq] at hK ⊢
      have hmn : m ≤ m * 13 ^ j := Nat.le_mul_of_pos_right _ (by positivity)
      have hs := step (m * 13 ^ j) (hm.trans hmn) hK
      have ha := ih m hm (by omega)
      have hb := ih (12 * m) (by omega) (by rw [mul_assoc]; omega)
      rw [mul_assoc 12 m, Nat.cast_mul, Nat.cast_ofNat] at hb
      rw [Nat.cast_succ, Nat.cast_mul, Nat.cast_ofNat]
      linarith only [hs, ha, hb]
  have hl : (k : ℝ) * δ * K ≤ 13 * S K := grow k (N + 1) le_rfl le_rfl
  have hu : S K ≤ K := calc
    S K ≤ ∑ _i ∈ Finset.range K, (1 : ℝ) := Finset.sum_le_sum fun i _ => (hv i).2
    _ = (K : ℝ) := by simp
  have hp : 0 < (K : ℝ) := by unfold K; positivity
  exact (not_lt_of_ge (hl.trans (mul_le_mul_of_nonneg_left hu (by norm_num))))
    (mul_lt_mul_of_pos_right ((div_lt_iff₀ hd).mp hk) hp)

end Collatz.P.S0155Aux.Noise


namespace Collatz.P.S0155Aux.NoisyCode

open Finset Real

noncomputable def miss (guess : ℕ → ℕ → ℕ → ℕ) (a z i : ℕ) : ℝ :=
  if z / 3^i % 3 = guess a i (z % 3^i) then 0 else 1

private theorem sum_injective_le {α β : Type} [DecidableEq β]
    (s : Finset α) (t : Finset β) (f : α → β)
    (hmem : ∀ x ∈ s, f x ∈ t)
    (hinj : ∀ x ∈ s, ∀ y ∈ s, f x = f y → x = y)
    (g : β → ℝ) (hg : ∀ y, 0 ≤ g y) :
    ∑ x ∈ s, g (f x) ≤ ∑ y ∈ t, g y := by
  have hi : Set.InjOn f ↑s := fun x hx y hy h => hinj x hx y hy h
  rw [← sum_image hi]
  apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => hg i)
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
  exact hmem x hx

private theorem digit_bound (t : ℕ) :
    ∑ d ∈ range 3, exp (-16 * (if d = t then (0 : ℝ) else 1)) ≤
      exp (1 / 32768) := by
  have h : exp (-16) ≤ 1 / 65536 := by
    rw [exp_neg, ← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    have h1 : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
    have h2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h1 16
    rw [← exp_nat_mul] at h2
    norm_num at h2
    exact h2
  refine le_trans ?_ (add_one_le_exp (1 / 32768))
  by_cases h0 : 0 = t
  · subst t
    norm_num [sum_range_succ]
    linarith
  by_cases h1 : 1 = t
  · subst t
    norm_num [sum_range_succ]
    linarith
  by_cases h2 : 2 = t
  · subst t
    norm_num [sum_range_succ]
    linarith
  · simp [sum_range_succ, h0, h1, h2]
    linarith

variable (guess : ℕ → ℕ → ℕ → ℕ)

private noncomputable def cost (a z k : ℕ) : ℝ :=
  ∑ i ∈ range k, miss guess a z i

private theorem cost_mod (a z k : ℕ) :
    cost guess a (z % 3^k) k = cost guess a z k := by
  apply sum_congr rfl
  intro i hi
  have hik : i < k := mem_range.mp hi
  have hdiv : 3^i * 3 ∣ (3 : ℕ)^k := by
    rw [← pow_succ]
    exact pow_dvd_pow 3 hik
  have hdigit : z % 3^k / 3^i % 3 = z / 3^i % 3 := by
    rw [← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd z hdiv,
      Nat.mod_mul_right_div_self]
  unfold miss
  rw [hdigit, Nat.mod_mod_of_dvd z (pow_dvd_pow 3 hik.le)]

/-- At most one of the three extensions of each prefix can be predicted correctly. -/
private theorem prefix_bound (a k : ℕ) :
    ∑ z ∈ range (3^k), exp (-16 * cost guess a z k) ≤
      exp (1 / 32768) ^ k := by
  induction k with
  | zero => simp [cost]
  | succ k ih =>
    let f (z : ℕ) := (z % 3^k, z / 3^k)
    let g (x : ℕ × ℕ) :=
      exp (-16 * cost guess a x.1 k) *
        exp (-16 * (if x.2 = guess a k x.1 then (0 : ℝ) else 1))
    have hdiv (z : ℕ) (hz : z ∈ range (3^(k+1))) : z / 3^k < 3 := by
      apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < (3 : ℕ)^k)).mpr
      rw [mul_comm, ← pow_succ]
      exact mem_range.mp hz
    have hmem (z : ℕ) (hz : z ∈ range (3^(k+1))) :
        f z ∈ range (3^k) ×ˢ range 3 :=
      mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)), mem_range.mpr (hdiv z hz)⟩
    have hinj : ∀ x ∈ range (3^(k+1)), ∀ y ∈ range (3^(k+1)), f x = f y → x = y := by
      intro x _ y _ heq
      have h := congrArg (fun q : ℕ × ℕ => q.1 + 3^k * q.2) heq
      simpa only [f, Nat.mod_add_div] using h
    calc
      _ = ∑ z ∈ range (3^(k+1)), g (f z) := by
        apply sum_congr rfl
        intro z hz
        have hc : cost guess a z (k+1) = cost guess a z k + miss guess a z k :=
          sum_range_succ _ _
        dsimp only [g, f]
        rw [hc, mul_add, exp_add, cost_mod]
        unfold miss
        rw [Nat.mod_eq_of_lt (hdiv z hz)]
      _ ≤ ∑ x ∈ range (3^k) ×ˢ range 3, g x :=
        sum_injective_le _ _ f hmem hinj g (fun _ => mul_nonneg (exp_nonneg _) (exp_nonneg _))
      _ ≤ (∑ z ∈ range (3^k), exp (-16 * cost guess a z k)) * exp (1 / 32768) := by
        rw [sum_product, sum_mul]
        apply sum_le_sum
        intro z _
        dsimp only [g]
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (digit_bound _) (exp_nonneg _)
      _ ≤ _ := by
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_right ih (exp_nonneg _)

private theorem code_bound (k : ℕ) (S : Finset (List Bool)) (A Z : List Bool → ℕ)
    (hA : ∀ w ∈ S, A w ≤ k)
    (hinj : ∀ v ∈ S, ∀ w ∈ S, A v = A w → Z v % 3^k = Z w % 3^k → v = w) :
    ∑ w ∈ S, exp (-16 * cost guess (A w) (Z w) k) ≤
      ((k + 1 : ℕ) : ℝ) * exp (1 / 32768) ^ k := by
  let f (w : List Bool) := (A w, Z w % 3^k)
  let g (x : ℕ × ℕ) := exp (-16 * cost guess x.1 x.2 k)
  have hmem (w) (hw : w ∈ S) : f w ∈ range (k+1) ×ˢ range (3^k) :=
    mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hA w hw)),
      mem_range.mpr (Nat.mod_lt _ (by positivity))⟩
  have hi : ∀ v ∈ S, ∀ w ∈ S, f v = f w → v = w := by
    intro v hv w hw h
    exact hinj v hv w hw (congrArg Prod.fst h) (congrArg Prod.snd h)
  calc
    _ = ∑ w ∈ S, g (f w) := by
      apply sum_congr rfl
      intro w _
      dsimp only [g, f]
      rw [cost_mod]
    _ ≤ ∑ x ∈ range (k+1) ×ˢ range (3^k), g x :=
      sum_injective_le _ _ f hmem hi g (fun _ => exp_nonneg _)
    _ ≤ ∑ _a ∈ range (k+1), exp (1 / 32768) ^ k := by
      rw [sum_product]
      exact sum_le_sum (fun a _ => prefix_bound guess a k)
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

/-- The exponential decay absorbs both the number of possible values of A and
the loss from shifting the tangent to n / 100000. -/
private theorem decay (n : ℕ) (hn : 48000000 ≤ n) :
    exp (16 * ((n : ℝ) / 100000)) *
      ((511 / 512 : ℝ)^n * (((12*n + 1 : ℕ) : ℝ) * exp (1 / 32768) ^ (12*n))) ≤ 1 := by
  have hn' : (48000000 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hbase : (511 / 512 : ℝ) ≤ exp (-1 / 512) := by
    linarith [add_one_le_exp (-1 / 512)]
  have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 511 / 512) hbase n
  have hpoly : 12 * (n : ℝ) + 1 ≤ exp (n / 2000) * exp (n / 2000) := by
    calc
      _ ≤ ((n : ℝ) / 2000 + 1) * (n / 2000 + 1) := by
        nlinarith [mul_le_mul_of_nonneg_right hn' hn0]
      _ ≤ _ := by
        exact mul_self_le_mul_self (by positivity) (add_one_le_exp _)
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hp (by positivity)) (exp_nonneg _)) ?_
  rw [← exp_nat_mul, ← exp_nat_mul]
  push_cast
  calc
    _ = (12 * (n : ℝ) + 1) *
        exp (16 * (n / 100000) + (n * (-1 / 512) + 12 * n * (1 / 32768))) := by
      rw [exp_add, exp_add]
      ring
    _ ≤ (exp (n / 2000) * exp (n / 2000)) * exp (-(n / 1000)) := by
      apply mul_le_mul hpoly _ (exp_nonneg _) (by positivity)
      apply exp_le_exp.mpr
      linarith
    _ = 1 := by
      rw [← exp_add, ← exp_add, show (n : ℝ) / 2000 + n / 2000 + -(n / 1000) = 0 by ring,
        exp_zero]

theorem lower : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ (S : Finset (List Bool)) (p : List Bool → ℝ) (A Z : List Bool → ℕ)
      (guess : ℕ → ℕ → ℕ → ℕ),
    (∀ w ∈ S, 0 ≤ p w ∧ p w ≤ (511 / 512 : ℝ)^n) →
    (∑ w ∈ S, p w) = 1 →
    (∀ w ∈ S, A w ≤ 12*n) →
    (∀ v ∈ S, ∀ w ∈ S, A v = A w → Z v % 3^(12*n) = Z w % 3^(12*n) → v = w) →
    (n : ℝ) / 100000 ≤ ∑ w ∈ S, p w * ∑ i ∈ range (12*n), miss guess (A w) (Z w) i := by
  refine ⟨48000000, ?_⟩
  intro n hn S p A Z guess hp hsum hA hinj
  let e (w : List Bool) := cost guess (A w) (Z w) (12*n)
  let t : ℝ := n / 100000
  change t ≤ ∑ w ∈ S, p w * e w
  have hweighted :
      ∑ w ∈ S, p w * exp (-16 * e w) ≤
        (511 / 512 : ℝ)^n * (((12*n + 1 : ℕ) : ℝ) * exp (1 / 32768) ^ (12*n)) := by
    calc
      _ ≤ (511 / 512 : ℝ)^n * ∑ w ∈ S, exp (-16 * e w) := by
        rw [mul_sum]
        exact sum_le_sum (fun w hw => mul_le_mul_of_nonneg_right (hp w hw).2 (exp_nonneg _))
      _ ≤ _ := mul_le_mul_of_nonneg_left (code_bound guess (12*n) S A Z hA hinj)
        (by positivity)
  have htan : 16 * t + 1 - 16 * (∑ w ∈ S, p w * e w) ≤ 1 := by
    calc
      _ = ∑ w ∈ S, ((16 * t + 1) * p w - 16 * (p w * e w)) := by
        rw [sum_sub_distrib, ← mul_sum, ← mul_sum, hsum, mul_one]
      _ ≤ exp (16 * t) * ∑ w ∈ S, p w * exp (-16 * e w) := by
        rw [mul_sum]
        apply sum_le_sum
        intro w hw
        calc
          _ = p w * ((16 * t + -16 * e w) + 1) := by ring
          _ ≤ p w * exp (16 * t + -16 * e w) :=
            mul_le_mul_of_nonneg_left (add_one_le_exp _) (hp w hw).1
          _ = _ := by rw [exp_add]; ring
      _ ≤ 1 := le_trans (mul_le_mul_of_nonneg_left hweighted (exp_nonneg _)) (decay n hn)
  linarith only [htan]

end Collatz.P.S0155Aux.NoisyCode
noncomputable section
namespace Collatz.P.S0155Aux.Noise

structure Law (U : ℕ → Prop) where
  E : (ℕ → ℝ) → ℝ
  const : ∀ c : ℝ, E (fun _ => c) = c
  add : ∀ f g, E (fun x => f x + g x) = E f + E g
  smul : ∀ (c : ℝ) f, E (fun x => c * f x) = c * E f
  mono : ∀ {f g : ℕ → ℝ}, (∀ x, U x → f x ≤ g x) → E f ≤ E g

variable {U : ℕ → Prop}

namespace Law

theorem sum (μ : Law U) {ι : Type*} (s : Finset ι) (F : ι → ℕ → ℝ) :
    μ.E (fun x => ∑ i ∈ s, F i x) = ∑ i ∈ s, μ.E (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, μ.const]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi, μ.add, ih]

theorem bounds (μ : Law U) {f : ℕ → ℝ} {a b : ℝ}
    (h : ∀ x, U x → a ≤ f x ∧ f x ≤ b) : a ≤ μ.E f ∧ μ.E f ≤ b := by
  constructor
  · exact (μ.const a).symm.le.trans (μ.mono fun x hx => (h x hx).1)
  · exact (μ.mono fun x hx => (h x hx).2).trans (μ.const b).le

end Law

def power (P : ℕ → Law U) (n : ℕ) (f : ℕ → ℝ) : ℕ → ℝ :=
  (fun g : ℕ → ℝ => fun x : ℕ => (P x).E g)^[n] f

def total (P : ℕ → Law U) (f : ℕ → ℝ) (n x : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, power P i f x

variable (P : ℕ → Law U)

namespace power

theorem zero (f : ℕ → ℝ) : power P 0 f = f := rfl

theorem succ (n : ℕ) (f : ℕ → ℝ) (x : ℕ) :
    power P (n+1) f x = (P x).E (power P n f) := by
  unfold power
  rw [Function.iterate_succ_apply']

theorem pow_add (m n : ℕ) (f : ℕ → ℝ) :
    power P (m+n) f = power P m (power P n f) :=
  Function.iterate_add_apply _ _ _ _

theorem const (n : ℕ) (c : ℝ) : power P n (fun _ => c) = fun _ => c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext x
    rw [succ, ih, (P x).const]

theorem add (n : ℕ) (f g : ℕ → ℝ) :
    power P n (fun x => f x + g x) = fun x => power P n f x + power P n g x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext x
    rw [succ, ih, (P x).add, succ, succ]

theorem smul (n : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    power P n (fun x => c * f x) = fun x => c * power P n f x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext x
    rw [succ, ih, (P x).smul, succ]

theorem mono (n : ℕ) {f g : ℕ → ℝ} (h : ∀ x, U x → f x ≤ g x) :
    ∀ x, U x → power P n f x ≤ power P n g x := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro x _
    rw [succ, succ]
    exact (P x).mono ih

theorem bounds (n : ℕ) {f : ℕ → ℝ} {a b : ℝ}
    (h : ∀ x, U x → a ≤ f x ∧ f x ≤ b) :
    ∀ x, U x → a ≤ power P n f x ∧ power P n f x ≤ b := by
  intro x hx
  constructor
  · simpa only [const] using
      (mono P n (f := fun _ => a) (g := f) (fun y hy => (h y hy).1) x hx)
  · simpa only [const] using
      (mono P n (f := f) (g := fun _ => b) (fun y hy => (h y hy).2) x hx)

end power

namespace total

theorem append (f : ℕ → ℝ) (n m x : ℕ) :
    total P f (n+m) x = total P f n x + total P (power P n f) m x := by
  unfold total
  rw [Finset.sum_range_add]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [Nat.add_comm n i, power.pow_add]

theorem bounds {f : ℕ → ℝ} {b : ℝ} (h : ∀ y, U y → 0 ≤ f y ∧ f y ≤ b)
    (n x : ℕ) (hx : U x) : 0 ≤ total P f n x ∧ total P f n x ≤ b * n := by
  constructor
  · exact Finset.sum_nonneg fun i _ => (power.bounds P i h x hx).1
  · calc
      total P f n x ≤ ∑ _ ∈ Finset.range n, b :=
        Finset.sum_le_sum fun i _ => (power.bounds P i h x hx).2
      _ = b * n := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]

end total

def timeLaw (T x : ℕ) (hT : 0 < (T : ℝ)) (hx : U x) : Law U where
  E f := total P f T x / T
  const c := by
    simp only [total, power.const, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact mul_div_cancel_left₀ c hT.ne'
  add f g := by simp only [total, power.add, Finset.sum_add_distrib, add_div]
  smul c f := by simp only [total, power.smul, ← Finset.mul_sum, mul_div_assoc]
  mono h := div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun i _ => power.mono P i h x hx) hT.le

-- Shifting the window changes only the two end blocks, both in [0, b * n].
theorem timeLaw_shift {T x : ℕ} (hT : 0 < (T : ℝ)) (hx : U x)
    (n : ℕ) {g : ℕ → ℝ} {b η : ℝ} (hg : ∀ y, U y → 0 ≤ g y ∧ g y ≤ b)
    (hη : b * n ≤ η * T) :
    |(timeLaw P T x hT hx).E (power P n g) - (timeLaw P T x hT hx).E g| ≤ η := by
  have h := total.append P g n T x
  rw [Nat.add_comm n T, total.append P g T n x] at h
  have h₁ := total.bounds P hg n x hx
  have h₂ := total.bounds P (power.bounds P T hg) n x hx
  change |total P (power P n g) T x / T - total P g T x / T| ≤ η
  rw [← sub_div, abs_div, abs_of_pos hT, div_le_iff₀ hT]
  exact le_trans (abs_le.mpr ⟨by linarith, by linarith⟩) hη

theorem extremal {U : ℕ → Prop} (P : ℕ → Law U) (f : ℕ → ℝ) (a : ℝ)
    (bounds : ∀ x, U x → 0 ≤ f x ∧ f x ≤ 20)
    (high : ∀ n : ℕ, 0 < n → ∃ x, U x ∧ a*n ≤ total P f n x)
    (ε : ℝ) (eps : 0 < ε) :
    ∃ (m : ℕ) (c : ℝ), 0 < m ∧ a ≤ c ∧ c ≤ 20 ∧
      (∀ x, U x → total P f m x ≤ c*m) ∧
      ∀ (K : ℕ) (δ : ℝ), 0 < δ → ∃ μ : Law U,
        (c-ε)*m ≤ μ.E (total P f m) ∧
        ∀ n, n ≤ K → ∀ g : ℕ → ℝ, (∀ x, U x → 0 ≤ g x ∧ g x ≤ 1) →
          |μ.E (power P n g) - μ.E g| ≤ δ := by
  -- Choose one block length before the invariance tolerance is specified.
  let S := {d : ℝ | d ≤ 20 ∧ ∃ m : ℕ, 0 < m ∧ ∀ x, U x → total P f m x ≤ d*m}
  have h20 : (20 : ℝ) ∈ S :=
    ⟨le_rfl, 1, one_pos, fun x hx => (total.bounds P bounds 1 x hx).2⟩
  have ha : a ∈ lowerBounds S := by
    rintro d ⟨_, m, hm, hd⟩
    obtain ⟨x, hx, hfx⟩ := high m hm
    exact (mul_le_mul_iff_left₀ (Nat.cast_pos.mpr hm : 0 < (m : ℝ))).mp
      (hfx.trans (hd x hx))
  have half := half_pos eps
  obtain ⟨c, hmem, hlt⟩ := exists_lt_of_csInf_lt (s := S) ⟨20, h20⟩
    (lt_add_of_pos_right (sInf S) half)
  have hac := ha hmem
  obtain ⟨hc, m, hm, hblock⟩ := hmem
  refine ⟨m, c, hm, hac, hc, hblock, ?_⟩
  intro K δ hδ
  obtain ⟨T, hT⟩ := exists_nat_gt (max (20 * (m : ℝ) / (ε / 2)) ((K : ℝ) / δ))
  obtain ⟨hmT, hKT⟩ := max_lt_iff.mp hT
  have hpos : 0 < (T : ℝ) := lt_of_le_of_lt (by positivity) hKT
  -- No block length can have uniform upper bound c - ε / 2.
  have start : ∃ x, U x ∧ (c - ε / 2) * T < total P f T x := by
    by_contra hn
    have hbad : c - ε / 2 ∈ S := by
      refine ⟨by linarith only [hc, half], T, Nat.cast_pos.mp hpos, ?_⟩
      exact fun x hx => le_of_not_gt fun h => hn ⟨x, hx, h⟩
    exact (not_lt.mpr (csInf_le ⟨a, ha⟩ hbad)) (by linarith only [hlt])
  obtain ⟨x, hx, hfx⟩ := start
  let μ := timeLaw P T x hpos hx
  refine ⟨μ, ?_, ?_⟩
  · have hmf : c - ε / 2 ≤ μ.E f := (le_div_iff₀ hpos).mpr hfx.le
    calc
      (c-ε)*m = ∑ _ ∈ Finset.range m, (c-ε) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ Finset.range m, μ.E (power P i f) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : (i : ℝ) ≤ m := Nat.cast_le.mpr (Finset.mem_range.mp hi).le
        have cost : 20 * (i : ℝ) ≤ ε / 2 * T := by
          rw [mul_comm (ε / 2)]
          exact (mul_le_mul_of_nonneg_left hi' (by norm_num)).trans
            ((div_le_iff₀ half).mp hmT.le)
        have close : -(ε / 2) ≤ μ.E (power P i f) - μ.E f :=
          neg_le_of_abs_le (timeLaw_shift P hpos hx i bounds cost)
        linarith only [hmf, close]
      _ = μ.E (total P f m) := (μ.sum (Finset.range m) (fun i => power P i f)).symm
  · intro n hn g hg
    apply timeLaw_shift P hpos hx n hg
    rw [one_mul, mul_comm δ]
    exact (Nat.cast_le.mpr hn).trans ((div_le_iff₀ hδ).mp hKT.le)

end Collatz.P.S0155Aux.Noise
end
noncomputable section
namespace Collatz.P.S0155Aux.Noise
open Finset
variable {U : ℕ → Prop}

namespace Lens

theorem eqavg (μ : Law U) {f g : ℕ → ℝ} (h : ∀ x, U x → f x = g x) :
    μ.E f = μ.E g :=
  le_antisymm (μ.mono fun x u => (h x u).le) (μ.mono fun x u => (h x u).ge)

theorem subavg (μ : Law U) (f g : ℕ → ℝ) :
    μ.E (fun x => f x - g x) = μ.E f - μ.E g := by
  simp_rw [show ∀ a b : ℝ, a - b = a + -1*b by intros; ring]
  rw [μ.add,μ.smul]

theorem sumavg {α : Type} (μ : Law U) (s : Finset α) (f : ℕ → α → ℝ) :
    μ.E (fun x => ∑ j ∈ s, f x j) = ∑ j ∈ s, μ.E (fun x => f x j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [μ.const]
  | @insert a s h ih => simp only [sum_insert h]; rw [μ.add,ih]

def localAt (U : ℕ → Prop) (k : ℕ) {α : Type} (f : ℕ → α) :=
  ∀ x y, U x → U y → x%3^k=y%3^k → f x=f y

def digit (k D x : ℕ) := x / 3^k % D
def cell (μ : Law U) (k r : ℕ) (f : ℕ → ℝ) :=
  μ.E (fun x => if x%3^k = r then f x else 0)
def prob (μ : Law U) (k D x a : ℕ) :=
  cell μ k (x%3^k) (fun y => if digit k D y = a then 1 else 0) /
    cell μ k (x%3^k) (fun _ => 1)
def energy (μ : Law U) (k D x : ℕ) :=
  ∑ a ∈ range D, (prob μ k D x a)^2
def V (μ : Law U) (k D : ℕ) := μ.E (energy μ k D)

theorem cell_sum (μ : Law U) (k : ℕ) (f : ℕ → ℝ) :
    ∑ r ∈ range (3^k), cell μ k r f = μ.E f := by
  unfold cell
  rw [← sumavg]
  exact eqavg μ fun x _ => by simp [Nat.mod_lt x (show 0 < 3^k by positivity)]

theorem p_local (μ : Law U) (k D : ℕ) : localAt U k (prob μ k D) := by
  intro x y _ _ h
  funext a
  simp only [prob,h]

theorem p_bound (μ : Law U) (k D x a : ℕ) :
    0 ≤ prob μ k D x a ∧ prob μ k D x a ≤ 1 := by
  unfold prob cell
  have nn (f : ℕ → ℝ) (h : ∀ y, 0 ≤ f y) : 0 ≤ μ.E f :=
    (μ.const 0).symm.le.trans (μ.mono fun y _ => h y)
  have base : 0 ≤ μ.E (fun y => if y%3^k=x%3^k then 1 else 0) :=
    nn _ fun y => by split <;> norm_num
  refine ⟨div_nonneg (nn _ fun y => by split <;> norm_num; split <;> norm_num) base,?_⟩
  rcases base.eq_or_lt with b | b
  · rw [← b,div_zero]; norm_num
  rw [div_le_iff₀ b,one_mul]
  apply μ.mono
  intro y _
  split <;> norm_num; split <;> norm_num

theorem cell_prob (μ : Law U) (k D r x a : ℕ) (h : x%3^k=r) :
    prob μ k D x a * cell μ k r (fun _ => 1) =
      cell μ k r (fun y => if digit k D y = a then 1 else 0) := by
  unfold prob
  rw [h]
  by_cases e : cell μ k r (fun _ => 1) = 0
  · rw [e,mul_zero]
    refine le_antisymm ((μ.const 0).symm.le.trans (μ.mono ?_)) ?_
    · intro y _
      split <;> norm_num; split <;> norm_num
    apply le_trans _ e.le
    apply μ.mono
    intro y _
    split <;> norm_num; split <;> norm_num
  exact div_mul_cancel₀ _ e

theorem sum_prob (μ : Law U) (k D x : ℕ) (hd : 0 < D) :
    (∑ a ∈ range D, prob μ k D x a) ≤ 1 := by
  let r := x%3^k
  have z : 0 ≤ cell μ k r (fun _ => 1) :=
    (μ.const 0).symm.le.trans (μ.mono fun y _ => by split <;> norm_num)
  rcases z.eq_or_lt with z|z
  · simp [prob,show cell μ k (x%3^k) (fun _ => 1) = 0 from z.symm]
  apply le_of_mul_le_mul_right _ z
  rw [one_mul, Finset.sum_mul]
  simp_rw [cell_prob μ k D r x _ rfl]
  unfold cell
  rw [← sumavg]
  apply μ.mono
  intro y _
  by_cases e : y%3^k = r
  · simp only [e,ite_true]
    rw [sum_eq_single_of_mem (digit k D y) (mem_range.mpr (Nat.mod_lt _ hd))]
    · simp
    intro j _ ne
    exact ite_eq_right (Ne.symm ne)
  simp [e]

theorem energy_bound (μ : Law U) (k D x : ℕ) (hd : 0 < D) :
    0 ≤ energy μ k D x ∧ energy μ k D x ≤ 1 := by
  unfold energy
  refine ⟨sum_nonneg fun i _ => sq_nonneg _,(sum_le_sum ?_).trans (sum_prob μ k D x hd)⟩
  intro i _
  rw [sq]
  exact mul_le_of_le_one_right (p_bound μ k D x i).1 (p_bound μ k D x i).2

theorem pull (μ : Law U) {k D : ℕ} (hd : 0 < D)
    (f : ℕ → ℕ → ℝ) (loc : localAt U k f) :
    μ.E (fun x => ∑ a ∈ range D, prob μ k D x a * f x a) =
    μ.E (fun x => f x (digit k D x)) := by
  rw [← cell_sum μ k,← cell_sum μ k (fun x => f x (digit k D x))]
  apply Finset.sum_congr rfl
  intro r _
  by_cases ex : ∃ z, U z ∧ z%3^k=r
  · obtain ⟨z,uz,hz⟩ := ex
    let a := ∑ d ∈ range D, f z d * prob μ k D z d
    calc
      _ = μ.E (fun x => a * (if x%3^k=r then 1 else 0)) := by
        apply eqavg
        intro x u
        split_ifs with c
        · simp only [mul_one]
          rw [loc x z u uz (c.trans hz.symm),p_local μ k D x z u uz (c.trans hz.symm)]
          simp only [a,mul_comm]
        simp
      _ = ∑ d ∈ range D, f z d * cell μ k r
          (fun y => if digit k D y=d then 1 else 0) := by
        rw [μ.smul]
        change a * cell μ k r (fun _ => 1) = _
        simp only [a,Finset.sum_mul,mul_assoc,cell_prob μ k D r z _ hz]
      _ = _ := by
        unfold cell
        simp_rw [← μ.smul]
        rw [← sumavg]
        apply eqavg
        intro x u
        by_cases c : x%3^k=r
        · rw [loc x z u uz (c.trans hz.symm)]
          simp only [c,ite_true]
          rw [sum_eq_single_of_mem (digit k D x) (mem_range.mpr (Nat.mod_lt _ hd))]
          · simp
          intro j _ ne
          exact mul_eq_zero_of_right _ (ite_eq_right (Ne.symm ne))
        simp [c]
  apply eqavg
  intro x u
  have ne : x%3^k ≠ r := fun e => ex ⟨x,u,e⟩
  simp [ne]

theorem observed (μ : Law U) (k D : ℕ) (hd : 0 < D) :
    μ.E (fun x => prob μ k D x (digit k D x)) = V μ k D := by
  unfold V energy
  simpa only [sq] using (pull μ hd _ (p_local μ k D)).symm

theorem perm_inj {D A : ℕ} (u : D.Coprime A) (b : ℕ) :
    Set.InjOn (fun d => (b+A*d)%D) ↑(range D) := by
  intro x hx y hy e
  have h : b+A*x ≡ b+A*y [MOD D] := e
  exact (Nat.ModEq.cancel_left_of_coprime u
    (Nat.ModEq.add_left_cancel (Nat.ModEq.refl b) h)).eq_of_lt_of_lt
      (mem_range.mp hx) (mem_range.mp hy)

theorem perm_image {D A : ℕ} (hd : 0 < D) (u : D.Coprime A) (b : ℕ) :
    (range D).image (fun d => (b+A*d)%D) = range D := by
  refine eq_of_subset_of_card_le ?_ (card_image_of_injOn (perm_inj u b)).ge
  intro x hx
  obtain ⟨_,_,rfl⟩ := mem_image.mp hx
  exact mem_range.mpr (Nat.mod_lt _ hd)

theorem perm_sum {D A : ℕ} (hd : 0 < D) (u : D.Coprime A) (b : ℕ) (f : ℕ → ℝ) :
    ∑ d ∈ range D, f ((b+A*d)%D) = ∑ d ∈ range D, f d := by
  rw [← sum_image (perm_inj u b),perm_image hd u]

theorem perm_hit {D A : ℕ} (hd : 0 < D) (u : D.Coprime A) (b : ℕ)
    {y : ℕ} (h : y < D) : ∃ d, d < D ∧ (b+A*d)%D = y := by
  have g := mem_range.mpr h
  rw [← perm_image hd u b] at g
  simpa only [mem_image,mem_range] using g

theorem cop (m t : ℕ) : Nat.Coprime (3^m) (2^t) :=
  ((show Nat.Coprime 3 2 by decide).pow_left m).pow_right t

theorem by_add {f : ℕ → α} {i : ℕ}
    (h : ∀ x, U x → ∀ d, f (x+3^i*d) = f x) :
    localAt U i f := by
  intro x y ux uy e
  have same : x+3^i*(y/3^i) = y+3^i*(x/3^i) := by
    have a := Nat.mod_add_div x (3^i)
    have b := Nat.mod_add_div y (3^i)
    omega
  exact (h x ux _).symm.trans ((congrArg f same).trans (h y uy _))

/-- Over one source cylinder the map is affine on the remaining digits. -/
structure Chart (U : ℕ → Prop) (k i : ℕ) (F A : ℕ → ℕ) : Prop where
  go : ∀ x, U x → ∀ d, A (x+3^k*d) = A x ∧
    F (x+3^k*d) = F x + 3^i*(2^A x*d)

def off (D b a s : ℕ) := (b + a*(D-s%D))%D

theorem off_spec {D : ℕ} (hd : 0 < D) (b a s : ℕ) :
    (off D b a s + a*s)%D = b%D := by
  unfold off
  rw [Nat.mod_add_mod,add_assoc,← Nat.mul_add]
  have e : D-s%D+s = D*(s/D+1) := by
    rw [mul_add,mul_one]
    have := Nat.mod_add_div s D
    have := Nat.mod_lt s hd
    omega
  rw [e, mul_left_comm a D,Nat.add_mul_mod_self_left]

theorem off_shift {D : ℕ} (hd : 0 < D) (b a s v : ℕ) :
    off D (b+a*v) a (s+v) = off D b a s := by
  have e : off D (b+a*v) a (s+v)+a*(s+v) ≡ off D b a s + a*(s+v) [MOD D] := by
    rw [Nat.ModEq,off_spec hd]
    conv => rhs; rw [mul_add,← add_assoc,← Nat.mod_add_mod,off_spec hd,Nat.mod_add_mod]
  exact (Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) e).eq_of_lt_of_lt
    (Nat.mod_lt _ hd) (Nat.mod_lt _ hd)

def bias (k i D : ℕ) (F A : ℕ → ℕ) (x : ℕ) :=
  off D (F x / 3^i) (2^A x) (x/3^k)

def reindex (k i D : ℕ) (F A : ℕ → ℕ) (x d : ℕ) :=
  (bias k i D F A x + 2^A x*d)%D

theorem actual {D : ℕ} (hd : 0 < D) (k i : ℕ) (F A : ℕ → ℕ) (x : ℕ) :
    reindex k i D F A x (digit k D x) = digit i D (F x) := by
  unfold reindex bias digit
  rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
  exact off_spec hd _ _ _

def moved (μ : Law U) (k i D : ℕ) (F A : ℕ → ℕ) (x d : ℕ) :=
  prob μ i D (F x) (reindex k i D F A x d)

theorem moved_local (μ : Law U) {k i D : ℕ} {F A : ℕ → ℕ}
    (hd : 0 < D) (h : Chart U k i F A) : localAt U k (moved μ k i D F A) := by
  apply by_add
  intro x u d
  funext r
  obtain ⟨m,v⟩ := h.go x u d
  simp only [moved,prob,reindex,bias,v,m,Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ (show 0 < 3^i by positivity),
    Nat.add_mul_div_left _ _ (show 0 < 3^k by positivity),off_shift hd]
  rfl

def loss (μ : Law U) (k i D : ℕ) (F A : ℕ → ℕ) (x : ℕ) : ℝ :=
  ∑ d ∈ range D, (prob μ k D x d - moved μ k i D F A x d)^2

theorem decompose (μ : Law U) {k i m : ℕ} {F A : ℕ → ℕ}
    (h : Chart U k i F A) :
    μ.E (loss μ k i (3^m) F A) = V μ k (3^m) + μ.E (fun x => energy μ i (3^m) (F x))
      - 2 * μ.E (fun x => prob μ i (3^m) (F x) (digit i (3^m) (F x))) := by
  let D := 3^m
  have hd : 0 < D := by unfold D; positivity
  have eq (x : ℕ) : loss μ k i D F A x = energy μ k D x + energy μ i D (F x) -
      2*(∑ d ∈ range D, prob μ k D x d * moved μ k i D F A x d) := by
    have r : ∑ d ∈ range D, (moved μ k i D F A x d)^2 = energy μ i D (F x) :=
      perm_sum hd (cop m (A x)) (bias k i D F A x) (fun d => (prob μ i D (F x) d)^2)
    rw [← r]
    unfold loss
    change _ = (∑ d ∈ range D, (prob μ k D x d)^2) + _ - _
    rw [← sum_add_distrib, Finset.mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun d _ => by ring
  rw [show loss μ k i (3^m) F A = _ from funext eq,subavg,μ.add,μ.smul,
    pull μ hd _ (moved_local μ hd h)]
  simp only [moved,actual hd,V,D]

def tol (D : ℕ) : ℝ := 1/(100000*(D:ℝ)^2)

def Flat (μ : Law U) (k D x : ℕ) : Prop :=
  ∀ a, a < D → ∀ b, b < D →
    prob μ k D x a ≤ prob μ k D x b + 1/(10000*(D:ℝ))

theorem close {μ : Law U} {k i D x : ℕ} {F A : ℕ → ℕ}
    (h : loss μ k i D F A x < tol D ^ 2) {d : ℕ} (l : d < D) :
    |prob μ k D x d - moved μ k i D F A x d| < tol D := by
  have h1 := lt_of_le_of_lt (single_le_sum
    (f := fun d => (prob μ k D x d - moved μ k i D F A x d)^2)
    (fun _ _ => sq_nonneg _) (mem_range.mpr l)) h
  have p : 0 ≤ tol D := by unfold tol; positivity
  simpa only [abs_of_nonneg p] using sq_lt_sq.mp h1

theorem walk_gap {m D u : ℕ} (de : D=3^m) (un : u%3 ≠ 0)
    (g : ℕ → ℝ) (δ : ℝ) (dp : 0 ≤ δ)
    (h : ∀ a, a < D → g a ≤ g ((a+u)%D) + δ) :
    ∀ a, a < D → ∀ b, b < D → g a ≤ g b + D*δ := by
  have hd : 0 < D := de ▸ by positivity
  have cp : Nat.Coprime D u := by
    rw [de]
    exact (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)).pow_left _
  intro a ha b hb
  obtain ⟨j,hj,e⟩ := perm_hit hd cp a hb
  have f (l : ℕ) : g a ≤ g ((a+u*l)%D) + l*δ := by
    induction l with
    | zero => simp [Nat.mod_eq_of_lt ha]
    | succ l ih =>
      have c := h _ (Nat.mod_lt (a+u*l) hd)
      rw [Nat.mod_add_mod] at c
      rw [Nat.mul_succ, ← add_assoc, Nat.cast_succ]
      linarith
  have q := f j
  rw [e] at q
  exact q.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast hj.le) dp))

theorem incompatible {μ : Law U} {k i m x : ℕ} {F A G B : ℕ → ℕ}
    (e : A x = B x) (r : F x % 3^i = G x % 3^i)
    (f : loss μ k i (3^m) F A x < tol (3^m) ^ 2)
    (g : loss μ k i (3^m) G B x < tol (3^m) ^ 2)
    (ne : F x / 3^i % 3 ≠ G x / 3^i % 3) (mp : 0 < m) :
    Flat μ k (3^m) x := by
  let D := 3^m
  have hd : 0 < D := by unfold D; positivity
  have hd3 : 3 ∣ D := dvd_pow_self 3 mp.ne'
  let y := bias k i D F A x
  let z := bias k i D G B x
  let u := D-y+z
  have hy : y < D := Nat.mod_lt _ hd
  have hu : u%3 ≠ 0 := by
    intro du
    have d : y%3 = z%3 := by unfold u at du; omega
    apply ne
    have a : (y+2^A x*(x/3^k)) % D = (F x / 3^i) % D := off_spec hd _ _ _
    have b : (z+2^B x*(x/3^k)) % D = (G x / 3^i) % D := off_spec hd _ _ _
    rw [e] at a
    have q (w : ℕ) : w % D % 3 = w % 3 := Nat.mod_mod_of_dvd _ hd3
    have h := congrArg (· % 3) a
    have h' := congrArg (· % 3) b
    simp only [q] at h h'
    rw [← h, ← h',Nat.add_mod,d,← Nat.add_mod]
  let p := prob μ i D (F x)
  have h (a : ℕ) (l : a < D) : p a ≤ p ((a+u)%D) + 2*tol D := by
    obtain ⟨j,lt,t⟩ := perm_hit hd (cop m (A x)) y l
    have eq : (a+u)%D = (z+2^B x*j)%D := by
      rw [← t,Nat.mod_add_mod]
      rw [show y+2^A x*j+u=z+2^B x*j+D by unfold u; rw [e]; omega, Nat.add_mod_right]
    have f1 := abs_lt.mp (close f lt)
    have g1 := abs_lt.mp (close g lt)
    have aa : moved μ k i D F A x j = p a := congrArg p t
    have bb : moved μ k i D G B x j = p ((a+u)%D) := by
      rw [eq]
      simp only [p,moved,prob,← r]
      rfl
    change -tol D < prob μ k D x j - moved μ k i D F A x j ∧ _ at f1
    change _ ∧ prob μ k D x j - moved μ k i D G B x j < tol D at g1
    linarith [f1.1,g1.2]
  have dp : 0 ≤ tol D := by unfold tol; positivity
  intro a ha b hb
  have c := walk_gap (m:=m) (D:=D) rfl hu p _ (by positivity) h
    (reindex k i D F A x a) (Nat.mod_lt _ hd)
    (reindex k i D F A x b) (Nat.mod_lt _ hd)
  change moved μ k i D F A x a ≤ moved μ k i D F A x b + (D:ℝ)*(2*tol D) at c
  have f1 := (abs_lt.mp (close f ha)).2
  have f2 := (abs_lt.mp (close f hb)).1
  have room : (D:ℝ)*(2*tol D) + 2*tol D ≤ 1/(10000*(D:ℝ)) := by
    have d1 : (1:ℝ) ≤ D := by exact_mod_cast hd
    unfold tol
    field_simp
    linarith
  linarith

open Classical in
def flag (μ : Law U) (k D x : ℕ) : ℝ := if Flat μ k D x then 1 else 0

theorem flag_nonneg (μ : Law U) (k D x : ℕ) : 0 ≤ flag μ k D x := by
  unfold flag
  split <;> norm_num

theorem flat_prob {μ : Law U} {k D x : ℕ} (hd : 0 < D) (flat : Flat μ k D x)
    (a : ℕ) (l : a < D) : prob μ k D x a ≤ (10001 / 10000:ℝ) / D := by
  have dp : 0 < (D:ℝ) := by exact_mod_cast hd
  have h := sum_le_sum (s:=range D) (fun b hb => flat a l b (mem_range.mp hb))
  rw [sum_const,card_range,nsmul_eq_mul,sum_add_distrib,
    sum_const,card_range,nsmul_eq_mul] at h
  have inv : (D:ℝ)*(1/(10000*(D:ℝ)))=1/10000 := by field_simp
  rw [le_div_iff₀ dp]
  linarith [sum_prob μ k D x hd]

def root (k D x : ℕ) := x%3^k + 3^k*D

theorem plus_unit {x k : ℕ} (u : Unit3 x) (kp : 0 < k) (d : ℕ) :
    Unit3 (x+3^k*d) := by
  have : 3 ∣ 3^k*d := dvd_mul_of_dvd_left (dvd_pow_self 3 kp.ne') d
  unfold Unit3 at *
  omega

theorem root_unit {x k D : ℕ} (u : Unit3 x) (kp : 0 < k) (hd : 0 < D) :
    Unit3 (root k D x) := by
  have t : 3 ∣ 3^k := dvd_pow_self 3 kp.ne'
  have p : 0 < 3^k*D := by positivity
  have d : 3 ∣ 3^k*D := dvd_mul_of_dvd_left t D
  have eq := Nat.mod_mod_of_dvd x t
  unfold Unit3 root at *
  omega

/-- At maximal mean price almost every conditional law is far from
uniform. Here the price test averages to at most 2m over all lifts. -/
theorem rare {μ : Law Unit3} {k m : ℕ} {c : ℝ} (kp : 0 < k)
    (mp : 0 < m) (hc : 2.02 ≤ c)
    (g : ℕ → ℝ) (cap : ∀ x, Unit3 x → 0 ≤ g x ∧ g x ≤ c*m)
    (period : ∀ x, Unit3 x → ∀ d, g (x+3^(k+m)*d) = g x)
    (avg : ∀ x, Unit3 x → (∑ d ∈ range (3^m), g (x+3^k*d)) ≤ ((3^m:ℕ):ℝ)*(2*m))
    (high : (c-1/100000000000)*m ≤ μ.E g) :
    μ.E (flag μ k (3^m)) ≤ 1/100000000 := by
  let D := 3^m
  have hd : 0 < D := by unfold D; positivity
  have dp : 0 < (D:ℝ) := by exact_mod_cast hd
  have pm : 0 < (m:ℝ) := by exact_mod_cast mp
  have cp : 0 ≤ c*(m:ℝ) := mul_nonneg (by linarith) pm.le
  let f (x a : ℕ) := g (root k D x + 3^k*a)
  have loc : localAt Unit3 k f := by
    intro x y _ _ r
    simp only [f,root,r]
  have eq : μ.E (fun x => ∑ a ∈ range D, prob μ k D x a * f x a) = μ.E g := by
    rw [pull μ hd _ loc]
    apply eqavg
    intro x u
    have ur := plus_unit (root_unit u kp hd) kp (digit k D x)
    apply by_add period _ _ ur u
    have a := Nat.mod_add_div x (3^k)
    have b : x = x%3^k+3^k*digit k D x + 3^(k+m)*(x/3^k/D) := by
      have t := Nat.mod_add_div (x/3^k) D
      rw [pow_add]
      change x = _ + (3^k*D)*_
      unfold digit
      conv => rhs; rw [add_assoc, mul_assoc, ← Nat.mul_add,t,a]
    have r : root k D x + 3^k*digit k D x = x%3^k + 3^k*digit k D x + 3^(k+m) := by
      unfold root D
      rw [pow_add]; ring
    rw [r,Nat.add_mod_right]
    conv => rhs; rw [b,Nat.add_mul_mod_self_left]
  have point (x : ℕ) (u : Unit3 x) :
      (∑ a ∈ range D, prob μ k D x a * f x a) ≤
        c*m - ((m:ℝ)/100) * flag μ k D x := by
    have base := root_unit u kp hd
    have h (a : ℕ) : 0 ≤ f x a ∧ f x a ≤ c*m := cap _ (plus_unit base kp a)
    unfold flag
    split
    next low =>
      have r : (∑ a ∈ range D, prob μ k D x a * f x a) ≤
          ((10001/10000:ℝ)/D)*((D:ℝ)*(2*m)) := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (avg _ base) (by positivity))
        rw [Finset.mul_sum]
        exact sum_le_sum fun a ha => mul_le_mul_of_nonneg_right
          (flat_prob hd low a (mem_range.mp ha)) (h a).1
      rw [← mul_assoc,div_mul_cancel₀ _ dp.ne'] at r
      nlinarith [mul_le_mul_of_nonneg_right hc pm.le]
    next =>
      rw [mul_zero,sub_zero]
      have j := mul_le_mul_of_nonneg_right (sum_prob μ k D x hd) cp
      rw [one_mul,Finset.sum_mul] at j
      exact (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a).2
        (p_bound μ k D x a).1).trans j
  have b := μ.mono point
  rw [eq,subavg,μ.const,μ.smul] at b
  change μ.E (flag μ k D) ≤ _
  apply le_of_mul_le_mul_left _ pm
  linarith

/-- A finite law on inverse words. F is the endpoint and A the total
number of shortcut steps. The two matrices have a common word index. -/
structure Batch (P : ℕ → Law U) (n : ℕ) where
  S : Finset (List Bool)
  p : List Bool → ℝ
  F : List Bool → ℕ → ℕ
  A : List Bool → ℕ → ℕ
  wt : ∀ w ∈ S, 0 ≤ p w ∧ p w ≤ (511/512:ℝ)^n
  mass : (∑ w ∈ S, p w) = 1
  act : ∀ g, ∀ x, U x → power P n g x = ∑ w ∈ S, p w * g (F w x)
  time : ∀ x, U x → ∀ w ∈ S, A w x ≤ 12*n
  inj : ∀ x, U x → ∀ v ∈ S, ∀ w ∈ S, A v x = A w x →
    F v x % 3^(12*n) = F w x % 3^(12*n) → v = w
  moves : ∀ w ∈ S, ∀ i, 3 ≤ i → Chart U (i+n) i (F w) (A w)

def Stable (P : ℕ → Law U) (μ : Law U) (K : ℕ) (δ : ℝ) : Prop :=
  ∀ n, n ≤ K → ∀ g : ℕ → ℝ, (∀ x, U x → 0 ≤ g x ∧ g x ≤ 1) →
    |μ.E (power P n g) - μ.E g| ≤ δ

namespace Batch

variable {P : ℕ → Law U} {n K : ℕ} {δ : ℝ} (b : Batch P n)

def mean (f : List Bool → ℝ) : ℝ := ∑ w ∈ b.S, b.p w * f w

theorem mean_const (a : ℝ) : b.mean (fun _ => a) = a := by
  rw [mean,← sum_mul,b.mass,one_mul]

theorem mean_add (f g : List Bool → ℝ) :
    b.mean (fun w => f w + g w) = b.mean f + b.mean g := by
  simp only [mean,mul_add,sum_add_distrib]

theorem mean_sub (f g : List Bool → ℝ) :
    b.mean (fun w => f w - g w) = b.mean f - b.mean g := by
  simp only [mean,mul_sub,sum_sub_distrib]

theorem mean_scale (a : ℝ) (f : List Bool → ℝ) :
    b.mean (fun w => a * f w) = a * b.mean f := by
  simp only [mean,Finset.mul_sum,mul_left_comm a]

theorem mean_sum (l : ℕ) (f : List Bool → ℕ → ℝ) :
    b.mean (fun w => ∑ i ∈ range l, f w i) =
    ∑ i ∈ range l, b.mean (fun w => f w i) := by
  simp only [mean,Finset.mul_sum]
  rw [sum_comm]

theorem mean_mono {f g : List Bool → ℝ} (h : ∀ w ∈ b.S, f w ≤ g w) :
    b.mean f ≤ b.mean g :=
  sum_le_sum fun w hw => mul_le_mul_of_nonneg_left (h w hw) (b.wt w hw).1

theorem mean_E (μ : Law U) (f : List Bool → ℕ → ℝ) :
    μ.E (fun x => b.mean (fun w => f w x)) = b.mean (fun w => μ.E (f w)) := by
  simp only [mean,sumavg,μ.smul]

theorem swap (μ : Law U) (f : ℕ → ℝ) :
    b.mean (fun w => μ.E (fun x => f (b.F w x))) = μ.E (power P n f) := by
  rw [← b.mean_E μ (fun w x => f (b.F w x))]
  exact eqavg μ fun x u => (b.act f x u).symm

def error (μ : Law U) (i D x : ℕ) :=
  b.mean (fun w => loss μ (i+n) i D (b.F w) (b.A w) x)

theorem mean_error (μ : Law U) (s : Stable P μ K δ) (nk : n ≤ K)
    {i : ℕ} (hi : 3 ≤ i) (m : ℕ) :
    μ.E (b.error μ i (3^m)) ≤ V μ (i+n) (3^m) - V μ i (3^m) + 3*δ := by
  let D := 3^m
  have hd : 0 < D := by unfold D; positivity
  let g (y : ℕ) := prob μ i D y (digit i D y)
  have eq : μ.E (b.error μ i D) = V μ (i+n) D + μ.E (power P n (energy μ i D))
      - 2*μ.E (power P n g) := by
    unfold error
    rw [b.mean_E μ (fun w => loss μ (i+n) i D (b.F w) (b.A w)),
      ← b.swap μ g, ← b.swap μ (energy μ i D),← b.mean_scale,
      ← b.mean_const (V μ (i+n) D),← b.mean_add,← b.mean_sub]
    unfold mean
    apply sum_congr rfl
    intro w hw
    exact congrArg (b.p w * ·) (decompose (m:=m) μ (b.moves w hw i hi))
  have h := (abs_le.mp (s n nk _ (fun x _ => energy_bound μ i D x hd))).2
  have e := (abs_le.mp (s n nk g (fun x _ => p_bound μ i D x _))).1
  have obs : μ.E g = V μ i D := observed μ i D hd
  have ev : μ.E (energy μ i D) = V μ i D := rfl
  change μ.E (b.error μ i D) ≤ V μ (i+n) D - V μ i D + 3*δ
  linarith only [eq,h,e,obs,ev]

open NoisyCode

def fits (μ : Law U) (x D a i r : ℕ) (w : List Bool) : Prop :=
   b.A w x = a ∧ b.F w x % 3^i = r ∧
   loss μ (i+n) i D (b.F w) (b.A w) x < tol D ^ 2

open Classical in
def predict (μ : Law U) (x D a i r : ℕ) : ℕ :=
  if h : ∃ w, b.fits μ x D a i r w then b.F (choose h) x / 3^i % 3 else 0

theorem predict_bound (μ : Law U) (x i : ℕ) {m : ℕ} (mp : 0 < m)
    (w : List Bool) :
    miss (b.predict μ x (3^m)) (b.A w x) (b.F w x) i ≤
      flag μ (i+n) (3^m) x + (1/(tol (3^m))^2) * loss μ (i+n) i (3^m) (b.F w) (b.A w) x := by
  classical
  let D := 3^m
  let v := loss μ (i+n) i D (b.F w) (b.A w) x
  have vp : 0 ≤ v := sum_nonneg fun _ _ => sq_nonneg _
  have tp : 0 < (tol D)^2 := by unfold tol D; positivity
  have cp : 0 ≤ 1/(tol D)^2 * v := by positivity
  have fp := flag_nonneg μ (i+n) D x
  change miss (b.predict μ x D) (b.A w x) (b.F w x) i ≤ flag μ (i+n) D x + 1/(tol D)^2*v
  unfold miss
  split
  · exact add_nonneg fp cp
  next ne =>
    by_cases fl : Flat μ (i+n) D x
    · rw [flag,ite_eq_left fl]
      exact le_add_of_nonneg_right cp
    have big : (tol D)^2 ≤ v := by
      by_contra! lt
      have ex : ∃ z, b.fits μ x D (b.A w x) i (b.F w x % 3^i) z := ⟨w,rfl,rfl,lt⟩
      rw [predict,dite_eq_left ex] at ne
      obtain ⟨a,r,y⟩ := Classical.choose_spec ex
      exact fl (incompatible a.symm r.symm lt y ne mp)
    exact le_add_of_nonneg_of_le fp
      (by rw [one_div,inv_mul_eq_div]; exact (one_le_div tp).mpr big)

def Lower (n : ℕ) : Prop :=
    ∀ (S : Finset (List Bool)) (p : List Bool → ℝ) (A Z : List Bool → ℕ)
      (guess : ℕ → ℕ → ℕ → ℕ),
    (∀ w ∈ S, 0 ≤ p w ∧ p w ≤ (511 / 512 : ℝ)^n) →
    (∑ w ∈ S, p w) = 1 →
    (∀ w ∈ S, A w ≤ 12*n) →
    (∀ v ∈ S, ∀ w ∈ S, A v = A w → Z v % 3^(12*n) = Z w % 3^(12*n) → v = w) →
    (n : ℝ) / 100000 ≤ ∑ w ∈ S, p w * ∑ i ∈ range (12*n), miss guess (A w) (Z w) i

theorem pad (guess : ℕ → ℕ → ℕ → ℕ) (a z l : ℕ) :
    ∑ i ∈ range l, miss guess a z i ≤
      3 + ∑ i ∈ range l, miss guess a z (i+3) := by
  have b : ∑ i ∈ range 3, miss guess a z i ≤ 3 := by
    calc
      _ ≤ ∑ _i ∈ range 3, (1:ℝ) := by
        apply sum_le_sum
        intro i _
        unfold miss
        split <;> norm_num
      _ = _ := by norm_num
  calc
    _ ≤ ∑ i ∈ range (3+l), miss guess a z i := by
      refine sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) ?_
      intro i _ _
      unfold miss
      split <;> norm_num
    _ ≤ _ := by
      rw [sum_range_add]
      simp only [Nat.add_comm 3]
      exact add_le_add_left b _

theorem point (μ : Law U) (x : ℕ) (u : U x) {m : ℕ} (mp : 0 < m) (lo : Lower n) :
    (n:ℝ)/100000 ≤ 3 + ∑ i ∈ range (12*n),
      (flag μ (i+3+n) (3^m) x + (1/(tol (3^m))^2)*b.error μ (i+3) (3^m) x) := by
  let D := 3^m
  let e (w : List Bool) (i : ℕ) := miss (b.predict μ x D) (b.A w x) (b.F w x) i
  have h : (n:ℝ)/100000 ≤ b.mean (fun w => ∑ i ∈ range (12*n), e w i) :=
    lo b.S b.p (fun w => b.A w x) (fun w => b.F w x) (b.predict μ x D)
      b.wt b.mass (b.time x u) (b.inj x u)
  refine h.trans ?_
  calc
    _ ≤ b.mean (fun w => 3 + ∑ i ∈ range (12*n), e w (i+3)) :=
      b.mean_mono fun w _ => pad _ _ _ _
    _ ≤ _ := by
      rw [b.mean_add,b.mean_const,b.mean_sum _ (fun w i => e w (i+3))]
      refine add_le_add_right (sum_le_sum fun i _ => ?_) _
      have t := b.mean_mono (fun w _ => b.predict_bound μ x (i+3) mp w)
      rw [b.mean_add,b.mean_const,b.mean_scale] at t
      exact t

theorem averaged (μ : Law U) {m : ℕ} (mp : 0 < m) (lo : Lower n) :
    (n:ℝ)/100000 ≤ 3 + ∑ i ∈ range (12*n),
      (μ.E (flag μ (i+3+n) (3^m)) + (1/(tol (3^m))^2)*μ.E (b.error μ (i+3) (3^m))) := by
  have h := μ.mono (fun x u => b.point μ x u mp lo)
  simp only [μ.const,μ.add,sumavg,μ.smul] at h
  exact h

end Batch

theorem expensive_shifts {P : ℕ → Law Unit3} {μ : Law Unit3} {K j m : ℕ}
    {δ c : ℝ} (st : Stable P μ K δ) (sd : δ ≤ 1/10000000000000)
    (le : j ≤ K) (mp : 0 < m) (hc : 2.02 ≤ c) (cap : c ≤ 20)
    (g : ℕ → ℝ) (cg : ∀ x, Unit3 x → 0 ≤ g x ∧ g x ≤ c*m)
    (cost : (c-1/10000000000000)*m ≤ μ.E g)
    (period : ∀ x, Unit3 x → ∀ d, power P j g (x+3^(j+3+m)*d) = power P j g x)
    (avg : ∀ x, Unit3 x → (∑ d ∈ range (3^m), power P j g (x+3^(j+3)*d)) ≤
      ((3^m:ℕ):ℝ)*(2*m)) :
    μ.E (flag μ (j+3) (3^m)) ≤ 1/100000000 := by
  have pm : 0 < (m:ℝ) := by exact_mod_cast mp
  have pp : 0 < 20*(m:ℝ) := by positivity
  have small (x : ℕ) (u : Unit3 x) :
      0 ≤ 1/(20*(m:ℝ))*g x ∧ 1/(20*(m:ℝ))*g x ≤ 1 := by
    rw [one_div,inv_mul_eq_div]
    exact ⟨div_nonneg (cg x u).1 pp.le, (div_le_one pp).mpr
      ((cg x u).2.trans (mul_le_mul_of_nonneg_right cap pm.le))⟩
  have e := (abs_le.mp (st j le _ small)).1
  rw [power.smul,μ.smul,μ.smul,←mul_sub,one_div,inv_mul_eq_div,le_div_iff₀ pp] at e
  refine rare (by omega) mp hc _ (power.bounds P j cg) period avg ?_
  linarith only [cost,e,mul_le_mul_of_nonneg_right sd pm.le,pm]

theorem insufficient {P : ℕ → Law Unit3} {μ : Law Unit3} {K n m : ℕ}
    {δ : ℝ} (st : Stable P μ K δ) (sd : δ ≤ (tol (3^m))^2/100000000)
    (mp : 0 < m) (hn : 1000000 ≤ n) (lt : 13*n ≤ K)
    (lo : Batch.Lower n) (b : Batch P n)
    (rf : ∀ j, j ≤ K → μ.E (flag μ (j+3) (3^m)) ≤ 1/100000000)
    (draw : ∑ i ∈ range (12*n), (V μ (i+n+3) (3^m) - V μ (i+3) (3^m)) ≤ δ*n) :
    False := by
  let D := 3^m
  let t := (tol D)^2
  have tp : 0 < t := by unfold t tol D; positivity
  have sn : 1000000 ≤ (n:ℝ) := by exact_mod_cast hn
  have pn : 0 ≤ (n:ℝ) := by positivity
  have h := b.averaged μ mp lo
  have per (i : ℕ) (hi : i ∈ range (12*n)) :
      μ.E (flag μ (i+3+n) D) + (1/t)*μ.E (b.error μ (i+3) D) ≤
        1/100000000 + (1/t)*(V μ (i+n+3) D - V μ (i+3) D + 3*δ) := by
    have l := mem_range.mp hi
    have v := b.mean_error μ st (by omega) (i:=i+3) (by omega) m
    rw [show i+3+n = i+n+3 by omega] at v ⊢
    exact add_le_add (rf _ (by omega)) (mul_le_mul_of_nonneg_left v (by positivity))
  have v := h.trans (add_le_add_right (sum_le_sum per) 3)
  rw [sum_add_distrib,← Finset.mul_sum,sum_add_distrib,sum_const,sum_const,card_range,
    nsmul_eq_mul,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat] at v
  have r : 1/t * (δ*n + (12*(n:ℝ))*(3*δ)) ≤ 37*n/100000000 := by
    rw [one_div,inv_mul_eq_div,div_le_iff₀ tp]
    change δ ≤ t/100000000 at sd
    linarith only [mul_le_mul_of_nonneg_right sd pn]
  have z := mul_le_mul_of_nonneg_left draw (show 0 ≤ 1/t by positivity)
  unfold D at v
  linarith only [v,z,r,sn]

/-- A finite-scale contradiction. Bias towards expensive digits makes the conditional
law nonuniform, which in turn lets a predictor recover too many output digits. -/
theorem cheap (P : ℕ → Law Unit3) (f : ℕ → ℝ)
    (bounds : ∀ x, Unit3 x → 0 ≤ f x ∧ f x ≤ 20)
    (shift : ∀ {x : ℕ}, Unit3 x → ∀ j m d : ℕ,
      power P j (total P f m) (x+3^(j+3+m)*d) = power P j (total P f m) x)
    (avg : ∀ {x : ℕ}, Unit3 x → ∀ j m : ℕ,
      (∑ d ∈ range (3^m), power P j (total P f m) (x+3^(j+3)*d)) ≤
        ((3^m:ℕ):ℝ)*(2*m))
    (batches : ∀ n, Batch P n) :
    ∃ n : ℕ, 0 < n ∧ ∀ x, Unit3 x → total P f n x < 2.02*n := by
  by_contra! high
  obtain ⟨m,c,mp,hc,cap,cm,hμ⟩ := extremal P f 2.02 bounds high
    (1/10000000000000) (by norm_num)
  let δ := min ((tol (3^m))^2/100000000) (1/10000000000000)
  have dp : 0 < δ := by unfold δ tol; positivity
  obtain ⟨N,lo⟩ := NoisyCode.lower
  obtain ⟨K,sk⟩ := scale δ dp (N+1000000)
  obtain ⟨μ,cost,s⟩ := hμ K δ dp
  have st : Stable P μ K δ := s
  have vb (i : ℕ) : 0 ≤ V μ (i+3) (3^m) ∧ V μ (i+3) (3^m) ≤ 1 :=
    μ.bounds (fun x _ => energy_bound μ (i+3) (3^m) x (by positivity))
  obtain ⟨n,_,hn,lt,draw⟩ := sk _ vb
  refine insufficient st (min_le_left _ _) mp (by omega : 1000000 ≤ n) lt
    (lo n (by omega)) (batches n) ?_ draw
  intro j le
  refine expensive_shifts st (min_le_right _ _) le mp hc cap (total P f m)
    (fun x u => ⟨(total.bounds P bounds m x u).1,cm x u⟩) cost
    (fun x u d => shift u j m d) (fun x u => avg u j m)

end Lens
end Collatz.P.S0155Aux.Noise
end

noncomputable section
namespace Collatz.P.S0155Aux.Ladder

open Collatz.P.S0155Aux.Noise

private def coin {x : ℕ} (u : Unit3 x) : Law Unit3 where
  E f := (511/512 : ℝ) * f (act x false) + (1/512 : ℝ) * f (act x true)
  const c := by ring
  add f g := by ring
  smul c f := by ring
  mono h := add_le_add
    (mul_le_mul_of_nonneg_left (h _ (act_unit u false)) (by norm_num))
    (mul_le_mul_of_nonneg_left (h _ (act_unit u true)) (by norm_num))

set_option linter.dupNamespace false in
def P (x : ℕ) : Law Unit3 := by
  classical
  exact if u : Unit3 x then coin u else
    { E := fun f => f 41
      const := fun _ => rfl
      add := fun _ _ => rfl
      smul := fun _ _ => rfl
      mono := fun h => h 41 (by unfold Unit3; decide) }

theorem P_eq {x : ℕ} (u : Unit3 x) (f : ℕ → ℝ) :
    (P x).E f = (511/512 : ℝ) * f (act x false) + (1/512 : ℝ) * f (act x true) := by
  rw [P, dite_eq_left u]
  rfl

def words (n : ℕ) : Finset (List Bool) :=
  match n with
  | 0 => {[]}
  | n + 1 => (words n).image (List.cons false) ∪ (words n).image (List.cons true)

def wt (w : List Bool) : ℝ :=
  match w with
  | [] => 1
  | b :: w => (if b then (1/512 : ℝ) else 511/512) * wt w

private theorem mem_words {n : ℕ} {w : List Bool} : w ∈ words n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [words]
  | succ n ih =>
    cases w with
    | nil => simp [words]
    | cons b w => cases b <;> simp [words, ih]

theorem word_length {n : ℕ} {w : List Bool} (hw : w ∈ words n) : w.length = n :=
  mem_words.mp hw

theorem word_weight {n : ℕ} {w : List Bool} (hw : w ∈ words n) :
    0 ≤ wt w ∧ wt w ≤ (511/512 : ℝ)^n := by
  rw [← word_length hw]
  clear hw
  induction w with
  | nil => norm_num [wt]
  | cons b w ih =>
    have hb : 0 ≤ (if b then (1/512 : ℝ) else 511/512) ∧
        (if b then (1/512 : ℝ) else 511/512) ≤ 511/512 := by cases b <;> norm_num
    rw [wt, List.length_cons, pow_succ']
    exact ⟨mul_nonneg hb.1 ih.1, mul_le_mul hb.2 ih.2 ih.1 (by norm_num)⟩

theorem formula (n : ℕ) (g : ℕ → ℝ) {x : ℕ} (u : Unit3 x) :
    power P n g x = ∑ w ∈ words n, wt w * g (run x w) := by
  induction n generalizing x with
  | zero => simp [power.zero, words, wt, run]
  | succ n ih =>
    have hd : Disjoint ((words n).image (List.cons false)) ((words n).image (List.cons true)) := by
      rw [Finset.disjoint_left]
      intro w h0 h1
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h0
      obtain ⟨d, _, h⟩ := Finset.mem_image.mp h1
      cases h
    have hi (b : Bool) : Set.InjOn (List.cons b) ↑(words n) :=
      fun _ _ _ _ h => (List.cons.inj h).2
    rw [power.succ, P_eq u, ih (act_unit u false), ih (act_unit u true), words,
      Finset.sum_union hd, Finset.sum_image (hi false), Finset.sum_image (hi true)]
    simp [wt, run, Finset.mul_sum, mul_assoc]

theorem word_sum (n : ℕ) : (∑ w ∈ words n, wt w) = 1 := by
  have u : Unit3 41 := by unfold Unit3; decide
  simpa only [power.const, mul_one] using (formula n (fun _ => 1) u).symm

def rate (x : ℕ) : ℝ := (bill x : ℝ) / 39

private theorem total_succ (n x : ℕ) :
    total P rate (n+1) x = rate x + (P x).E (total P rate n) := by
  unfold total
  rw [Finset.sum_range_succ', add_comm, power.zero, (P x).sum]
  simp only [power.succ]

private theorem low_branch (f : Bool → ℝ) (t : ℝ)
    (h : (511/512 : ℝ) * f false + (1/512 : ℝ) * f true ≤ t) :
    ∃ b, f b ≤ t := by
  by_cases h0 : f false ≤ t
  · exact ⟨false, h0⟩
  · exact ⟨true, by linarith⟩

-- The exceptional step adds at most 1024 / 512 to the expected cost.
private theorem choose_step (n : ℕ) {x : ℕ} (u : Unit3 x) :
    ∃ b, 39 * (ticks x b : ℝ) + fee (act x b) + 39 * total P rate n (act x b) ≤
      fee x + 39 * total P rate (n+1) x + 2 := by
  have h0 : 39 * (ticks x false : ℝ) + fee (act x false) = (bill x : ℝ) + fee x := by
    have e : 39 * ticks x false + fee (act x false) = bill x + fee x := by
      simpa [ticks, act] using (step u).2.2.2.1.symm
    exact_mod_cast e
  have h1 : 39 * (ticks x true : ℝ) + fee (act x true) ≤ 1024 := by
    have ht : ticks x true ≤ 12 := by simpa [time] using (path u [true]).2.2.2
    have hf : fee (act x true) < 256 := Nat.mod_lt _ (by decide)
    have e : 39 * ticks x true + fee (act x true) ≤ 1024 := by omega
    exact_mod_cast e
  have hn : 0 ≤ (bill x : ℝ) + fee x := by positivity
  apply low_branch
  rw [total_succ, P_eq u]
  unfold rate
  linarith only [h0, h1, hn]

theorem expense (n : ℕ) {x : ℕ} (u : Unit3 x) :
    ∃ w ∈ words n, 39 * (time x w : ℝ) + fee (run x w) ≤
      fee x + 39 * total P rate n x + 2 * n := by
  induction n generalizing x with
  | zero => simp [words, time, run, total]
  | succ n ih =>
    obtain ⟨b, hb⟩ := choose_step n u
    obtain ⟨w, hw, h⟩ := ih (act_unit u b)
    refine ⟨b :: w, mem_words.mpr (by rw [List.length_cons, word_length hw]), ?_⟩
    rw [time, run, Nat.cast_add, Nat.cast_succ]
    linarith only [hb, h]

end Collatz.P.S0155Aux.Ladder
end

noncomputable section
namespace Collatz.P.S0155Aux.Ladder

open Collatz.P.S0155Aux.Noise Collatz.P.S0021Aux

private def haarRow (r : ℕ) := decide (r % 3 = 0 ∨
  bill r + bill (r+27) + bill (r+54) = 233)

private theorem haarRows : cb haarRow 27 = true := by decide +kernel

-- Moving the start of a row by 27 just cycles its three entries.
private theorem bill_row {x : ℕ} (u : x % 3 ≠ 0) :
    bill x + bill (x+27) + bill (x+54) = 233 := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases h : x < 27
    · have e := cbOk haarRow 27 haarRows x h
      simp only [haarRow, decide_eq_true_eq] at e
      exact e.resolve_left u
    · have e := ih (x-27) (by omega) (by omega)
      have p := bill_shift (x := x-27) (by omega) 1
      rw [show x-27+27 = x by omega, show x-27+54 = x+27 by omega] at e
      rw [show x-27+81*1 = x+54 by omega] at p
      omega

private theorem rate_seed {x : ℕ} (u : Unit3 x) (k : ℕ) :
    let f := fun d : ℕ => rate (x+27*(2^k*d))
    (∀ d, f (3*d) = f 0) ∧ f 0 + f 1 + f 2 ≤ 6 := by
  have period (a b : ℕ) : rate (x+27*(a+3*b)) = rate (x+27*a) := by
    have pos : 0 < x+27*a := by have := u.1; omega
    unfold rate
    rw [show x+27*(a+3*b) = x+27*a+81*b by ring, bill_shift pos]
  dsimp only
  constructor
  · intro d
    rw [Nat.mul_zero, show 2^k*(3*d) = 0+3*(2^k*d) by ring, period]
  · induction k with
    | zero =>
      have e : (bill x : ℝ) + bill (x+27) + bill (x+54) = 233 := by
        exact_mod_cast bill_row u.2
      norm_num [rate]
      linarith only [e]
    | succ k ih =>
      rw [pow_succ, show 2^k*2*0 = 2^k*0 by ring, show 2^k*2*1 = 2^k*2 by ring,
        show 2^k*2*2 = 2^k*1+3*2^k by ring, period]
      linarith only [ih]

private theorem haar_unit {x : ℕ} (u : Unit3 x) (n d : ℕ) :
    Unit3 (x+3^(n+3)*d) := by
  rw [show 3^(n+3)*d = 27*(3^n*d) by rw [pow_add]; ring]
  unfold Unit3 at *
  omega

-- A branch multiplies the varying digit by another power of two.
private theorem rate_slice {x : ℕ} (u : Unit3 x) (n k : ℕ) :
    let f := fun d : ℕ => power P n rate (x+3^(n+3)*(2^k*d))
    (∀ d, f (3*d) = f 0) ∧ f 0 + f 1 + f 2 ≤ 6 := by
  induction n generalizing x k with
  | zero => exact rate_seed u k
  | succ n ih =>
    let g := fun (b : Bool) (d : ℕ) =>
      power P n rate (act x b + 3^(n+3)*(2^(ticks x b+k)*d))
    have h (b : Bool) : (∀ d, g b (3*d) = g b 0) ∧ g b 0 + g b 1 + g b 2 ≤ 6 :=
      ih (act_unit u b) (ticks x b+k)
    have eq (d : ℕ) : power P (n+1) rate (x+3^(n+1+3)*(2^k*d)) =
        (511/512 : ℝ)*g false d + (1/512 : ℝ)*g true d := by
      have move (b : Bool) : act (x+3^(n+1+3)*(2^k*d)) b =
          act x b + 3^(n+3)*(2^(ticks x b+k)*d) := by
        rw [show 3^(n+1+3)*(2^k*d) = 81*(3^n*(2^k*d)) by rw [pow_add,pow_succ]; ring,
          (act_shift u b _).2, pow_add, pow_add]
        ring
      rw [power.succ, P_eq (haar_unit u _ _), move, move]
    dsimp only
    simp only [eq]
    constructor
    · intro d
      rw [(h false).1 d, (h true).1 d]
    · linarith only [(h false).2, (h true).2]

private theorem rate_level {x : ℕ} (u : Unit3 x) (n : ℕ) :
    let f := fun d : ℕ => power P n rate (x+3^(n+3)*d)
    (∀ d, f (3*d) = f 0) ∧ f 0 + f 1 + f 2 ≤ 6 := by
  simpa only [pow_zero, one_mul] using rate_slice u n 0

private theorem rate_empty (j : ℕ) :
    power P j (total P rate 0) = fun _ => 0 := by
  have ht : total P rate 0 = fun _ => 0 := by funext y; simp [total]
  rw [ht, power.const]

private theorem rate_next (j m x : ℕ) :
    power P j (total P rate (m+1)) x =
      power P j (total P rate m) x + power P (j+m) rate x := by
  have ht : total P rate (m+1) = fun y => total P rate m y + power P m rate y := by
    funext y
    unfold total
    rw [Finset.sum_range_succ]
  rw [ht, power.add, power.pow_add]

theorem rate_shift {x : ℕ} (u : Unit3 x) (j m d : ℕ) :
    power P j (total P rate m) (x+3^(j+3+m)*d) = power P j (total P rate m) x := by
  induction m generalizing d with
  | zero => rw [rate_empty]
  | succ m ih =>
    rw [rate_next, rate_next]
    congr 1
    · rw [← Nat.add_assoc, pow_succ, Nat.mul_assoc]
      exact ih (3*d)
    · rw [show j+3+(m+1) = j+m+3+1 by omega, pow_succ, Nat.mul_assoc]
      simpa only [mul_zero, add_zero] using (rate_level u (j+m)).1 d

private theorem haar_split (f : ℕ → ℝ) (m : ℕ) :
    ∑ d ∈ Finset.range (3^(m+1)), f d =
      ∑ d ∈ Finset.range (3^m), (f (d+3^m*0) + f (d+3^m*1) + f (d+3^m*2)) := by
  rw [pow_succ, show 3^m*3 = 3^m+3^m+3^m by omega, Finset.sum_range_add, Finset.sum_range_add]
  simp only [Finset.sum_add_distrib, Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.mul_two,
    Nat.add_comm (3^m) _, Nat.add_comm (3^m+3^m) _]

theorem rate_avg {x : ℕ} (u : Unit3 x) (j m : ℕ) :
    (∑ d ∈ Finset.range (3^m), power P j (total P rate m) (x+3^(j+3)*d)) ≤
      ((3^m : ℕ) : ℝ) * (2*m) := by
  induction m with
  | zero => simp [rate_empty]
  | succ m ih =>
    let f := fun d => power P j (total P rate (m+1)) (x+3^(j+3)*d)
    have triple (d : ℕ) : f (d+3^m*0) + f (d+3^m*1) + f (d+3^m*2) ≤
        3 * power P j (total P rate m) (x+3^(j+3)*d) + 6 := by
      let y := x+3^(j+3)*d
      have uy : Unit3 y := haar_unit u j d
      have eq (i : ℕ) : f (d+3^m*i) =
          power P j (total P rate m) y + power P (j+m) rate (y+3^(j+m+3)*i) := by
        unfold f
        rw [rate_next, show x+3^(j+3)*(d+3^m*i) = y+3^(j+3+m)*i by
              unfold y; rw [pow_add (3 : ℕ) (j+3) m]; ring,
          rate_shift uy, show j+3+m = j+m+3 by omega]
      rw [eq, eq, eq]
      linarith only [(rate_level uy (j+m)).2]
    rw [haar_split]
    refine (Finset.sum_le_sum (fun d _ => triple d)).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, pow_succ (3 : ℕ) m, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_succ]
    linarith only [ih]

end Collatz.P.S0155Aux.Ladder
end

noncomputable section
namespace Collatz.P.S0155Aux.Ladder
open Noise Noise.Lens

def batch (n : ℕ) : Batch P n where
  S := words n
  p := wt
  F := fun w x => run x w
  A := fun w x => time x w
  wt := fun _ h => word_weight h
  mass := word_sum n
  act := fun g _ u => formula n g u
  time := by
    intro x u w hw
    simpa only [word_length hw] using (path u w).2.2.2
  inj := by
    intro x u v hv w hw t e
    apply separate u ((word_length hv).trans (word_length hw).symm) t
    rwa [word_length hw]
  moves := by
    intro w hw i hi
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
    constructor
    intro x u d
    have h : 3^(3+j+n)*d = 27*3^w.length*(3^j*d) := by
      rw [word_length hw,pow_add,pow_add]; ring
    rw [h]
    obtain ⟨a,b⟩ := affine u w (3^j*d)
    refine ⟨a,?_⟩
    rw [b,pow_add]; ring

theorem uniform_block :
    ∃ n : ℕ, 0 < n ∧ ∀ x, Unit3 x → total P rate n x < 2.02*n := by
  refine cheap P rate ?_ rate_shift rate_avg batch
  intro x u
  have v : (bill x:ℝ) ≤ 136 := by exact_mod_cast (step u).2.2.2.2
  unfold rate
  exact ⟨by positivity,by linarith⟩

/-- Return to integer units. Each block earns at least one unit, even
after paying for the extra six halvings in the rare branch. -/
theorem positive_gain :
    ∃ K : ℕ, Gain 27300 56550 K (fun y => 700*fee y) := by
  obtain ⟨n,np,low⟩ := uniform_block
  refine ⟨12*n,?_⟩
  intro x u
  obtain ⟨w,hw,price⟩ := expense n u
  obtain ⟨v,eq,oc,len⟩ := path u w
  rw [word_length hw] at oc len
  refine ⟨run x w,time x w,v,len,eq,?_⟩
  rw [oc]
  have h : 27300*(time x w:ℝ)+700*(fee (run x w):ℝ) < 56550*(n:ℝ)+700*(fee x:ℝ) := by
    linarith only [price,low x u,(Nat.cast_pos.mpr np : (0:ℝ) < n)]
  apply Nat.succ_le_of_lt
  exact_mod_cast h

theorem unscale {A K : ℕ} (s : Surplus 27300 56550 A K) :
    Surplus 14 29 A K := by
  intro d
  obtain ⟨x,t,u,f,h,z⟩ := s d
  exact ⟨x,t,u,f,by omega,z⟩

theorem conclude : Collatz.S.S0155 := by
  obtain ⟨K,g⟩ := positive_gain
  exact target_iff.mpr (many_surplus (by decide) (by positivity) (unscale (source_gain g)))

end Collatz.P.S0155Aux.Ladder
end

theorem Collatz.P.S0155 : Collatz.S.S0155 :=
  Collatz.P.S0155Aux.Ladder.conclude
