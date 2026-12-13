import Collatz.S.S0289
import Collatz.Known.Sol.T004
import Collatz.P.S0223
import Collatz.P.S0224

/-!
It suffices to test one interval for X ≥ (30(r+1))^20. We can restrict
the test to m ≡ 3 modulo 4 and exclude all positive multiples of three
above X. The witness on an unbounded orbit is obtained at the last
time the coefficient is at most one, measured from the first time
the orbit stays above the threshold. There is no minimization of the tail.
-/

namespace Collatz.P.S0289Aux

open Collatz Collatz.P.S0224Aux Finset Real

theorem correction {x j q s : ℕ} (hx : 0 < x)
    (gap : q*(2^j*T^[j] x) + s*(3^oddCount T x j*x) ≤ s*(2^j*T^[j] x)) :
    3*(q:ℝ) ≤ s*H x j := by
  let D := (2:ℝ)^j * (T^[j] x:ℝ)
  let L := (3:ℝ)^oddCount T x j * (x:ℝ)
  have a : (0:ℝ) < T^[j] x := by exact_mod_cast iter_pos hx j
  have d : 0 < D := by unfold D; positivity
  have l : 0 < L := by unfold L; positivity
  have eq : log D ≤ log L + H x j/3 := by
    unfold D L
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_pow,log_pow]
    exact log_residue hx j
  have g := log_le_sub_one_of_pos (div_pos l d)
  rw [log_div l.ne' d.ne',div_sub_one d.ne',le_div_iff₀ d] at g
  have b : 3*(D-L) ≤ H x j * D := by
    linarith only [mul_le_mul_of_nonneg_right eq d.le,g]
  have c : (q:ℝ)*D + s*L ≤ s*D := by unfold D L; exact_mod_cast gap
  apply le_of_mul_le_mul_right _ d
  linarith only [c,mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α:=ℝ) s)]

open S0223Aux in
theorem relative {x j q s y : ℕ} (hx : 0 < x) (hs : 0 < s) (hy : 0 < y)
    (simple : Simple x j) (low : ∀ i, i < j → y ≤ T^[i] x)
    (gap : q*(2^j*T^[j] x) + s*(3^oddCount T x j*x) ≤ s*(2^j*T^[j] x)) :
    y*q^20 < (30*s)^20 := by
  let m := Nat.log 2 y
  have a : 2^m ≤ y := Nat.pow_log_le_self _ hy.ne'
  have c := S0223Aux.harmonic simple m (fun i hi => a.trans (low i hi))
  have f : H x j ≤ 86*b^m := by
    refine le_trans ?_ c
    unfold H mass odds
    apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    intros
    positivity
  have g : (q:ℝ) ≤ (86/3*s:ℝ)*b^m := by
    linarith only [correction hx gap,mul_le_mul_of_nonneg_left f (Nat.cast_nonneg (α:=ℝ) s)]
  have b20 : b^20 ≤ (2:ℝ)⁻¹ := by norm_num [b,A]
  have h := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) q) g 20
  rw [mul_pow,← pow_mul,Nat.mul_comm m 20,pow_mul] at h
  have w := h.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by unfold b A; positivity) b20 m) (by positivity))
  rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity)] at w
  have t : (y:ℝ) ≤ 2^m*2 := by
    have t : y < 2^(m+1) := Nat.lt_pow_succ_log_self (by decide) _
    rw [pow_succ] at t
    exact_mod_cast t.le
  suffices (y:ℝ)*(q:ℝ)^20 < (30*s:ℝ)^20 by exact_mod_cast this
  calc
    _ ≤ (2^m*2)*(q:ℝ)^20 := mul_le_mul_of_nonneg_right t (by positivity)
    _ = (q:ℝ)^20 * 2^m * 2 := by ring
    _ ≤ (86/3*s:ℝ)^20 * 2 := mul_le_mul_of_nonneg_right w (by norm_num)
    _ < (30*s:ℝ)^20 := by
      rw [mul_pow,mul_pow,mul_right_comm]
      exact mul_lt_mul_of_pos_right (by norm_num) (by positivity)

open Loop

/-- The last visit of the coefficient to (0,1] is close in value to
the initial point. No rate of divergence is assumed. -/
theorem near {r x : ℕ} (hr : 0 < r) (hx : 0 < x)
    (unb : ¬ BoundedOrbit x) (floor : ∀ k, (30*(r+1))^20 ≤ T^[k] x) :
    ∃ s, r * T^[s] x < (r+1)*x ∧ ∀ k, 2^k ≤ 3^oddCount T (T^[s] x) k := by
  classical
  have big : 0 < (30*(r+1))^20 := by positivity
  have close (t : ℕ) (e : 3^oddCount T x t ≤ 2^t) : r*T^[t] x < (r+1)*x := by
    by_contra! rise
    have simpT : Simple x t := fun i j ij _ eq => unb (bounded_of_repeat _ _ _ ij eq)
    have h := relative hx (Nat.succ_pos r) big
      simpT (fun i _ => floor i) (q:=1)
      (by linarith only [Nat.mul_le_mul_left (2^t) rise, Nat.mul_le_mul_right ((r+1)*x) e])
    rw [one_pow,mul_one] at h
    exact lt_irrefl _ h
  have tail : ∃ b : ℕ, ∀ i, b ≤ i → 2^i < 3^oddCount T x i := by
    obtain ⟨b,hb⟩ := eventually_ge x unb ((r+1)*x)
    refine ⟨b,?_⟩
    intro i hi
    by_contra! a
    exact (close i a).not_ge ((hb i hi).trans (Nat.le_mul_of_pos_left _ hr))
  let b := Nat.find tail
  have after : ∀ i, b ≤ i → 2^i < 3^oddCount T x i := Nat.find_spec tail
  have bp : 0 < b := by
    by_contra! e
    have := after 0 e
    simp [oddCount] at this
  have before : 3^oddCount T x (b-1) ≤ 2^(b-1) := by
    by_contra! a
    apply Nat.find_min tail (by omega : b-1 < b)
    intro i l
    rcases l.eq_or_lt with rfl|lt
    · exact a
    · exact after _ (by omega)
  refine ⟨b-1,close _ before,?_⟩
  intro k
  by_cases zero : k=0
  · simp [zero,oddCount]
  have h := after (b-1+k) (by omega)
  rw [oddCount_add,pow_add,pow_add] at h
  by_contra! g
  exact h.not_ge (Nat.mul_le_mul before g.le)

private theorem residues {m : ℕ} (all : ∀ k, 2^k ≤ 3^oddCount T m k) :
    m%4 = 3 := by
  have h := all 2
  have a : m%2 = 1 ∧ T m%2 = 1 := by
    rw [oddCount,oddCount,oddCount,Function.iterate_one,Function.iterate_zero_apply] at h
    have e := (Nat.pow_lt_pow_iff_right (by decide : 1<3)).mp
      ((by decide : 3^1 < 2^2).trans_le h)
    omega
  have := two_T_odd' a.1
  omega

private theorem unit (n t : ℕ) : T^[t] n ≤ n ∨ T^[t] n % 3 ≠ 0 := by
  induction t with
  | zero => exact Or.inl le_rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    rcases Nat.mod_two_eq_zero_or_one (T^[t] n) with e|e
    · have := two_T_even' e; omega
    · have := two_T_odd' e; omega

theorem witness {n r X : ℕ} (hr : 0 < r) (lo : 2 ≤ X) (nx : n ≤ X)
    (div : ¬ BoundedOrbit n) (large : (30*(r+1))^20 ≤ X) :
    ∃ t, X ≤ T^[t] n ∧ 2*r*T^[t] n + 2*(r+1) + 2 ≤ 3*(r+1)*X ∧
      ∀ k, 2^k ≤ 3^oddCount T (T^[t] n) k := by
  classical
  have h := eventually_ge n div X
  let b := Nat.find h
  have rest : ∀ j, b ≤ j → X ≤ T^[j] n := Nat.find_spec h
  have cap : 2*T^[b] n + 2 ≤ 3*X := by
    cases hb : b with
    | zero => simp only [Function.iterate_zero_apply]; omega
    | succ j =>
      have pre : T^[j] n < X := by
        by_contra! high
        apply Nat.find_min h (show j < b by omega)
        intro i hi
        rcases hi.eq_or_lt with rfl|l
        · exact high
        · exact rest i (by omega)
      rw [Function.iterate_succ_apply']
      have step (v : ℕ) : 2 * T v ≤ 3 * v + 1 := by unfold T; split <;> omega
      have := step (T^[j] n)
      omega
  have unb : ¬ BoundedOrbit (T^[b] n) := by
    rintro ⟨B,ub⟩
    obtain ⟨i,hb⟩ := eventually_ge n div (B+1)
    have l := hb (i+b) (by omega)
    rw [Function.iterate_add_apply] at l
    have := ub i
    omega
  have low (k) : X ≤ T^[k] (T^[b] n) := by
    rw [← Function.iterate_add_apply]
    exact rest _ (by omega)
  obtain ⟨s,up,heavy⟩ :=
    near hr (lt_of_lt_of_le (by omega : 0<X) (rest b le_rfl)) unb
      (fun k => large.trans (low k))
  refine ⟨s+b,?_⟩
  rw [Function.iterate_add_apply]
  have e : r * T^[s] (T^[b] n) + 1 ≤ (r+1)*T^[b] n := up
  exact ⟨low s,by linarith only [e,Nat.mul_le_mul_left (r+1) cap],heavy⟩

theorem local_test {r X : ℕ} (hr : 0 < r) (big : (30*(r+1))^20 ≤ X)
    (clean : ∀ m, X ≤ m → 2*r*m + 2*(r+1) + 2 ≤ 3*(r+1)*X →
      m%4=3 → (m=X ∨ m%3≠0) → ∃ k, 3^oddCount T m k < 2^k)
    {n : ℕ} (nx : n ≤ X) : BoundedOrbit n := by
  have two : 2 ≤ X := by
    have h : 2^20 ≤ (30*(r+1))^20 := Nat.pow_le_pow_left (by omega) _
    exact le_trans (by decide : 2 ≤ 2^20) (h.trans big)
  by_contra div
  obtain ⟨t,l,u,h⟩ := witness hr two nx div big
  obtain ⟨k,c⟩ := clean _ l u (residues h) (by have := unit n t; omega)
  exact c.not_ge (h k)

end Collatz.P.S0289Aux

theorem Collatz.P.S0289 : Collatz.S.S0289 := by
  refine ⟨60^20,?_⟩
  intro r hr X hx clean n _ nx
  have big : (30*(r+1))^20 ≤ X := by
    calc
      _ ≤ (60*r)^20 := Nat.pow_le_pow_left (by omega) _
      _ = 60^20*r^20 := mul_pow _ _ _
      _ ≤ 60^20*r^60 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hr (by decide))
      _ ≤ _ := hx
  exact Collatz.P.S0289Aux.local_test hr big (fun m l u _ _ => clean m l (by omega)) nx
