import Collatz.S.S0287
import Collatz.Known.Sol2
import Collatz.Known.Sol.T011
import Mathlib.Data.Nat.ModEq

/-!
# Every progression modulo a power of six meets every component infinitely often

To reach a ternary unit x from a number r + 6^k u, take the first k steps
at r using the affine identity. One more odd step gives a ternary unit,
and powers of two can align it at any required ternary precision.
-/

namespace Collatz.P.S0287Aux

-- The first nonzero ternary digit after the constant term is always one.
private theorem three_expansion (r : ℕ) :
    ∃ t : ℕ, 2 ^ (2 * 3 ^ r) = 1 + 3 ^ (r + 1) * (1 + 3 * t) := by
  induction r with
  | zero => exact ⟨0, by decide⟩
  | succ r ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t + 3 ^ r * (1 + 3 * t) ^ 2 + (3 ^ r) ^ 2 * (1 + 3 * t) ^ 3, ?_⟩
    rw [pow_succ 3 r, ← mul_assoc, pow_mul, ht]
    simp only [pow_succ]
    ring

theorem renew_three (a : ℕ) (ha : 1 ≤ a) :
    2 ^ (2 * 3 ^ (a - 1)) ≡ 1 [MOD 3 ^ a] := by
  obtain ⟨t, ht⟩ := three_expansion (a - 1)
  rw [Nat.sub_add_cancel ha] at ht
  rw [ht, Nat.add_modEq_left_iff]
  exact dvd_mul_right _ _

-- Modulo 3d the quadratic terms vanish because 3 divides d.
private theorem three_shift (p d u j : ℕ) (hd : 3 ∣ d) (hp : p ≡ 1 + d [MOD d * 3]) :
    p ^ j * u ≡ u + d * (j * u) [MOD d * 3] := by
  induction j with
  | zero => simp [Nat.ModEq]
  | succ j ih =>
    rw [pow_succ', mul_assoc]
    refine (hp.mul ih).trans ?_
    rw [show (1 + d) * (u + d * (j * u)) =
        u + d * ((j + 1) * u) + d * (d * (j * u)) by ring]
    exact Nat.add_modEq_left_iff.mpr (Nat.mul_dvd_mul_left _ (dvd_mul_of_dvd_left hd _))

private theorem three_digit (u y d : ℕ) (h : u ≡ y [MOD d]) (hu : u % 3 ≠ 0) :
    ∃ j : ℕ, j < 3 ∧ u + d * (j * u) ≡ y [MOD d * 3] := by
  -- The low digits already agree. Solve s + j*u = t modulo 3 using u as its own inverse.
  have digit (s t : ℕ) : ∃ j : ℕ, j < 3 ∧ s + j * u ≡ t [MOD 3] := by
    have hinv : u * u ≡ 1 [MOD 3] := by
      unfold Nat.ModEq
      rw [Nat.mul_mod]
      rcases (show u % 3 = 1 ∨ u % 3 = 2 by omega) with e | e <;> rw [e]
    let v := t + 3 - s % 3
    refine ⟨v * u % 3, Nat.mod_lt _ (by decide), ?_⟩
    calc
      s + v * u % 3 * u ≡ s + v * u * u [MOD 3] :=
        ((Nat.mod_modEq _ _).mul_right u).add_left s
      _ = s + v * (u * u) := by rw [mul_assoc]
      _ ≡ s % 3 + v * 1 [MOD 3] := (Nat.mod_modEq s 3).symm.add (hinv.mul_left v)
      _ = t + 3 := by rw [mul_one]; unfold v; omega
      _ ≡ t [MOD 3] := Nat.add_modEq_right
  obtain ⟨j, hj, he⟩ := digit (u / d) (y / d)
  refine ⟨j, hj, ?_⟩
  calc
    u + d * (j * u) = u % d + d * (u / d + j * u) := by
      rw [mul_add, ← add_assoc, Nat.mod_add_div]
    _ ≡ u % d + d * (y / d) [MOD d * 3] := (he.mul_left' d).add_left _
    _ = y := by rw [show u % d = y % d from h, Nat.mod_add_div]

theorem align_three (a x y L : ℕ) (hx : x % 3 ≠ 0) (hy : y % 3 ≠ 0) :
    ∃ b : ℕ, L ≤ b ∧ b < L + 2 * 3 ^ (a - 1) ∧ 2 ^ b * x ≡ y [MOD 3 ^ a] := by
  cases a with
  | zero => exact ⟨L, le_rfl, by simp, by simp [Nat.ModEq, Nat.mod_one]⟩
  | succ r =>
    simp only [Nat.succ_sub_one]
    induction r with
    | zero =>
      change ∃ b : ℕ, L ≤ b ∧ b < L + 2 ∧ 2 ^ b * x ≡ y [MOD 3]
      have hu : 2 ^ L * x % 3 ≠ 0 := by
        induction L with
        | zero => simpa using hx
        | succ L ih =>
          rw [pow_succ', mul_assoc, Nat.mul_mod 2]
          rcases (show 2 ^ L * x % 3 = 1 ∨ 2 ^ L * x % 3 = 2 by omega) with e | e <;>
            rw [e] <;> decide
      by_cases h : 2 ^ L * x ≡ y [MOD 3]
      · exact ⟨L, le_rfl, by omega, h⟩
      refine ⟨L + 1, by omega, by omega, ?_⟩
      rw [pow_succ' 2 L, mul_assoc]
      unfold Nat.ModEq at h ⊢
      rw [Nat.mul_mod 2]
      rcases (show 2 ^ L * x % 3 = 1 ∨ 2 ^ L * x % 3 = 2 by omega) with e | e <;>
        rw [e] <;> omega
    | succ r ih =>
      obtain ⟨b, hb, hb', h⟩ := ih
      have hd : 3 ∣ 3 ^ (r + 1) := by rw [pow_succ]; exact dvd_mul_left _ _
      have hu : 2 ^ b * x % 3 ≠ 0 := by
        rw [show 2 ^ b * x % 3 = y % 3 from h.of_dvd hd]
        exact hy
      obtain ⟨j, hj, he⟩ := three_digit _ _ _ h hu
      have hp : 2 ^ (2 * 3 ^ r) ≡ 1 + 3 ^ (r + 1) [MOD 3 ^ (r + 1) * 3] := by
        obtain ⟨t, ht⟩ := three_expansion r
        rw [ht, mul_add, mul_one, ← add_assoc, ← mul_assoc]
        exact Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _)
      refine ⟨b + 2 * 3 ^ r * j, by omega, ?_, ?_⟩
      · have hj' := Nat.mul_le_mul_left (2 * 3 ^ r) (show j ≤ 2 by omega)
        rw [pow_succ 3 r, ← mul_assoc]
        omega
      · rw [pow_succ 3 (r + 1), add_comm b, pow_add 2, pow_mul 2 _ j, mul_assoc]
        exact (three_shift _ _ _ j hd hp).trans he


open Collatz.Loop

/-- The extra odd step is used even when the image of r is divisible by 3. -/
theorem progression (x k r L : ℕ) (hx : x % 3 ≠ 0) :
    ∃ u, L ≤ u ∧ Reaches T (r + 6^k*u) x := by
  let v := T^[k] r
  let a := oddCount T r k + k
  let y := 3*v + 1
  let B := y + 3^(a+1)*L
  obtain ⟨b,hb,_,e⟩ := align_three (a+1) x y B hx (by unfold y; omega)
  have xt : 0 < x := by omega
  have far : B ≤ 2^b * x :=
    hb.trans ((Nat.lt_two_pow_self (n:=b)).le.trans (Nat.le_mul_of_pos_right _ xt))
  have le : y ≤ 2^b * x := le_trans (Nat.le_add_right _ _) far
  obtain ⟨u,h⟩ := (Nat.modEq_iff_exists_eq_add le).mp e.symm
  have ul : L ≤ u := by
    unfold B at far
    rw [h] at far
    exact Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_left far) (by positivity)
  have bp : 0 < b := by unfold B y at hb; omega
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero bp.ne'
  have eq : T^[k] (r+6^k*u) = v+3^a*u := by
    rw [show (6:ℕ)=2*3 from rfl,mul_pow,mul_assoc,iter_add_pow]
    unfold a v
    rw [pow_add,mul_assoc]
  have p : 3*(v+3^a*u)+1 = 2*(2^d*x) := by
    unfold y at h
    rw [pow_succ' 3,pow_succ' 2] at h
    linarith only [h]
  have step : T (v+3^a*u) = 2^d*x := by
    unfold T; rw [ite_eq_right (by omega)]; omega
  refine ⟨u,ul,d+1+k,?_⟩
  rw [Function.iterate_add_apply,eq,Function.iterate_succ_apply,step,iterate_T_two_pow]

theorem forward {z : ℕ} (hit : Reaches T z 1) (t : ℕ) : Reaches T (T^[t] z) 1 := by
  induction t with
  | zero => exact hit
  | succ t ih =>
    obtain ⟨a,ha⟩ := ih
    rw [Function.iterate_succ_apply']
    exact ⟨a+1,by rw [← Function.iterate_succ_apply T (a+1),
      Function.iterate_succ_apply',Function.iterate_succ_apply',ha]; decide⟩

theorem unit_ahead (n : ℕ) (hn : 0 < n) : ∃ x, x%3 ≠ 0 ∧ Reaches T n x := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases he : n%2=0
    · have h : T n = n/2 := ite_eq_left he
      obtain ⟨x,hx,r⟩ := ih (T n) (by omega) (by omega)
      exact ⟨x,hx,reaches_trans ⟨1,rfl⟩ r⟩
    · refine ⟨T n,?_,1,rfl⟩
      unfold T; rw [ite_eq_right he]; omega

end Collatz.P.S0287Aux

open Collatz.Loop Collatz.P.S0287Aux in
theorem Collatz.P.S0287 : Collatz.S.S0287 := by
  intro k r h n hn
  obtain ⟨x,hx,nx⟩ := unit_ahead n hn
  obtain ⟨u,pos,t,eq⟩ := progression x k r 1 hx
  have hit := h (r + 6^k*u) (by positivity) (Nat.add_mul_mod_self_left _ _ _)
  exact reaches_trans nx (eq ▸ forward hit t : Reaches T x 1)
