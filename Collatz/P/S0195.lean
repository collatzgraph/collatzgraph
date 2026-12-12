import Collatz.S.S0195
import Collatz.P.S0101

namespace Collatz.P.S0195Aux

open Collatz.D.MixedSRS
open Collatz.D.MixedSRS.Sym
open Collatz.P.S0032Aux (v2 v2_two_mul v2_three_mul nat_noninc_const term_AB)
open Collatz.P.S0101Aux (stepSt run run_rulesA run_rulesB eval3 eval3_two_mul
  eval3_three_mul eval3_odd v2_odd)

/-! Use the scanner of S0101, changing the cost charged at each R.
Its inr state stores x - 1. Under the twin odd rule this quantity
changes from 2u to 3u, so it is already the relevant argument. -/

abbrev State := Sum ℕ ℕ

def weight (pay : State → ℕ) : State → List Sym → ℕ
  | _, [] => 0
  | st, List.cons letter rest => (if letter = R then pay st else 0) + weight pay (stepSt st letter).1 rest

theorem silent (pay : State → ℕ) (s : State) (u z : List Sym) (h : R ∉ u) :
    weight pay s (u ++ z) = weight pay (run s u).1 z := by
  induction u generalizing s with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.mem_cons, not_or] at h
    obtain ⟨ne,nr⟩ := h
    simp only [List.cons_append, weight, ite_eq_right (Ne.symm ne), zero_add, run]
    exact ih _ nr

theorem auxiliary (pay : State → ℕ) (s : State) (z : List Sym)
    (lr : List Sym × List Sym) (h : lr ∈ rulesA ++ rulesB) :
    weight pay s (lr.2 ++ z) = weight pay s (lr.1 ++ z) := by
  have hr : R ∉ lr.2 ∧ R ∉ lr.1 := by
    simp only [rulesA, rulesB, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have e : run s lr.2 = run s lr.1 :=
    (List.mem_append.mp h).elim (run_rulesA s lr) (run_rulesB s lr)
  rw [silent pay _ _ _ hr.1, silent pay _ _ _ hr.2, e]

/-- An arbitrary suffix after the rewritten factor is allowed. A common
prefix contributes the same extra weight and chooses the initial state. -/
theorem terminate (dyn : List (List Sym × List Sym)) (pay : State → ℕ)
    (decrease : ∀ s z, ∀ lr ∈ dyn,
      weight pay s (lr.2 ++ z) < weight pay s (lr.1 ++ z)) :
    Terminating (rulesA ++ rulesB ++ dyn) := by
  let m := weight pay (.inl 0)
  have step (u v : List Sym) (h : Step (rulesA ++ rulesB ++ dyn) u v) :
      (m v = m u ∧ Step (rulesA ++ rulesB) u v) ∨ m v < m u := by
    obtain ⟨x,z,lr,hl,rfl,rfl⟩ := h
    rw [List.append_assoc, List.append_assoc]
    rcases List.mem_append.mp hl with a | d
    · refine Or.inl ⟨?_, x,z,lr,a, (List.append_assoc ..).symm, (List.append_assoc ..).symm⟩
      suffices ∀ s, weight pay s (x ++ (lr.2 ++ z)) = weight pay s (x ++ (lr.1 ++ z)) from
        this (.inl 0)
      clear m
      induction x with
      | nil => exact fun s => auxiliary pay s z lr a
      | cons c cs ih => intro s; simp only [List.cons_append, weight]; rw [ih]
    · right
      suffices ∀ s, weight pay s (x ++ (lr.2 ++ z)) < weight pay s (x ++ (lr.1 ++ z)) from
        this (.inl 0)
      clear m
      induction x with
      | nil => exact fun s => decrease s z lr d
      | cons c cs ih =>
        intro s
        simp only [List.cons_append, weight]
        exact Nat.add_lt_add_left (ih _) _
  rintro ⟨seq, path⟩
  obtain ⟨i,flat⟩ := nat_noninc_const (fun j => m (seq j)) (fun j => by
    rcases step _ _ (path j) with ⟨e,_⟩ | lt <;> omega)
  apply term_AB
  refine ⟨fun j => seq (i+j), fun j => ?_⟩
  have e := flat (j+1)
  rw [← Nat.add_assoc] at e
  rcases step _ _ (path (i+j)) with ⟨_,h⟩ | lt
  · simpa only [Nat.add_assoc] using h
  · have := flat j
    omega

def twinCost : State → ℕ
  | .inl b => b
  | .inr w => eval3 w + v2 w

theorem twin_odd (s : State) (z : List Sym) :
    weight twinCost s ([d1,R] ++ z) < weight twinCost s ([t,R] ++ z) := by
  cases s with
  | inl b => simp [weight, stepSt, twinCost]
  | inr w =>
    simp [weight, stepSt, twinCost]
    rw [show 3*w+3 = 3*(w+1) by omega, show 2*w+2 = 2*(w+1) by omega,
      eval3_three_mul, eval3_two_mul, v2_three_mul, v2_two_mul (by omega : 0 < w+1)]
    omega

theorem twin_half (s : State) (z : List Sym) :
    weight twinCost s ([t,t,R] ++ z) < weight twinCost s ([t,t,f,R] ++ z) := by
  cases s with
  | inl b => simp [weight, stepSt, twinCost]
  | inr w =>
    simp [weight, stepSt, twinCost]
    rw [show 2*(2*(2*w+2)+2)+1 = 8*w+13 by omega,
      show 2*(2*w+2)+2 = 2*(2*w+3) by omega]
    have o : (8*w+13)%2 = 1 := by omega
    have u : (2*w+3)%2 = 1 := by omega
    rw [eval3_odd o, v2_odd o, eval3_two_mul, v2_two_mul (by omega : 0 < 2*w+3),
      eval3_odd u, v2_odd u]
    omega

end Collatz.P.S0195Aux

open Collatz.D.MixedSRS Collatz.D.MixedSRS.Sym Collatz.P.S0195Aux in
theorem Collatz.P.S0195 : Collatz.S.S0195 := by
  apply terminate _ twinCost
  intro s z lr h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact twin_half s z
  · exact twin_odd s z
