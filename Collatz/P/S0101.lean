import Collatz.S.S0101
import Collatz.P.S0032
import Mathlib.Tactic

namespace Collatz.P.S0101Aux

open Collatz.D.MixedSRS
open Collatz.P.S0032Aux (v2 v2_three_mul v2_two_mul)

-- Replace each factor of two by a factor of three. At a positive odd value
-- this is the endpoint plus one after the entire run of odd steps.
private def endpoint (x : ℕ) : ℕ :=
  if x > 0 ∧ x % 2 = 0 then 3 * endpoint (x / 2) else x
termination_by x
decreasing_by omega

private theorem endpoint_two {x : ℕ} (h : 0 < x) : endpoint (2*x) = 3 * endpoint x := by
  conv_lhs => unfold endpoint
  rw [ite_eq_left (by omega), show 2*x/2=x by omega]

private theorem endpoint_three (x : ℕ) : endpoint (3*x) = 3 * endpoint x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases h : 0 < x ∧ x % 2 = 0
    · obtain ⟨p,hp⟩ : ∃ p, x = 2*p := ⟨x/2, by omega⟩
      rw [hp, show 3*(2*p)=2*(3*p) by omega, endpoint_two (by omega), endpoint_two (by omega),
        ih p (by omega)]
    · conv_lhs => unfold endpoint
      conv_rhs => arg 2; unfold endpoint
      rw [ite_eq_right (by omega), ite_eq_right h]

private def rank (x : ℕ) : ℕ := endpoint x + v2 x

private theorem odd_rank {x : ℕ} (h : 0<x) : rank (3*x) < rank (2*x) := by
  unfold rank
  rw [endpoint_three, endpoint_two h, v2_three_mul, v2_two_mul h]
  omega

private theorem rank_odd {x : ℕ} (h : x % 2=1) : rank x=x := by
  unfold rank
  conv_lhs => arg 1; unfold endpoint
  conv_lhs => arg 2; unfold v2
  rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_zero]

private theorem halve_rank (w : ℕ) : rank (4*w+6)<rank (8*w+11) := by
  rw [rank_odd (x:=8*w+11) (by omega), show 4*w+6=2*(2*w+3) by omega]
  unfold rank
  rw [endpoint_two (by omega), v2_two_mul (by omega)]
  have he : endpoint (2*w+3)=2*w+3 := by
    conv_lhs => unfold endpoint
    rw [ite_eq_right (by omega)]
  have hv : v2 (2*w+3)=0 := by
    conv_lhs => unfold v2
    rw [ite_eq_right (by omega)]
  rw [he,hv]
  omega

-- The marked state stores the number represented by the prefix minus one.
def stepSt (st : Sum ℕ ℕ) (c : Sym) : Sum ℕ ℕ × ℕ :=
  match c, st with
  | .L, _ => (.inr 0, 0)
  | .f, .inr w => (.inr (2*w+1), 0)
  | .t, .inr w => (.inr (2*w+2), 0)
  | .d0, .inr w => (.inr (3*w+2), 0)
  | .d1, .inr w => (.inr (3*w+3), 0)
  | .d2, .inr w => (.inr (3*w+4), 0)
  | .R, .inr w => (.inl 0, rank (w+2))
  | .f, .inl b | .t, .inl b => (.inl (b+1), 0)
  | .d0, .inl b | .d1, .inl b | .d2, .inl b => (.inl b, 0)
  | .R, .inl b => (.inl 0, b)

-- The context and auxiliary-rule arguments follow the accepted S0032 proof.
def run (st : Sum ℕ ℕ) : List Sym → Sum ℕ ℕ × ℕ
  | [] => (st, 0)
  | c :: cs =>
    let p1 := stepSt st c
    let p2 := run p1.1 cs
    (p2.1, p1.2 + p2.2)

theorem run_append (st : Sum ℕ ℕ) (u v : List Sym) :
    run st (u ++ v) =
      ((run (run st u).1 v).1, (run st u).2 + (run (run st u).1 v).2) := by
  induction u generalizing st with
  | nil => simp [run]
  | cons c cs ih =>
    simp only [List.cons_append, run]
    rw [ih (stepSt st c).1]
    simp only [Nat.add_assoc]

def measure (s : List Sym) : ℕ := (run (Sum.inl 0) s).2

theorem run_rulesA (st : Sum ℕ ℕ) (lr : List Sym × List Sym) (hlr : lr ∈ rulesA) :
    run st lr.2 = run st lr.1 := by
  simp only [rulesA, List.mem_cons, List.not_mem_nil, or_false] at hlr
  rcases hlr with rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases st <;> simp [run, stepSt] <;> omega

theorem run_rulesB (st : Sum ℕ ℕ) (lr : List Sym × List Sym) (hlr : lr ∈ rulesB) :
    run st lr.2 = run st lr.1 := by
  simp only [rulesB, List.mem_cons, List.not_mem_nil, or_false] at hlr
  rcases hlr with rfl | rfl | rfl <;> simp [run, stepSt]

private theorem run_tR (st : Sum ℕ ℕ) :
    (run st [Sym.d2, Sym.R]).1 = (run st [Sym.t, Sym.R]).1 ∧
    (run st [Sym.d2, Sym.R]).2 < (run st [Sym.t, Sym.R]).2 := by
  cases st with
  | inl b => exact ⟨rfl, by simp [run,stepSt]⟩
  | inr w =>
    refine ⟨rfl, ?_⟩
    simp only [run, stepSt, Nat.zero_add, Nat.add_zero]
    rw [show 3*w+4+2=3*(w+2) by omega, show 2*w+2+2=2*(w+2) by omega]
    exact odd_rank (by omega)

private theorem run_ftfR (st : Sum ℕ ℕ) :
    (run st [Sym.f, Sym.t, Sym.R]).1 = (run st [Sym.f, Sym.t, Sym.f, Sym.R]).1 ∧
    (run st [Sym.f, Sym.t, Sym.R]).2 < (run st [Sym.f, Sym.t, Sym.f, Sym.R]).2 := by
  cases st with
  | inl b => exact ⟨rfl, by simp [run,stepSt]⟩
  | inr w =>
    refine ⟨rfl, ?_⟩
    simp only [run, stepSt, Nat.zero_add, Nat.add_zero]
    rw [show 2*(2*w+1)+2+2=4*w+6 by omega,
      show 2*(2*(2*w+1)+2)+1+2=8*w+11 by omega]
    exact halve_rank w

private abbrev realRules := rulesA ++ rulesB ++
  [([Sym.f, Sym.t, Sym.f, Sym.R], [Sym.f, Sym.t, Sym.R]), ([Sym.t, Sym.R], [Sym.d2, Sym.R])]

theorem step_measure (s s' : List Sym)
    (h : Step realRules s s') :
    (measure s' = measure s ∧ Step (rulesA ++ rulesB) s s') ∨ measure s' < measure s := by
  rcases h with ⟨x, y, lr, hlr, rfl, rfl⟩
  have h1 : measure (x ++ lr.1 ++ y) =
      (run (Sum.inl 0) x).2 + (run (run (Sum.inl 0) x).1 lr.1).2 +
        (run (run (run (Sum.inl 0) x).1 lr.1).1 y).2 := by
    simp only [measure, run_append]
  have h2 : measure (x ++ lr.2 ++ y) =
      (run (Sum.inl 0) x).2 + (run (run (Sum.inl 0) x).1 lr.2).2 +
        (run (run (run (Sum.inl 0) x).1 lr.2).1 y).2 := by
    simp only [measure, run_append]
  change lr ∈ (rulesA ++ rulesB) ++ _ at hlr
  rw [List.mem_append] at hlr
  rcases hlr with hAB | hD
  · left
    refine ⟨?_, x, y, lr, hAB, rfl, rfl⟩
    rw [h1, h2]
    have heq : run (run (Sum.inl 0) x).1 lr.2 = run (run (Sum.inl 0) x).1 lr.1 := by
      rw [List.mem_append] at hAB
      rcases hAB with hA | hB
      · exact run_rulesA _ _ hA
      · exact run_rulesB _ _ hB
    rw [heq]
  · right
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hD
    rcases hD with rfl | rfl
    · rw [h1, h2]
      dsimp only
      have ht := run_ftfR (run (Sum.inl 0) x).1
      rw [ht.1]
      omega
    · rw [h1, h2]
      dsimp only
      have ht := run_tR (run (Sum.inl 0) x).1
      rw [ht.1]
      omega

theorem restricted_terminates : Terminating realRules := by
  rintro ⟨seq, hseq⟩
  have hnoninc : ∀ i, measure (seq (i + 1)) ≤
      measure (seq i) := by
    intro i
    rcases step_measure _ _ (hseq i) with ⟨heq, _⟩ | hlt <;> omega
  obtain ⟨i0, hi0⟩ :=
    Collatz.P.S0032Aux.nat_noninc_const (fun i => measure (seq i)) hnoninc
  apply Collatz.P.S0032Aux.term_AB
  refine ⟨fun j => seq (i0 + j), fun j => ?_⟩
  have hstep := step_measure _ _ (hseq (i0 + j))
  have heq1 := hi0 j
  have heq2 := hi0 (j + 1)
  rw [← Nat.add_assoc] at heq2
  rcases hstep with ⟨_, hAB⟩ | hlt
  · dsimp only; rw [← Nat.add_assoc]; exact hAB
  · omega


open Sym

private abbrev fullRules := rulesA ++ rulesB ++ [([f,t,f,R], [f,t,R]), ([t, R], [d1, R])]

-- Successive rewrites spell out the cycle 5 → 7 → 10 → 5.
private def word : Fin 7 → List Sym :=
  ![[L,f,t,R], [L,f,d1,R], [L,d0,t,R], [L,t,t,R], [L,t,d1,R], [L,d2,f,R], [L,f,t,f,R]]

private theorem cycle_step (i : Fin 7) : Step fullRules (word i) (word (i + 1)) := by
  fin_cases i
  · exact ⟨[L,f], [], ([t,R], [d1,R]), by decide, rfl, rfl⟩
  · exact ⟨[L], [R], ([f,d1], [d0,t]), by decide, rfl, rfl⟩
  · exact ⟨[], [t,R], ([L,d0], [L,t]), by decide, rfl, rfl⟩
  · exact ⟨[L,t], [], ([t,R], [d1,R]), by decide, rfl, rfl⟩
  · exact ⟨[L], [R], ([t,d1], [d2,f]), by decide, rfl, rfl⟩
  · exact ⟨[], [f,R], ([L,d2], [L,f,t]), by decide, rfl, rfl⟩
  · exact ⟨[L], [], ([f,t,f,R], [f,t,R]), by decide, rfl, rfl⟩

theorem full_loops : ¬ Terminating fullRules := by
  intro terminates
  let phase : ℕ → Fin 7 := Nat.rec 0 (fun _ j => j + 1)
  exact terminates ⟨fun i => word (phase i), fun i => cycle_step (phase i)⟩

end Collatz.P.S0101Aux

theorem Collatz.P.S0101 : Collatz.S.S0101 :=
  ⟨Collatz.P.S0101Aux.full_loops, Collatz.P.S0101Aux.restricted_terminates⟩
