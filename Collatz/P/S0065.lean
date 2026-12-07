import Collatz.S.S0065
import Collatz.P.S0032
import Mathlib.Tactic

namespace Collatz.P.S0065Aux

open Collatz.D.MixedSRS
open Collatz.P.S0032Aux (v2 v2_three_mul v2_two_mul)

-- In a marked word the right state stores the represented value minus one.
-- This makes both sides of the odd rewrite multiples of the same positive w+1.
def stepSt (st : Sum ℕ ℕ) (c : Sym) : Sum ℕ ℕ × ℕ :=
  match c, st with
  | .L, _ => (.inr 0, 0)
  | .f, .inr w => (.inr (2*w+1), 0)
  | .t, .inr w => (.inr (2*w+2), 0)
  | .d0, .inr w => (.inr (3*w+2), 0)
  | .d1, .inr w => (.inr (3*w+3), 0)
  | .d2, .inr w => (.inr (3*w+4), 0)
  | .R, .inr w => (.inl 0, v2 w)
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

theorem run_tR (st : Sum ℕ ℕ) :
    (run st [Sym.d1, Sym.R]).1 = (run st [Sym.t, Sym.R]).1 ∧
    (run st [Sym.d1, Sym.R]).2 < (run st [Sym.t, Sym.R]).2 := by
  cases st with
  | inl b =>
    refine ⟨rfl, ?_⟩
    simp only [run, stepSt]
    omega
  | inr v =>
    refine ⟨rfl, ?_⟩
    simp only [run, stepSt]
    have h1 : 3 * v + 3 = 3 * (v + 1) := by omega
    have h2 : 2 * v + 2 = 2 * (v + 1) := by omega
    rw [h1, h2, v2_three_mul, v2_two_mul (by omega : 0 < v + 1)]
    omega

theorem step_measure (s s' : List Sym)
    (h : Step (rulesA ++ rulesB ++ [([Sym.t, Sym.R], [Sym.d1, Sym.R])]) s s') :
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
    subst hD
    rw [h1, h2]
    dsimp only
    have ht := run_tR (run (Sum.inl 0) x).1
    rw [ht.1]
    omega

theorem restricted_terminates : Terminating (rulesA ++ rulesB ++ [([Sym.t, Sym.R], [Sym.d1, Sym.R])]) := by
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

private abbrev fullRules := rulesA ++ rulesB ++ [([f, R], [R]), ([t, R], [d1, R])]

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
  · exact ⟨[L,f,t], [], ([f,R], [R]), by decide, rfl, rfl⟩

theorem full_loops : ¬ Terminating fullRules := by
  intro terminates
  let phase : ℕ → Fin 7 := Nat.rec 0 (fun _ j => j + 1)
  exact terminates ⟨fun i => word (phase i), fun i => cycle_step (phase i)⟩

end Collatz.P.S0065Aux

theorem Collatz.P.S0065 : Collatz.S.S0065 :=
  ⟨Collatz.P.S0065Aux.full_loops, Collatz.P.S0065Aux.restricted_terminates⟩
