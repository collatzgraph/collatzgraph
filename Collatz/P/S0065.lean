import Collatz.S.S0065
import Collatz.P.S0032

namespace Collatz.P.S0065Aux

open Collatz.D.MixedSRS Sym
open Collatz.P.S0032Aux (v2 v2_three_mul v2_two_mul)

private abbrev oddRule : List Sym × List Sym := ([t,R],[d1,R])
private abbrev halfRule : List Sym × List Sym := ([f,R],[R])
private abbrev auxRules := rulesA ++ rulesB

/-- The three canonical numbers 5, 7 and 10, with their intermediate words. -/
private def word : ℕ → List Sym
  | 0 => [L,f,t,R]
  | 1 => [L,f,d1,R]
  | 2 => [L,d0,t,R]
  | 3 => [L,t,t,R]
  | 4 => [L,t,d1,R]
  | 5 => [L,d2,f,R]
  | _ => [L,f,t,f,R]

private theorem loop : ¬ Terminating (auxRules ++ [halfRule,oddRule]) := by
  intro ht
  apply ht
  refine ⟨fun i => word (i%7), fun i => ?_⟩
  change Step _ (word (i%7)) (word ((i+1)%7))
  rw [Nat.add_mod i 1 7]
  generalize hz : i%7 = z
  have h : z < 7 := hz ▸ Nat.mod_lt i (by decide)
  have cases' : z=0 ∨ z=1 ∨ z=2 ∨ z=3 ∨ z=4 ∨ z=5 ∨ z=6 := by omega
  rcases cases' with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨[L,f],[],oddRule,by decide,rfl,rfl⟩
  · exact ⟨[L],[R],([f,d1],[d0,t]),by decide,rfl,rfl⟩
  · exact ⟨[],[t,R],([L,d0],[L,t]),by decide,rfl,rfl⟩
  · exact ⟨[L,t],[],oddRule,by decide,rfl,rfl⟩
  · exact ⟨[L],[R],([t,d1],[d2,f]),by decide,rfl,rfl⟩
  · exact ⟨[],[f,R],([L,d2],[L,f,t]),by decide,rfl,rfl⟩
  · exact ⟨[L,f,t],[],halfRule,by decide,rfl,rfl⟩

/-- Read a word segment from the positive starting value 1, storing its
value minus one. Both markers reset this state, so arbitrary words are allowed. -/
private def next (u : ℕ) : Sym → ℕ
  | L | R => 0
  | f => 2*u+1
  | t => 2*u+2
  | d0 => 3*u+2
  | d1 => 3*u+3
  | d2 => 3*u+4

private def score (u : ℕ) : List Sym → ℕ
  | [] => 0
  | c::w => (if c = R then v2 u else 0) + score (next u c) w

private theorem under_prefix (a l r : List Sym) (d : ℕ)
    (h : ∀ u, score u l = score u r + d) (u : ℕ) :
    score u (a++l) = score u (a++r) + d := by
  induction a generalizing u with
  | nil => exact h u
  | cons c a ih => simp only [List.cons_append, score, ih (next u c), Nat.add_assoc]

private theorem preserved (lr : List Sym × List Sym) (hl : lr ∈ auxRules)
    (u : ℕ) (b : List Sym) : score u (lr.1++b) = score u (lr.2++b) := by
  simp [auxRules,rulesA,rulesB] at hl
  rcases hl with h|h|h|h|h|h|h|h|h <;> subst lr <;>
    simp [score,next] <;> congr 1 <;> omega

private theorem decreases (u : ℕ) (b : List Sym) :
    score u (oddRule.1++b) = score u (oddRule.2++b) + 1 := by
  simp [score,next]
  rw [show 2*u+2 = 2*(u+1) by omega, show 3*u+3 = 3*(u+1) by omega,
    v2_two_mul (by omega), v2_three_mul]
  omega

private theorem terminates : Terminating (auxRules ++ [oddRule]) := by
  rintro ⟨s,hs⟩
  have hstep (i : ℕ) : (score 0 (s (i+1)) = score 0 (s i) ∧ Step auxRules (s i) (s (i+1))) ∨
      score 0 (s (i+1)) < score 0 (s i) := by
    obtain ⟨a,b,lr,hl,he,he'⟩ := hs i
    rw [he,he']
    rcases List.mem_append.mp hl with hab|hd
    · left
      have h := under_prefix a (lr.1++b) (lr.2++b) 0 (fun u => by simpa using preserved lr hab u b) 0
      exact ⟨by simpa [List.append_assoc] using h.symm, a,b,lr,hab,rfl,rfl⟩
    · have heq : lr = oddRule := by simpa using hd
      subst lr
      have h := under_prefix a (oddRule.1++b) (oddRule.2++b) 1 (fun u => decreases u b) 0
      right
      simp only [List.append_assoc] at *
      omega
  obtain ⟨N,hN⟩ := S0032Aux.nat_noninc_const (fun i => score 0 (s i)) (fun i =>
    (hstep i).elim (fun h => Nat.le_of_eq h.1) (fun h => Nat.le_of_lt h))
  apply S0032Aux.term_AB
  refine ⟨fun j => s (N+j), fun j => ?_⟩
  have h := hstep (N+j)
  have h1 := hN j
  have h2 := hN (j+1)
  rw [← Nat.add_assoc] at h2
  exact (h.resolve_right (by omega)).2

end Collatz.P.S0065Aux

open Collatz.P.S0065Aux in
theorem Collatz.P.S0065 : Collatz.S.S0065 := ⟨loop, terminates⟩
