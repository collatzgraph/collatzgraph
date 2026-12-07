import Collatz.S.S0013
import Mathlib.Order.WellFounded

namespace Collatz.P.S0013Aux

open Collatz Collatz.D.MixedSRS
open Sym

/-- A leading one, followed by zero or more binary digits. -/
inductive Bin where
  | one
  | bit (parent : Bin) (digit : Bool)

def Bin.val : Bin → ℕ
  | .one => 1
  | .bit p b => 2 * p.val + b.toNat

private def binary : Bool → Sym
  | false => f
  | true => t

private def Bin.word : Bin → List Sym
  | .one => [L]
  | .bit p b => p.word ++ [binary b]

private theorem represent (n : ℕ) (hn : 0 < n) : ∃ p : Bin, p.val = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n = 1
    · exact ⟨.one, h.symm⟩
    obtain ⟨p, hp⟩ := ih (n / 2) (by omega) (by omega)
    rcases Nat.mod_two_eq_zero_or_one n with he | ho
    · exact ⟨.bit p false, by simp [Bin.val, hp]; omega⟩
    · exact ⟨.bit p true, by simp [Bin.val, hp]; omega⟩

private inductive Trit where | zero | one | two

private def Trit.sym : Trit → Sym
  | .zero => d0
  | .one => d1
  | .two => d2

private def Trit.val : Trit → ℕ
  | .zero => 0
  | .one => 1
  | .two => 2

/-- Carry and low bit of three times a binary digit plus a ternary digit. -/
private def splitDigit : Bool → Trit → Trit × Bool
  | false, .zero => (.zero, false)
  | false, .one  => (.zero, true)
  | false, .two  => (.one, false)
  | true,  .zero => (.one, true)
  | true,  .one  => (.two, false)
  | true,  .two  => (.two, true)

private def seed : Trit → Bin
  | .zero => .bit .one true
  | .one  => .bit (.bit .one false) false
  | .two  => .bit (.bit .one false) true

private def normalize : Bin → Trit → Bin
  | .one, d => seed d
  | .bit p b, d =>
    let cd := splitDigit b d
    .bit (normalize p cd.1) cd.2

private theorem normalize_val (p : Bin) (d : Trit) :
    (normalize p d).val = 3 * p.val + d.val := by
  induction p generalizing d with
  | one => cases d <;> rfl
  | bit p b ih =>
    cases b <;> cases d <;> simp [normalize, Bin.val, splitDigit, ih, Trit.val] <;> omega

private abbrev Chain := Relation.TransGen (Step rulesAll)

private theorem rule (x y l r : List Sym) (h : (l, r) ∈ rulesAll) :
    Chain (x ++ l ++ y) (x ++ r ++ y) :=
  .single ⟨x, y, (l, r), h, rfl, rfl⟩

private theorem append_chain {u v : List Sym} (h : Chain u v) (z : List Sym) :
    Chain (u ++ z) (v ++ z) := by
  apply Relation.TransGen.lift (fun w : List Sym => w ++ z) _ _ _ h
  rintro _ _ ⟨x, y, lr, hlr, rfl, rfl⟩
  exact ⟨x, y ++ z, lr, hlr, by simp [List.append_assoc], by simp [List.append_assoc]⟩

private theorem swap_rule (b : Bool) (d : Trit) :
    ([binary b, d.sym], [(splitDigit b d).1.sym, binary (splitDigit b d).2]) ∈ rulesAll := by
  cases b <;> cases d <;> decide

/-- Auxiliary rules push a ternary digit to the leading marker, producing
the binary representation of the same mixed-base value. -/
private theorem normalize_chain (p : Bin) (d : Trit) :
    Chain (p.word ++ [d.sym]) (normalize p d).word := by
  induction p generalizing d with
  | one =>
    apply Relation.TransGen.single
    exact ⟨[], [], ([L, d.sym], (seed d).word), by cases d <;> decide, rfl, by simp [normalize]⟩
  | bit p b ih =>
    have first := rule p.word [] _ _ (swap_rule b d)
    have rest := append_chain (ih (splitDigit b d).1) [binary (splitDigit b d).2]
    simp only [List.append_nil] at first
    simpa [Bin.word, normalize, List.append_assoc] using
      first.trans (by simpa [List.append_assoc] using rest)

private def encode (p : Bin) := p.word ++ [R]

/-- Each Collatz step above one is a nonempty sequence of rewrites. -/
private theorem simulate (p : Bin) (h : p.val ≠ 1) :
    ∃ q : Bin, q.val = T p.val ∧ Chain (encode p) (encode q) := by
  cases p with
  | one => exact (h rfl).elim
  | bit p b =>
    cases b with
    | false =>
      refine ⟨p, by simp [Bin.val, T], ?_⟩
      simpa [encode, Bin.word, binary, List.append_assoc] using
        rule p.word [] [f, R] [R] (by decide)
    | true =>
      refine ⟨normalize p .two, ?_, ?_⟩
      · simp [normalize_val, Trit.val, Bin.val, T]
        omega
      · have first := rule p.word [] [t, R] [d2, R] (by decide)
        have rest := append_chain (normalize_chain p .two) [R]
        simp only [List.append_nil] at first
        simpa [encode, Bin.word, binary, List.append_assoc] using
          first.trans (by simpa [Trit.sym, List.append_assoc] using rest)

theorem reaches (h : Terminating rulesAll) (p : Bin) : Reaches T p.val 1 := by
  have wf : WellFounded (Function.swap (Step rulesAll)) :=
    wellFounded_iff_isEmpty_descending_chain.mpr ⟨fun s => h ⟨s.val, s.property⟩⟩
  induction p using (InvImage.wf encode wf.transGen).induction with
  | h p ih =>
    by_cases hone : p.val = 1
    · exact ⟨0, hone⟩
    obtain ⟨q, hval, hchain⟩ := simulate p hone
    obtain ⟨k, hk⟩ := ih q (Relation.TransGen.swap _ _ hchain)
    exact ⟨k + 1, by rw [Function.iterate_succ_apply, ← hval, hk]⟩

end Collatz.P.S0013Aux

open Collatz.P.S0013Aux in
theorem Collatz.P.S0013 : Collatz.S.S0013 := by
  intro hterm n hn
  obtain ⟨p, rfl⟩ := represent n hn
  exact reaches hterm p
