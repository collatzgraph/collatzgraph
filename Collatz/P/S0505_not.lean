import Collatz.S.S0505

/-!
# Refutation of S0505

We exhibit the explicit counterexample `n = 1972764891` (`0x759600db`, degree 30), which lies on a
`CL5`-cycle of minimal period `p = 672` with `336 = 2^4 * 21` odd iterates (`j = 4`, `u = 21`),
violating `u ≤ 2^j` (`21 > 16`).

To make the 672-step orbit verification fast and portable across all Lean 4 kernels without
`native_decide` or custom recursion depth limits, we represent integers as trimmed LSB-first
`List Bool` bit-lists, prove exact correspondence with `CL5`, and verify the 672-step cycle in
twenty-one 32-step segments via `decide`.
-/

namespace Collatz.P.S0505NotAux

open Collatz.D.CarryLessFamily

def toNat : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * toNat bs

def xorBits : List Bool → List Bool → List Bool
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => xor x y :: xorBits xs ys

def trim : List Bool → List Bool
  | [] => []
  | b :: bs =>
    match trim bs with
    | [] => if b then [true] else []
    | bs' => b :: bs'

def cl5Bits : List Bool → List Bool
  | [] => []
  | false :: ks => ks
  | true :: ks => trim (xorBits ks (false :: true :: ks))

def checkSeg (target : List Bool) (checkEnd : Bool) :
    ℕ → List Bool → ℕ → List Bool → ℕ → Bool
  | 0, cur, odds, endCur, endOdds => decide (cur = endCur) && decide (odds = endOdds)
  | k + 1, cur, odds, endCur, endOdds =>
    let next := cl5Bits cur
    let odds' := if cur.headD false then odds + 1 else odds
    (if checkEnd || k > 0 then decide (next ≠ target) else true) &&
      checkSeg target checkEnd k next odds' endCur endOdds

lemma testBit_toNat (xs : List Bool) : ∀ k : ℕ, (toNat xs).testBit k = xs.getD k false := by
  induction xs with
  | nil =>
    intro k
    simp [toNat]
  | cons b bs ih =>
    intro k
    cases k with
    | zero =>
      cases b <;> simp [toNat, Nat.testBit_zero]
    | succ k =>
      rw [Nat.testBit_succ]
      have hdiv : ((if b then 1 else 0) + 2 * toNat bs) / 2 = toNat bs := by
        cases b <;> simp
        omega
      simpa [toNat, hdiv] using ih k

lemma getD_xorBits (xs : List Bool) :
    ∀ (ys : List Bool) (k : ℕ),
      (xorBits xs ys).getD k false = xor (xs.getD k false) (ys.getD k false) := by
  induction xs with
  | nil =>
    intro ys k
    simp [xorBits]
  | cons x xs ih =>
    intro ys k
    cases ys with
    | nil =>
      simp [xorBits]
    | cons y ys =>
      cases k with
      | zero => simp [xorBits]
      | succ k => simpa [xorBits] using ih ys k

lemma toNat_xorBits (xs ys : List Bool) : toNat (xorBits xs ys) = toNat xs ^^^ toNat ys := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_xor, testBit_toNat, testBit_toNat, testBit_toNat, getD_xorBits]

lemma toNat_trim (xs : List Bool) : toNat (trim xs) = toNat xs := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    simp only [trim]
    cases h : trim bs with
    | nil =>
      have hbs : toNat bs = 0 := by rw [← ih, h]; rfl
      cases b <;> simp [toNat, hbs]
    | cons c cs =>
      have hbs : toNat (c :: cs) = toNat bs := by rw [← h, ih]
      change (if b then 1 else 0) + 2 * toNat (c :: cs) = (if b then 1 else 0) + 2 * toNat bs
      rw [hbs]

lemma trim_eq_nil_of_toNat_eq_zero (xs : List Bool) (h : toNat xs = 0) : trim xs = [] := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    have hb : b = false := by cases b <;> simp [toNat] at h ⊢
    have hbs : toNat bs = 0 := by subst hb; simp [toNat] at h; omega
    subst hb
    simp [trim, ih hbs]

lemma trim_trim (xs : List Bool) : trim (trim xs) = trim xs := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    simp only [trim]
    cases h : trim bs with
    | nil => cases b <;> rfl
    | cons c cs =>
      have h' : trim (c :: cs) = c :: cs := by rw [← h, ih]
      rw [trim, h']

lemma trim_tail_of_trim_cons {b : Bool} {bs : List Bool} (h : trim (b :: bs) = b :: bs) :
    trim bs = bs := by
  simp only [trim] at h
  cases ht : trim bs with
  | nil =>
    rw [ht] at h
    cases b with
    | false => cases h
    | true => injection h
  | cons c cs =>
    rw [ht] at h
    injection h

lemma eq_of_toNat_eq_of_trim {xs ys : List Bool}
    (hx : trim xs = xs) (hy : trim ys = ys) (h : toNat xs = toNat ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    have h0 : toNat ys = 0 := by simpa [toNat] using h.symm
    rw [← hy, trim_eq_nil_of_toNat_eq_zero ys h0]
  | cons a as ih =>
    cases ys with
    | nil =>
      have h0 : toNat (a :: as) = 0 := by simpa [toNat] using h
      have hnil := trim_eq_nil_of_toNat_eq_zero (a :: as) h0
      rw [hx] at hnil
      cases hnil
    | cons b bs =>
      have hab : a = b := by
        cases a <;> cases b <;> simp [toNat] at h ⊢ <;> omega
      subst hab
      have hnat : toNat as = toNat bs := by
        cases a <;> simp [toNat] at h <;> omega
      have htas := trim_tail_of_trim_cons hx
      have htbs := trim_tail_of_trim_cons hy
      rw [ih htas htbs hnat]

lemma trim_cl5Bits {xs : List Bool} (h : trim xs = xs) : trim (cl5Bits xs) = cl5Bits xs := by
  cases xs with
  | nil => rfl
  | cons b bs =>
    cases b with
    | false => exact trim_tail_of_trim_cons h
    | true => exact trim_trim _

lemma trim_iter_cl5Bits (k : ℕ) {xs : List Bool} (h : trim xs = xs) :
    trim (cl5Bits^[k] xs) = cl5Bits^[k] xs := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact trim_cl5Bits ih

lemma cl5_odd_eq (k : ℕ) : CL5 (1 + 2 * k) = k ^^^ (2 * (1 + 2 * k)) := by
  have hodd : (1 + 2 * k) % 2 = 1 := by omega
  have hcl : CL5 (1 + 2 * k) = ((1 + 2 * k) ^^^ (4 * (1 + 2 * k)) ^^^ 1) / 2 := by
    simp [CL5, hodd]
  rw [hcl]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [← Nat.testBit_succ, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_xor]
  have h1 : (1 : ℕ).testBit (j + 1) = false := by
    rw [Nat.testBit_succ]; simp
  have h2 : (1 + 2 * k).testBit (j + 1) = k.testBit j := by
    rw [Nat.testBit_succ]
    have : (1 + 2 * k) / 2 = k := by omega
    rw [this]
  have h3 : (4 * (1 + 2 * k)).testBit (j + 1) = (2 * (1 + 2 * k)).testBit j := by
    rw [Nat.testBit_succ]
    have : (4 * (1 + 2 * k)) / 2 = 2 * (1 + 2 * k) := by omega
    rw [this]
  rw [h1, h2, h3, Bool.xor_false]

lemma toNat_cl5Bits (xs : List Bool) : toNat (cl5Bits xs) = CL5 (toNat xs) := by
  cases xs with
  | nil => simp [cl5Bits, toNat, CL5]
  | cons b bs =>
    cases b with
    | false =>
      simp [cl5Bits, toNat, CL5]
    | true =>
      simp only [cl5Bits, toNat_trim, toNat_xorBits, toNat, Bool.false_eq_true, ↓reduceIte,
        zero_add]
      rw [cl5_odd_eq]

lemma toNat_iter_cl5Bits (k : ℕ) (xs : List Bool) :
    toNat (cl5Bits^[k] xs) = CL5^[k] (toNat xs) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', toNat_cl5Bits, ih]

lemma mod_two_toNat_eq_one_iff (xs : List Bool) :
    toNat xs % 2 = 1 ↔ xs.headD false = true := by
  cases xs with
  | nil => simp [toNat]
  | cons b bs =>
    cases b <;> simp [toNat]

lemma card_filter_range_succ_shift (k : ℕ) (f : ℕ → Prop) [DecidablePred f] :
    ((Finset.range (k + 1)).filter f).card =
      (if f 0 then 1 else 0) + ((Finset.range k).filter (fun i => f (i + 1))).card := by
  induction k with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.filter_singleton, Finset.range_zero,
      Finset.filter_empty, Finset.card_empty, add_zero]
    split_ifs <;> simp
  | succ k ih =>
    conv_lhs => rw [Finset.range_add_one, Finset.filter_insert]
    conv_rhs => rw [Finset.range_add_one, Finset.filter_insert]
    have hnot1 : k + 1 ∉ (Finset.range (k + 1)).filter f := by simp
    have hnot2 : k ∉ (Finset.range k).filter (fun i => f (i + 1)) := by simp
    by_cases hf : f (k + 1)
    · simp only [hf, ↓reduceIte, Finset.card_insert_of_notMem hnot1,
        Finset.card_insert_of_notMem hnot2]
      omega
    · simp only [hf, ↓reduceIte]
      exact ih

def oddBits (xs : List Bool) (k : ℕ) : ℕ :=
  ((Finset.range k).filter (fun i => (cl5Bits^[i] xs).headD false = true)).card

lemma oddBits_succ (xs : List Bool) (k : ℕ) :
    oddBits xs (k + 1) = (if xs.headD false = true then 1 else 0) + oddBits (cl5Bits xs) k := by
  unfold oddBits
  rw [card_filter_range_succ_shift]
  rfl

lemma oddBits_add (xs : List Bool) (a b : ℕ) :
    oddBits xs (a + b) = oddBits xs a + oddBits (cl5Bits^[a] xs) b := by
  induction a generalizing xs with
  | zero => simp [oddBits]
  | succ a ih =>
    rw [Nat.succ_add, oddBits_succ, oddBits_succ, Function.iterate_succ_apply, ih]
    omega

lemma checkSeg_spec (target : List Bool) (checkEnd : Bool) :
    ∀ (k : ℕ) (cur : List Bool) (odds : ℕ) (endCur : List Bool) (endOdds : ℕ),
      checkSeg target checkEnd k cur odds endCur endOdds = true →
      cl5Bits^[k] cur = endCur ∧
      (∀ q : ℕ, 0 < q → (if checkEnd then q ≤ k else q < k) → cl5Bits^[q] cur ≠ target) ∧
      odds + oddBits cur k = endOdds := by
  intro k
  induction k with
  | zero =>
    intro cur odds endCur endOdds h
    simp only [checkSeg, Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨h.1, ?_, ?_⟩
    · intro q hq1 hq2
      split_ifs at hq2 <;> omega
    · simp [oddBits, h.2]
  | succ k ih =>
    intro cur odds endCur endOdds h
    simp only [checkSeg, Bool.and_eq_true] at h
    obtain ⟨hstep, hrest⟩ := h
    obtain ⟨hend, hmin, hcard⟩ :=
      ih (cl5Bits cur) (if cur.headD false then odds + 1 else odds) endCur endOdds hrest
    refine ⟨?_, ?_, ?_⟩
    · rw [Function.iterate_succ_apply]
      exact hend
    · intro q hq1 hq2
      cases q with
      | zero => omega
      | succ q' =>
        rw [Function.iterate_succ_apply]
        cases q' with
        | zero =>
          have hcond : (checkEnd || decide (k > 0)) = true := by
            cases checkEnd with
            | true => rfl
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hq2
              simp [show k > 0 by omega]
          simp only [hcond, ↓reduceIte, decide_eq_true_eq] at hstep
          exact hstep
        | succ q'' =>
          apply hmin (q'' + 1) (by omega)
          split_ifs at hq2 ⊢ <;> omega
    · rw [oddBits_succ]
      cases hc : cur.headD false <;> simp only [hc, Bool.false_eq_true, ↓reduceIte] at hcard ⊢ <;> omega

lemma seg_chain {target a b c : List Bool} {n1 n2 o0 o1 o2 : ℕ}
    (h1 : cl5Bits^[n1] a = b ∧ (∀ q, 0 < q → q ≤ n1 → cl5Bits^[q] a ≠ target) ∧ o0 + oddBits a n1 = o1)
    (h2 : cl5Bits^[n2] b = c ∧ (∀ q, 0 < q → q ≤ n2 → cl5Bits^[q] b ≠ target) ∧ o1 + oddBits b n2 = o2) :
    cl5Bits^[n1 + n2] a = c ∧
    (∀ q, 0 < q → q ≤ n1 + n2 → cl5Bits^[q] a ≠ target) ∧
    o0 + oddBits a (n1 + n2) = o2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [add_comm, Function.iterate_add_apply, h1.1, h2.1]
  · intro q hq1 hq2
    by_cases hle : q ≤ n1
    · exact h1.2.1 q hq1 hle
    · have hqeq : q = (q - n1) + n1 := by omega
      rw [hqeq, Function.iterate_add_apply, h1.1]
      exact h2.2.1 (q - n1) (by omega) (by omega)
  · rw [oddBits_add, h1.1]
    omega

lemma seg_finish {target a b c : List Bool} {n1 n2 o0 o1 o2 : ℕ}
    (h1 : cl5Bits^[n1] a = b ∧ (∀ q, 0 < q → q ≤ n1 → cl5Bits^[q] a ≠ target) ∧ o0 + oddBits a n1 = o1)
    (h2 : cl5Bits^[n2] b = c ∧ (∀ q, 0 < q → q < n2 → cl5Bits^[q] b ≠ target) ∧ o1 + oddBits b n2 = o2) :
    cl5Bits^[n1 + n2] a = c ∧
    (∀ q, 0 < q → q < n1 + n2 → cl5Bits^[q] a ≠ target) ∧
    o0 + oddBits a (n1 + n2) = o2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [add_comm, Function.iterate_add_apply, h1.1, h2.1]
  · intro q hq1 hq2
    by_cases hle : q ≤ n1
    · exact h1.2.1 q hq1 hle
    · have hqeq : q = (q - n1) + n1 := by omega
      rw [hqeq, Function.iterate_add_apply, h1.1]
      exact h2.2.1 (q - n1) (by omega) (by omega)
  · rw [oddBits_add, h1.1]
    omega

def x0 : List Bool := [true, true, false, true, true, false, true, true, false, false, false, false, false, false, false, false, false, true, true, false, true, false, false, true, true, false, true, false, true, true, true]
def x1 : List Bool := [true, true, true, false, true, false, false, true, false, false, false, true, true, true, true, false, true, false, false, true, true, true, true, false, false, false, false, false, false, true, false, true, true, true, true, true, false, false, true, true, true, true, false, false, false, true, false, true, true]
def x2 : List Bool := [true, true, false, true, true, true, false, true, true, false, true, true, false, true, true, false, true, false, true, true, false, false, true, false, true, false, true, false, true, true, true, false, false, true, true, false, true, false, false, true, true, false, true, false, true, true, true]
def x3 : List Bool := [true, false, true, true, true, true, false, true, true, false, true, true, false, false, false, false, false, false, false, false, false, true, true, false, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, false, false, false, false, false, false, false, false, true, true, false, true, false, false, true, true, false, true, false, true, true, true]
def x4 : List Bool := [true, false, true, true, false, true, true, false, true, false, true, true, false, false, false, false, false, true, true, false, true, true, true, true, false, false, false, true, true, false, false, false, true, true, false, true, true, false, true, true, false, false, false, false, false, false, false, false, false, true, true, false, true, false, false, true, true, false, true, false, true, true, true]
def x5 : List Bool := [true, true, true, false, false, false, true, false, false, true, false, true, false, false, false, false, false, true, true, false, true, true, false, true, true, true, false, true, true, false, true, true, false, true, true, false, true, false, true, true, false, false, false, false, false, true, true, false, true, true, false, true, true, true, true, true, false, true, false, true, true, false, true, true, true, true, false, true, false, true, false, false, true, true, true]
def x6 : List Bool := [true, true, false, false, false, true, false, true, false, false, false, false, false, true, true, false, true, true, false, true, true, true, true, true, false, true, true, true, false, true, true, true, true, true, false, false, false, false, true, true, true, true, false, true, true, false, true, true, false, true, true, false, true, false, false, true, true, true, false, false, false, true, true, true, true, false, true, false, true, true, true]
def x7 : List Bool := [false, false, false, false, false, true, true, false, true, true, false, true, true, true, false, true, true, false, true, true, false, true, true, false, true, false, true, true, false, false, false, false, false, true, true, false, true, true, false, true, true, true, false, true, true, false, true, true, false, true, true, false, true, false, false, true, true, true, false, false, false, true, true, true, true, false, true, false, true, true, true]
def x8 : List Bool := [true, false, true, false, true, false, true, false, true, false, true, false, true, true, false, true, true, false, true, true, false, false, true, true, true, false, false, true, false, false, true, true, false, false, false, false, false, false, true, true, false, false, false, true, true, true, false, false, false, true, true, true, false, true, false, false, true, true, true, true, true, false, false, true, true, true, false, true, true]
def x9 : List Bool := [false, true, true, false, false, false, false, false, false, true, true, false, true, false, true, true, false, false, false, false, false, true, true, false, true, true, false, true, true, true, false, true, true, false, true, true, false, true, true, false, true, false, true, true, false, false, false, false, false, true, true, false, true, true, true, true, false, false, true, true, false, true, false, false, true, true, true]
def x10 : List Bool := [true, true, false, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, false, false, true, true, true, true, false, true, false, false, true, false, true, false, true, false, true, true, false, true, false, true, true, false, false, false, false, false, true, true, false, true, true, true, true, false, false, true, true, false, true, false, false, true, true, true]
def x11 : List Bool := [true, false, true, false, true, true, true, false, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, false, true, true, false, false, false, false, false, true, true, false, true, true, false, true, true, true, false, true, true, false, true, true, false, true, true, false, true, false, false, true, true, true, false, false, false, true, true, true, true, false, true, false, true, true, true]
def x12 : List Bool := [false, true, true, false, true, false, true, true, true, false, true, true, false, true, true, false, true, true, false, true, true, true, true, true, false, true, true, true, false, true, true, true, true, true, false, false, false, false, true, true, true, true, false, true, true, false, true, true, false, true, true, false, true, false, false, true, true, true, false, false, false, true, true, true, true, false, true, false, true, true, true]
def x13 : List Bool := [false, false, true, false, false, false, false, false, false, true, true, true, false, false, false, true, true, true, false, false, false, true, true, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true, true, false, false, false, true, true, true, false, false, false, true, true, true, false, true, false, false, true, true, true, true, true, false, false, true, true, true, false, true, true]
def x14 : List Bool := [false, false, false, false, false, true, true, false, true, true, false, true, true, true, false, true, true, false, true, true, false, true, false, false, false, true, false, true, true, true, false, true, false, false, false, false, true, false, true, true, true, false, true, true, true, false, true, true, true, true, false, true, false, true, false, false, true, true, true]
def x15 : List Bool := [false, false, true, true, true, true, true, true, false, true, false, true, true, false, false, true, false, false, true, true, true, false, false, true, true, false, false, false, false, true, false, false, true, false, false, false, true, true, true, true, false, false, true, true, false, true, false, false, true, true, true]
def x16 : List Bool := [true, true, false, true, true, true, false, false, false, true, true, true, false, true, true, false, true, false, true, false, true, true, true, true, true, true, true, false, false, true, false, true, true, false, true, false, true, true, false, false, true, true, true, true, true, false, false, true, true, true, false, true, true]
def x17 : List Bool := [false, false, false, false, true, true, true, true, false, true, false, true, true, false, false, true, false, false, true, true, true, false, false, true, true, false, false, false, false, true, false, false, true, false, false, false, true, true, true, true, false, false, true, true, false, true, false, false, true, true, true]
def x18 : List Bool := [false, false, false, false, false, false, false, false, false, true, true, false, true, true, false, true, true, true, false, true, true, false, false, true, true, false, false, false, false, true, false, false, true, false, false, false, true, true, true, true, false, false, true, true, false, true, false, false, true, true, true]
def x19 : List Bool := [true, false, true, true, true, true, true, true, true, true, true, false, false, true, true, false, true, true, false, true, true, true, true, true, false, true, false, true, true, false, true, true, true, true, false, true, false, true, false, false, true, true, true]
def x20 : List Bool := [false, true, true, false, true, true, false, true, true, true, false, true, true, false, true, true, false, true, true, false, true, false, false, true, true, true, false, false, false, true, true, true, true, false, true, false, true, true, true]

lemma x0_trim : trim x0 = x0 := by decide
lemma x0_toNat : toNat x0 = 1972764891 := by decide

lemma seg0 : checkSeg x0 true 32 x0 0 x1 25 = true := by decide
lemma seg1 : checkSeg x0 true 32 x1 25 x2 40 = true := by decide
lemma seg2 : checkSeg x0 true 32 x2 40 x3 64 = true := by decide
lemma seg3 : checkSeg x0 true 32 x3 64 x4 80 = true := by decide
lemma seg4 : checkSeg x0 true 32 x4 80 x5 102 = true := by decide
lemma seg5 : checkSeg x0 true 32 x5 102 x6 116 = true := by decide
lemma seg6 : checkSeg x0 true 32 x6 116 x7 132 = true := by decide
lemma seg7 : checkSeg x0 true 32 x7 132 x8 147 = true := by decide
lemma seg8 : checkSeg x0 true 32 x8 147 x9 162 = true := by decide
lemma seg9 : checkSeg x0 true 32 x9 162 x10 178 = true := by decide
lemma seg10 : checkSeg x0 true 32 x10 178 x11 196 = true := by decide
lemma seg11 : checkSeg x0 true 32 x11 196 x12 212 = true := by decide
lemma seg12 : checkSeg x0 true 32 x12 212 x13 227 = true := by decide
lemma seg13 : checkSeg x0 true 32 x13 227 x14 238 = true := by decide
lemma seg14 : checkSeg x0 true 32 x14 238 x15 250 = true := by decide
lemma seg15 : checkSeg x0 true 32 x15 250 x16 267 = true := by decide
lemma seg16 : checkSeg x0 true 32 x16 267 x17 282 = true := by decide
lemma seg17 : checkSeg x0 true 32 x17 282 x18 298 = true := by decide
lemma seg18 : checkSeg x0 true 32 x18 298 x19 310 = true := by decide
lemma seg19 : checkSeg x0 true 32 x19 310 x20 324 = true := by decide
lemma seg20 : checkSeg x0 false 32 x20 324 x0 336 = true := by decide

end Collatz.P.S0505NotAux

open Collatz.D.CarryLessFamily Collatz.P.S0505NotAux in
theorem Collatz.P.S0505_not : ¬ Collatz.S.S0505 := by
  intro h
  have s0 := checkSeg_spec x0 true 32 x0 0 x1 25 seg0
  have s1 := checkSeg_spec x0 true 32 x1 25 x2 40 seg1
  have s2 := checkSeg_spec x0 true 32 x2 40 x3 64 seg2
  have s3 := checkSeg_spec x0 true 32 x3 64 x4 80 seg3
  have s4 := checkSeg_spec x0 true 32 x4 80 x5 102 seg4
  have s5 := checkSeg_spec x0 true 32 x5 102 x6 116 seg5
  have s6 := checkSeg_spec x0 true 32 x6 116 x7 132 seg6
  have s7 := checkSeg_spec x0 true 32 x7 132 x8 147 seg7
  have s8 := checkSeg_spec x0 true 32 x8 147 x9 162 seg8
  have s9 := checkSeg_spec x0 true 32 x9 162 x10 178 seg9
  have s10 := checkSeg_spec x0 true 32 x10 178 x11 196 seg10
  have s11 := checkSeg_spec x0 true 32 x11 196 x12 212 seg11
  have s12 := checkSeg_spec x0 true 32 x12 212 x13 227 seg12
  have s13 := checkSeg_spec x0 true 32 x13 227 x14 238 seg13
  have s14 := checkSeg_spec x0 true 32 x14 238 x15 250 seg14
  have s15 := checkSeg_spec x0 true 32 x15 250 x16 267 seg15
  have s16 := checkSeg_spec x0 true 32 x16 267 x17 282 seg16
  have s17 := checkSeg_spec x0 true 32 x17 282 x18 298 seg17
  have s18 := checkSeg_spec x0 true 32 x18 298 x19 310 seg18
  have s19 := checkSeg_spec x0 true 32 x19 310 x20 324 seg19
  have s20 := checkSeg_spec x0 false 32 x20 324 x0 336 seg20
  simp only [↓reduceIte] at s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19
  simp only [Bool.false_eq_true, ↓reduceIte] at s20
  have c01 := seg_chain s0 s1
  have c02 := seg_chain c01 s2
  have c03 := seg_chain c02 s3
  have c04 := seg_chain c03 s4
  have c05 := seg_chain c04 s5
  have c06 := seg_chain c05 s6
  have c07 := seg_chain c06 s7
  have c08 := seg_chain c07 s8
  have c09 := seg_chain c08 s9
  have c10 := seg_chain c09 s10
  have c11 := seg_chain c10 s11
  have c12 := seg_chain c11 s12
  have c13 := seg_chain c12 s13
  have c14 := seg_chain c13 s14
  have c15 := seg_chain c14 s15
  have c16 := seg_chain c15 s16
  have c17 := seg_chain c16 s17
  have c18 := seg_chain c17 s18
  have c19 := seg_chain c18 s19
  have c20 := seg_finish c19 s20
  have hsum :
      32 + 32 + 32 + 32 + 32 + 32 + 32 + 32 + 32 + 32 + 32 + 32 + 32 + 32 + 32 + 32 + 32 + 32 +
        32 + 32 + 32 = 672 := rfl
  rw [hsum] at c20
  obtain ⟨hend, hmin, hcard⟩ := c20
  have hcyc : CL5^[672] (toNat x0) = toNat x0 := by
    rw [← toNat_iter_cl5Bits, hend]
  have hmin_nat : ∀ q : ℕ, 0 < q → q < 672 → CL5^[q] (toNat x0) ≠ toNat x0 := by
    intro q hq1 hq2 heq
    rw [← toNat_iter_cl5Bits] at heq
    have hbit := eq_of_toNat_eq_of_trim (trim_iter_cl5Bits q x0_trim) x0_trim heq
    exact hmin q hq1 hq2 hbit
  have hodd : ((Finset.range 672).filter (fun i => CL5^[i] (toNat x0) % 2 = 1)).card = 2 ^ 4 * 21 := by
    have hcongr : (Finset.range 672).filter (fun i => CL5^[i] (toNat x0) % 2 = 1) =
        (Finset.range 672).filter (fun i => (cl5Bits^[i] x0).headD false = true) := by
      apply Finset.filter_congr
      intro i _
      rw [← toNat_iter_cl5Bits, mod_two_toNat_eq_one_iff]
    rw [hcongr]
    change oddBits x0 672 = 2 ^ 4 * 21
    omega
  have hpos : 0 < toNat x0 := by rw [x0_toNat]; decide
  have hle := h (toNat x0) 672 4 21 hpos (by decide) hcyc hmin_nat hodd (by decide)
  omega
