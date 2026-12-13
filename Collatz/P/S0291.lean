import Collatz.S.S0291
import Collatz.P.S0039
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

/-! One interval of halvings suffices. Its end is above the start because the
first upward step has already paid for the full coefficient deficit. -/

noncomputable section
namespace Collatz.P.S0291Aux

def bit (a k i : ℕ) : Bool := decide (i < a ∨ k ≤ i)

def orbit (x : ℝ) (a k : ℕ) : ℕ → ℝ
  | 0 => x
  | i+1 => if bit a k i then (3 * orbit x a k i + 1) / 2 else orbit x a k i / 2

theorem rise {x : ℝ} {a k i : ℕ} (h : i < a ∨ k ≤ i) :
    orbit x a k (i+1) = (3 * orbit x a k i + 1) / 2 := by
  simp [orbit,bit,h]

theorem fall {x : ℝ} {a k i : ℕ} (h : a ≤ i) (l : i < k) :
    orbit x a k (i+1) = orbit x a k i / 2 := by
  simp [orbit,bit,not_lt.mpr h,not_le.mpr l]

theorem high {x : ℝ} (hx : 0 ≤ x) (a k : ℕ) :
    ∀ i, i ≤ a → x ≤ orbit x a k i := by
  intro i hi
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [rise (.inl hi)]
    linarith [ih (by omega)]

theorem credit {x : ℝ} {a k : ℕ} (ha : 1 ≤ a) (ak : a ≤ k) :
    (3*x+1)*3^a ≤ 3*2^k*orbit x a k k := by
  have front (i : ℕ) (ip : 1 ≤ i) (hi : i ≤ a) :
      (3*x+1)*3^i ≤ 3*2^i*orbit x a k i := by
    induction i, ip using Nat.le_induction with
    | base =>
      rw [rise (.inl ha),orbit]
      norm_num
      linarith
    | succ i ip ih =>
      rw [rise (.inl hi),pow_succ,pow_succ]
      linarith only [ih (by omega),show (0:ℝ) < 2^i by positivity]
  suffices h : ∀ j, a ≤ j → j ≤ k →
      (3*x+1)*3^a ≤ 3*2^j*orbit x a k j from h k ak le_rfl
  intro j hj l
  induction j, hj using Nat.le_induction with
  | base => exact front a ha le_rfl
  | succ j hj ih =>
    rw [fall hj l,pow_succ]
    linarith only [ih (by omega)]

theorem build (n : ℕ) (np : 0 < n) :
    ∃ (b : ℕ → Bool) (y : ℕ → ℝ), y 0 = (n:ℝ) ∧
      (∀ i, y (i+1) = if b i then (3 * y i + 1) / 2 else y i / 2) ∧
      (∀ i, (n:ℝ) ≤ y i) ∧ (∀ B : ℝ, ∃ j, ∀ i, j ≤ i → B < y i) ∧
      ∃ k, (3:ℝ) ^ ((Finset.range k).filter (fun i => b i = true)).card < 2 ^ k := by
  obtain ⟨a,k,ha,gap,close⟩ := S0039Aux.exists_approx_two_over_three (3*n) (by omega)
  have ak : a ≤ k := by
    by_contra! h
    exact gap.not_ge ((Nat.pow_le_pow_right (by decide) h.le).trans
      (Nat.pow_le_pow_left (by decide) a))
  let y := orbit (n:ℝ) a k
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have endpt : (n:ℝ) ≤ y k := by
    have c : 3*(n:ℝ)*2^k ≤ (3*n+1)*3^a := by exact_mod_cast close
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 3*2^k by positivity)
    unfold y
    linarith only [c,credit (x:=n) ha ak]
  have tail (i : ℕ) (hi : k ≤ i) : (n:ℝ) + ((i:ℝ)-k)/2 ≤ y i := by
    induction i, hi using Nat.le_induction with
    | base => simpa using endpt
    | succ i hi ih =>
      have h : (k:ℝ) ≤ i := by exact_mod_cast hi
      unfold y at *
      rw [rise (.inr hi),Nat.cast_succ]
      linarith
  refine ⟨bit a k,y,rfl,fun _ => rfl,?_,?_,k,?_⟩
  · intro i
    by_cases p : i ≤ a
    · exact high hn a k i p
    by_cases q : k ≤ i
    · linarith [tail i q,show (k:ℝ) ≤ i by exact_mod_cast q]
    have mid (j : ℕ) (hj : i ≤ j) (l : j ≤ k) : y j ≤ y i ∨ y j ≤ 0 := by
      induction j, hj using Nat.le_induction with
      | base => exact .inl le_rfl
      | succ j hj ih =>
        have h : y (j+1) = y j / 2 := fall (by omega) l
        rw [h]
        rcases ih (by omega) with t | t <;> by_cases z : y j ≤ 0 <;>
          first | right; linarith | left; linarith
    rcases mid k (by omega) le_rfl with h | h
    · exact endpt.trans h
    · have : 0 < (n:ℝ) := by exact_mod_cast np
      linarith
  · intro B
    obtain ⟨j,hj⟩ := exists_nat_gt (2*B+(k:ℝ))
    refine ⟨max j k,fun i hi => ?_⟩
    have ji : (j:ℝ) ≤ i := by exact_mod_cast (le_max_left j k).trans hi
    linarith [tail i ((le_max_right j k).trans hi)]
  · have e : (Finset.range k).filter (fun i => bit a k i = true) = Finset.range a := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_range,bit,decide_eq_true_eq]
      omega
    rw [e,Finset.card_range]
    exact_mod_cast gap

end Collatz.P.S0291Aux
end

theorem Collatz.P.S0291 : Collatz.S.S0291 := by
  intro N
  obtain ⟨b,y,h⟩ := S0291Aux.build (N+1) (by omega)
  exact ⟨N+1,b,y,by omega,h⟩
