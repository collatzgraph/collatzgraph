import Collatz.S.S0250
import Collatz.P.S0249
import Collatz.P.S0251
import Collatz.P.S0224
import Collatz.Known.Sol.T003
import Collatz.Known.Sol.T004

/-!
# First passage and sharp linearization are equivalent

The coefficient inequality and the simple-path bound of S0224 put
the endpoint below 16. Hence the orbit will reach 1. The correction
can only grow on the way to that first visit, so S0249 already bounds
the correction at the endpoint. This proves the converse to S0251.
-/

namespace Collatz.P.S0250Aux
open Collatz.Loop S0224Aux

/-- A first-arrival inequality propagates back to every earlier point. -/
theorem of_reaches (bound : Collatz.S.S0249) {n k : ℕ} (hn : 0<n)
    (a : Above n k) (hit : Reaches T n 1) :
    2^k * T^[k] n < 2*n*3^oddCount T n k := by
  classical
  let j := Nat.find hit
  have endpt : T^[j] n = 1 := Nat.find_spec hit
  have b := bound n j hn endpt (fun _ hi => Nat.find_min hit hi)
  have kj : k ≤ j := le_of_not_gt (fun z => (a j z).ne' endpt)
  obtain ⟨d,rfl'⟩ := Nat.exists_eq_add_of_le kj
  rw [rfl',oddCount_add,pow_add,pow_add] at b
  have h := T003_affine (T^[k] n) d
  rw [←Function.iterate_add_apply,add_comm d,←rfl',endpt,mul_one] at h
  have u : 3^oddCount T (T^[k] n) d * T^[k] n ≤ 2^d := by omega
  apply Nat.lt_of_mul_lt_mul_right (a:=3^oddCount T (T^[k] n) d)
  linarith only [b,Nat.mul_le_mul_left (2^k) u]

private theorem small : ∀ x : Fin 16, 0 < x.val → ∃ j : Fin 32, T^[j.val] x.val = 1 := by
  decide +kernel

/-- The inputs may be distinct even if the endpoint is a repeat. -/
theorem passage (bound : Collatz.S.S0249) {n k : ℕ} (hn : 0<n)
    (s : Simple n k) (a : Above n k) (cross : n*3^oddCount T n k ≤ 2^k) :
    T^[k] n = 1 := by
  have force (B : ℕ) (h : 2^k * T^[k] n < B*n*3^oddCount T n k) : T^[k] n < B := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^k)
    linarith only [h,Nat.mul_le_mul_left B cross]
  have l := force 16 (residue_bound hn s a)
  obtain ⟨j,hj⟩ := small ⟨_,l⟩ (iter_pos hn k)
  have hit : Reaches T n 1 := ⟨j.val+k,by rw [Function.iterate_add_apply]; exact hj⟩
  have u := force 2 (of_reaches bound hn a hit)
  have := iter_pos hn k
  omega

theorem converse (bound : Collatz.S.S0249) : Collatz.S.S0250 := by
  intro n k hn e h
  have above : Above n k := by
    intro i hi
    have v := iter_pos hn i
    by_contra! l
    have eq : T^[i] n=1 := by omega
    cases i with
    | zero =>
      change n=1 at eq
      subst n
      have w : 2 ≤ k := by
        by_contra! a
        rw [show k=1 by omega] at h
        exact (by decide : ¬1*3^oddCount T 1 1 ≤ 2^1) h
      exact e 0 2 (by decide) w rfl
    | succ i =>
      rw [Function.iterate_succ_apply'] at eq
      have f : T^[i] n=2 := by
        rw [T] at eq
        have := iter_pos hn i
        split at eq <;> omega
      apply e i (i+1+1) (by omega) hi
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',f]
      rfl
  exact passage bound hn (fun i j ij jk => e i j ij jk.le) above h

theorem equivalence : Collatz.S.S0249 ↔ Collatz.S.S0250 := ⟨converse, Collatz.P.S0251⟩

end Collatz.P.S0250Aux

theorem Collatz.P.S0250 : Collatz.S.S0250 :=
  Collatz.P.S0250Aux.converse Collatz.P.S0249
