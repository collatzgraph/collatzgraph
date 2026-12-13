import Collatz.S.S0288
import Collatz.Known.Sol.T009
import Collatz.Known.Sol1

open Collatz Collatz.Loop

theorem Collatz.P.S0288 : Collatz.S.S0288 := by
  intro hdiv hcycle n0 hn0 hbad
  let E (x : ℕ) := {n : ℕ | 0 < n ∧ n ≤ x ∧ ¬ Reaches T n 1}
  have fin (x : ℕ) : (E x).Finite :=
    (Set.finite_Iic x).subset (fun _ hn => hn.2.1)
  by_cases hB : BoundedOrbit n0
  · obtain ⟨i, j, hij, heq⟩ := repeat_of_bounded hB
    let p := T^[i] n0
    have hper : T^[j - i] p = p := by
      unfold p
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hij.le]
      exact heq.symm
    have hp : ¬ Reaches T p 1 := by
      rintro ⟨k, hk⟩
      exact hbad ⟨k + i, by rw [Function.iterate_add_apply]; exact hk⟩
    obtain ⟨C, hC, bound⟩ := hcycle p (j - i) (iter_pos hn0 i) (Nat.sub_pos_of_lt hij) hper hp
    refine ⟨C + p, by omega, ?_⟩
    intro x hx
    rcases Nat.lt_or_ge x p with hxp | hpx
    · have hpos : 0 < (E x).ncard := (Set.ncard_pos (fin x)).mpr ⟨n0, hn0, hx, hbad⟩
      exact le_trans (by omega : x ≤ C + p) (Nat.le_mul_of_pos_right _ (Nat.pow_pos hpos))
    refine (bound x hpx).trans (Nat.mul_le_mul (Nat.le_add_right C p)
      (Nat.pow_le_pow_left (Set.ncard_le_ncard ?_ (fin x)) 3))
    rintro n ⟨hn, hnx, a, ha⟩
    refine ⟨hn, hnx, ?_⟩
    rintro ⟨b, hb⟩
    have h : T^[b] p = T^[a] 1 := by
      rw [← ha, ← Function.iterate_add_apply, Nat.add_comm b a, Function.iterate_add_apply, hb]
    apply hp
    rcases iter_one a with h1 | h2
    · exact ⟨b, h.trans h1⟩
    · exact ⟨b + 1, by rw [Function.iterate_succ_apply', h, h2, T_two]⟩
  · unfold BoundedOrbit at hB
    push Not at hB
    obtain ⟨C, hC, bound⟩ := hdiv n0 hn0 hB
    refine ⟨C, hC, ?_⟩
    intro x hx
    refine (bound x hx).trans (Nat.mul_le_mul_left C
      (Nat.pow_le_pow_left (Set.ncard_le_ncard ?_ (fin x)) 3))
    rintro n ⟨hn, hnx, hu⟩
    refine ⟨hn, hnx, ?_⟩
    rintro ⟨k, hk⟩
    have hrep : T^[k] n = T^[2 + k] n := by
      rw [Function.iterate_add_apply, hk, show T^[2] 1 = 1 by decide]
    obtain ⟨B, hbound⟩ := bounded_of_repeat n k (2 + k) (by omega) hrep
    obtain ⟨j, hj⟩ := hu B
    exact hj.not_ge (hbound j)
