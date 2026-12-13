import Collatz.S.S0275
import Collatz.Known.Sol.T004

/-! An unbounded orbit has no repeats. Start at the least value on
a tail above the verification threshold. The ceiling then puts B+1
distinct values below B, where B is the proposed horizon. -/

open Collatz Finset in
theorem Collatz.P.S0275 : Collatz.S.S0275 := by
  classical
  intro ceiling translate
  apply translate.mpr
  intro n _
  by_contra unbounded
  obtain ⟨K,large⟩ := Loop.eventually_ge n unbounded 1500000001
  have existsMin : ∃ m, ∃ t : ℕ, K ≤ t ∧ T^[t] n = m := ⟨_,K,le_rfl,rfl⟩
  obtain ⟨t,kt,eq⟩ := Nat.find_spec existsMin
  have big : 1500000000 < T^[t] n := large t kt
  have stays (j : ℕ) : T^[t] n ≤ T^[j] (T^[t] n) := by
    rw [←Function.iterate_add_apply,eq]
    exact Nat.find_min' existsMin ⟨j+t,by omega,rfl⟩
  let B := (4*T^[t] n)^20
  have card : (range B).card < (range (B+1)).card := by simp
  have inside : ∀ i ∈ range (B+1), T^[i+t] n ∈ range B := by
    intro i hi
    have le : i ≤ B := Nat.le_of_lt_succ (mem_range.mp hi)
    rw [Function.iterate_add_apply]
    exact mem_range.mpr (ceiling _ i big le (fun j _ => stays j))
  obtain ⟨i,_,j,_,ne,h⟩ := exists_ne_map_eq_of_card_lt_of_maps_to card inside
  rcases Nat.lt_or_gt_of_ne ne with l|l
  · exact unbounded (Loop.bounded_of_repeat n (i+t) (j+t) (by omega) h)
  · exact unbounded (Loop.bounded_of_repeat n (j+t) (i+t) (by omega) h.symm)
