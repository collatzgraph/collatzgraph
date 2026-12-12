import Collatz.S.S0186
import Collatz.Known.Sol.T003
import Collatz.Known.Sol.T009
import Collatz.Known.Sol1

open Collatz Collatz.Loop

theorem Collatz.P.S0186 : Collatz.S.S0186 := by
  intro noCycles recordLow n hn
  constructor
  · rintro ⟨k, cross⟩
    by_contra! least
    have bounded : BoundedOrbit n := by
      by_contra h
      unfold BoundedOrbit at h
      push Not at h
      exact cross.not_ge (recordLow n hn h least k)
    obtain ⟨i, j, hij, hij'⟩ := repeat_of_bounded bounded
    have per : T^[j - i] (T^[i] n) = T^[i] n := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hij.le]
      exact hij'.symm
    rcases noCycles _ _ (iter_pos (by omega : 0 < n) i) (by omega) per with one | two
    · have := least i
      omega
    · have h := least (i + 1)
      rw [Function.iterate_succ_apply', two, T_two] at h
      omega
  · rintro ⟨j, drop⟩
    have h : 2 ^ j * T^[j] n < 2 ^ j * n :=
      Nat.mul_lt_mul_of_pos_left drop (by positivity)
    rw [T003_affine n j] at h
    exact ⟨j, Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt (Nat.le_add_right _ _) h)⟩
