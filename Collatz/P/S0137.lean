import Collatz.S.S0137
import Collatz.Known.Sol.T004

namespace Collatz.P.S0137Aux

private theorem rise {y z a b : ℕ} (hyz : y ≤ z) (hab : a ≤ b)
    (h : (a + 1) * y ≤ a * z) : (b + 1) * y ≤ b * z := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  have hd := Nat.mul_le_mul_left d hyz
  nlinarith only [h, hd]

private theorem drop {y z a b : ℕ} (hzy : z ≤ y) (ha : 1 ≤ a) (hab : a ≤ b)
    (h : a * z ≤ (a - 1) * y) : b * z ≤ (b - 1) * y := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [show a + d - 1 = (a - 1) + d by omega, Nat.add_mul, Nat.add_mul]
  exact Nat.add_le_add h (Nat.mul_le_mul_left d hzy)

end Collatz.P.S0137Aux

open Collatz.P.S0137Aux in
theorem Collatz.P.S0137 : Collatz.S.S0137 := by
  intro rising dropping n _ hu J hJ
  have unbounded : ¬ Loop.BoundedOrbit n := by
    rintro ⟨B, hB⟩
    obtain ⟨i, hi⟩ := hu B
    exact hi.not_ge (hB i)
  obtain ⟨s, hs⟩ := Loop.eventually_ge n unbounded (J ^ 16)
  refine ⟨s, ?_⟩
  intro i j hi hj hjJ
  let y := T^[i] n
  have floor_bound (k : ℕ) : J ^ 16 ≤ T^[k] y := by
    simpa only [y, ← Function.iterate_add_apply] using
      (show J ^ 16 ≤ T^[k + i] n from hs _ (by omega))
  have hy : 0 < y := lt_of_lt_of_le (pow_pos (by omega : 0 < J) 16) (floor_bound 0)
  have htwo : 2 ≤ J ^ 15 := (Nat.le_self_pow (by decide) J).trans' hJ
  by_cases hj1 : j = 1
  · subst j
    simp only [Function.iterate_one]
    change (_ + 1) * y ≤ _ * T y ∨ _ * T y ≤ (_ - 1) * y
    by_cases he : y % 2 = 0
    · right
      apply drop (a := 2) (by simp [T, he]; omega) (by decide) htwo
      simp [T, he]; omega
    · left
      apply rise (a := 2) (by simp [T, he]; omega) htwo
      simp [T, he]; omega
  · have hj2 : 2 ≤ j := by omega
    have pow15 : j ^ 15 ≤ J ^ 15 := Nat.pow_le_pow_left hjJ _
    by_cases hr : y ≤ T^[j] y
    · left
      apply rise hr ((Nat.pow_le_pow_right (by omega : 0 < j) (by decide : 14 ≤ 15)).trans pow15)
      by_contra! h
      obtain ⟨k, _, _, hk⟩ := rising y j hy hj2 hr h
      exact hk.not_ge (pow15.trans ((Nat.pow_le_pow_right (by omega : 0 < J)
        (by decide : 15 ≤ 16)).trans (floor_bound k)))
    · right
      have hd := Nat.lt_of_not_ge hr
      apply drop hd.le (by exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))) pow15
      by_contra! h
      obtain ⟨k, _, _, hk⟩ := dropping y j hy hj2 hd h
      exact hk.not_ge ((Nat.pow_le_pow_left hjJ 16).trans (floor_bound k))
