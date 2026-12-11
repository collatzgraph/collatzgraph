import Collatz.S.S0163
import Collatz.P.S0092
import Collatz.Known.Sol2

namespace Collatz.P.S0163Aux

open Collatz

private theorem crossing_of_drop {n k : ℕ} (h : T^[k] n < n) :
    3 ^ oddCount T n k < 2 ^ k := by
  have hprod : 3 ^ oddCount T n k * n < 2 ^ k * n :=
    (pow_oddCount_mul_le n k).trans_lt (Nat.mul_lt_mul_of_pos_left h (by positivity))
  exact Nat.lt_of_mul_lt_mul_right hprod

end Collatz.P.S0163Aux

open Collatz Collatz.P.S0163Aux in
theorem Collatz.P.S0163 : Collatz.S.S0163 := by
  intro hchecked
  constructor
  · intro hbound
    have hcst := Collatz.P.S0092 hchecked hbound
    refine ⟨hcst, ?_⟩
    intro n k hn hdrop hfirst
    apply hbound n k hn (crossing_of_drop hdrop)
    intro j hj
    by_contra! hcross
    obtain ⟨i, hi, hidrop⟩ := hcst n j hn hcross
    exact (Nat.not_lt_of_ge (hfirst i (hi.trans_lt hj))) hidrop
  · rintro ⟨hcst, hglide⟩ n k hn hcross hfirst
    obtain ⟨i, hi, hidrop⟩ := hcst n k hn hcross
    have hki : k ≤ i := by
      by_contra! hik
      exact (Nat.not_lt_of_ge (hfirst i hik)) (crossing_of_drop hidrop)
    have hik : i = k := hi.antisymm hki
    apply hglide n k hn (hik ▸ hidrop)
    intro j hj
    by_contra! hjdrop
    exact (Nat.not_lt_of_ge (hfirst j hj)) (crossing_of_drop hjdrop)
