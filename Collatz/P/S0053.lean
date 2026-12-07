import Collatz.S.S0053
import Collatz.Known.Sol3
import Collatz.P.S0041

theorem Collatz.P.S0053 : Collatz.S.S0053 := by
  intro verified n hn misses i j hj rising
  let y := T^[i] n
  have hy : 0 < y := iter_pos hn i
  have large : ∀ t, 1500000000 < T^[t] y := by
    intro t
    by_contra! small
    obtain ⟨s, hs⟩ := verified _ (iter_pos hy t) small
    exact misses ⟨s + t + i, by simpa only [Function.iterate_add_apply, y] using hs⟩
  let a := oddCount T y j
  change 2 ^ j ≤ 3 ^ a
  by_contra! contracts
  -- The product estimate applies above the verified range. The rising endpoint
  -- lets us cancel the positive initial value of the window.
  have product := mul_pow_oddCount_le 1500000000 y large j
  have scaled : (2 ^ j * 1500000001 ^ a) * y ≤ 4500000004 ^ a * y := calc
    _ = 1500000001 ^ a * (2 ^ j * y) := by ac_rfl
    _ ≤ 1500000001 ^ a * (2 ^ j * T^[j] y) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ rising)
    _ ≤ _ := product
  have impossible := Collatz.P.S0041 1500000001 a j (by decide) hj contracts
    (Nat.le_of_mul_le_mul_right scaled hy)
  omega
