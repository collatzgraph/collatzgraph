import Collatz.S.S0060
import Collatz.Known.Sol.T004
import Collatz.Known.Sol1

open Collatz in
theorem Collatz.P.S0060 : Collatz.S.S0060 := by
  intro hproduct hbound n hn hunbounded
  have hU : ¬ Loop.BoundedOrbit n := by
    rintro ⟨M, hM⟩
    obtain ⟨i, hi⟩ := hunbounded M
    exact (hM i).not_gt hi
  -- This cutoff exceeds 30700 times the maximum permitted window length.
  obtain ⟨start, htail⟩ := Loop.eventually_ge n hU 3070000001
  refine ⟨start, fun i j hi hj hrise => ?_⟩
  by_contra! hgap
  have h := hproduct (T^[i] n) j 3070000001 (iter_pos hn i) (by decide) hrise
    (fun s _ _ => by rw [← Function.iterate_add_apply]; exact htail (s + i) (by omega))
  let a := oddCount T (T^[i] n) j
  have hm : 3070000001 ≤ 30700 * a := hbound _ a j (by decide) hj hgap h
  have ha : a < j := by
    by_contra! hle
    exact hgap.not_ge ((Nat.pow_le_pow_right (by decide) hle).trans
      (Nat.pow_le_pow_left (by decide : 2 ≤ 3) a))
  omega
