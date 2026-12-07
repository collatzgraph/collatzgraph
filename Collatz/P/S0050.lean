import Collatz.S.S0050
import Collatz.Known.Sol.T004

open Collatz in
theorem Collatz.P.S0050 : Collatz.S.S0050 := by
  classical
  intro hstop n _ hunbounded
  have hU : ¬ Loop.BoundedOrbit n := by
    rintro ⟨B, hB⟩
    obtain ⟨j, hj⟩ := hunbounded B
    exact (hB j).not_gt hj
  obtain ⟨start, hstart⟩ := Loop.eventually_ge n hU 2
  -- Take the least value on a tail whose values are all at least two.
  have hex : ∃ m : ℕ, ∃ t, start ≤ t ∧ T^[t] n = m :=
    ⟨T^[start] n, start, le_rfl, rfl⟩
  obtain ⟨t, ht, heq⟩ := Nat.find_spec hex
  refine ⟨t, hstart t ht, fun k => ?_⟩
  by_contra! hgap
  obtain ⟨j, _, hj⟩ := hstop _ k (hstart t ht) hgap
  have hmin : Nat.find hex ≤ T^[j] (T^[t] n) :=
    Nat.find_min' hex ⟨j + t, by omega, Function.iterate_add_apply T j t n⟩
  exact hj.not_ge (heq.le.trans hmin)
