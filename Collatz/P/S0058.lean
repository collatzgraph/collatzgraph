import Collatz.S.S0058
import Collatz.Known.Sol.T004
import Collatz.P.S0052

theorem Collatz.P.S0058 : Collatz.S.S0058 := by
  intro n _ unbounded
  have escapes : ¬ Loop.BoundedOrbit n := by
    rintro ⟨M, hM⟩
    obtain ⟨i, hi⟩ := unbounded M
    exact hi.not_ge (hM i)
  obtain ⟨start, tail⟩ := Loop.eventually_ge n escapes 1500000001
  refine ⟨start, ?_⟩
  intro i j hi hj rising
  by_contra! contracts
  -- A contracting coefficient on a short rising window would revisit the
  -- finite range that the divergent orbit has already left permanently.
  have positive : 0 < T^[i] n := lt_of_lt_of_le (by decide : 0 < 1500000001) (tail i hi)
  obtain ⟨t, _, _, small⟩ := Collatz.P.S0052 (T^[i] n) j positive hj contracts rising
  have large := tail (t + i) (by omega)
  rw [Function.iterate_add_apply] at large
  omega
