import Collatz.S.S0028

namespace Collatz.P.S0028Aux

/-- A certificate ends when the orbit drops. At every preceding step its
coefficient must still be at least one. -/
private def prefixOK (n : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, x, _ => decide (x < n)
  | fuel + 1, i, x, a =>
    if x < n then true else
      decide (2 ^ i ≤ 3 ^ a) && prefixOK n fuel (i + 1) (T x) (a + x % 2)

private theorem prefix_sound (n k : ℕ) (hk : 3 ^ oddCount T n k < 2 ^ k) :
    ∀ fuel i, i ≤ k → prefixOK n fuel i (T^[i] n) (oddCount T n i) = true →
      ∃ j, j ≤ k ∧ T^[j] n < n := by
  intro fuel
  induction fuel with
  | zero =>
    intro i hi cert
    exact ⟨i, hi, by simpa [prefixOK] using cert⟩
  | succ fuel ih =>
    intro i hi cert
    by_cases drop : T^[i] n < n
    · exact ⟨i, hi, drop⟩
    · simp only [prefixOK, if_neg drop, Bool.and_eq_true, decide_eq_true_eq] at cert
      have before : i < k := by
        by_contra! h
        obtain rfl : i = k := by omega
        exact hk.not_ge cert.1
      apply ih (i + 1) (by omega)
      simpa only [Function.iterate_succ_apply', oddCount] using cert.2

private theorem small_prefixes :
    ∀ i : Fin 62, prefixOK (i.val + 2) 59 0 (i.val + 2) 0 = true := by decide +kernel

theorem small (n k : ℕ) (hn : 2 ≤ n) (hs : n < 64) (hk : 3 ^ oddCount T n k < 2 ^ k) :
    ∃ j, j ≤ k ∧ T^[j] n < n := by
  have cert := small_prefixes ⟨n - 2, by omega⟩
  change prefixOK (n - 2 + 2) 59 0 (n - 2 + 2) 0 = true at cert
  rw [Nat.sub_add_cancel hn] at cert
  exact prefix_sound n k hk 59 0 (Nat.zero_le k) cert

end Collatz.P.S0028Aux

theorem Collatz.P.S0028 : Collatz.S.S0028 := by
  intro adjusted heavy n k hn hk
  by_cases small : n < 64
  · exact Collatz.P.S0028Aux.small n k hn small hk
  · have ex : ∃ t, 3 ^ oddCount T n t < 2 ^ t := ⟨k, hk⟩
    let t := Nat.find ex
    have first : 3 ^ oddCount T n t < 2 ^ t := Nat.find_spec ex
    have htk : t ≤ k := Nat.find_min' ex hk
    have prev : ∀ j, j < t → 2 ^ j ≤ 3 ^ oddCount T n j :=
      fun j hj => Nat.le_of_not_gt (Nat.find_min ex hj)
    by_contra! never
    have upper := adjusted n t (by omega) first prev
    have lower := heavy n t (by omega) (fun j hj => never j (hj.trans htk))
    exact upper.not_ge lower
