import Collatz.S.S0030
import Collatz.P.S0007
import Collatz.Known.Sol.T004

namespace Collatz.P.S0030Aux

open Collatz

/-- A uniform bound on the correction from replacing 3m by 3m + 1. -/
private theorem adjusted_pow_bound (m c : ℕ) (hm : 0 < m) :
    m * (3 * m + 1) ^ c ≤ (3 ^ c * m + 4 ^ c) * m ^ c := by
  induction c with
  | zero =>
    simp only [pow_zero, one_mul, mul_one]
    omega
  | succ c ih =>
    have hbase : 3 * m + 1 ≤ 4 * m := by omega
    have hpow := Nat.pow_le_pow_left hbase c
    calc
      m * (3 * m + 1) ^ (c + 1) =
          (m * (3 * m + 1) ^ c) * (3 * m) + m * (3 * m + 1) ^ c := by
        rw [pow_succ]
        ring
      _ ≤ ((3 ^ c * m + 4 ^ c) * m ^ c) * (3 * m) + m * (4 * m) ^ c :=
        Nat.add_le_add (Nat.mul_le_mul_right _ ih) (Nat.mul_le_mul_left _ hpow)
      _ = (3 ^ (c + 1) * m + 4 ^ (c + 1)) * m ^ (c + 1) := by
        rw [mul_pow]
        simp only [pow_succ]
        ring

private theorem adjusted_pow_lt (m c d : ℕ) (hm : 4 ^ c < m)
    (hgap : 3 ^ c < 2 ^ d) : (3 * m + 1) ^ c < 2 ^ d * m ^ c := by
  have hpos : 0 < m := (Nat.zero_le (4 ^ c)).trans_lt hm
  have hcoeff : 3 ^ c * m + 4 ^ c < 2 ^ d * m := calc
    3 ^ c * m + 4 ^ c < 3 ^ c * m + m := Nat.add_lt_add_left hm _
    _ = (3 ^ c + 1) * m := by ring
    _ ≤ 2 ^ d * m := Nat.mul_le_mul_right m (by omega)
  have hscaled : m * (3 * m + 1) ^ c < m * (2 ^ d * m ^ c) := calc
    m * (3 * m + 1) ^ c ≤ (3 ^ c * m + 4 ^ c) * m ^ c :=
      adjusted_pow_bound m c hpos
    _ < (2 ^ d * m) * m ^ c := Nat.mul_lt_mul_of_pos_right hcoeff (by positivity)
    _ = m * (2 ^ d * m ^ c) := by ring
  by_contra! h
  exact hscaled.not_ge (Nat.mul_le_mul_left m h)

private theorem density {m c d k : ℕ} (hm : 4 ^ c < m) (hgap : 3 ^ c < 2 ^ d)
    (hk : 0 < k) (hmin : ∀ j, j ≤ k → m ≤ T^[j] m) :
    c * k < d * oddCount T m k := by
  set a := oddCount T m k
  have hprefix : 2 ^ k * m ^ a ≤ (3 * m + 1) ^ a :=
    Collatz.P.S0007 m k ((Nat.zero_le (4 ^ c)).trans_lt hm) hmin
  by_contra! hdensity
  rcases Nat.eq_zero_or_pos a with ha | ha
  · simp only [ha, pow_zero, mul_one] at hprefix
    exact (Nat.one_lt_pow hk.ne' (by decide : 1 < (2 : ℕ))).not_ge hprefix
  · have hstrict : (3 * m + 1) ^ (c * a) < 2 ^ (d * a) * m ^ (c * a) := by
      simpa only [mul_pow, ← pow_mul] using
        Nat.pow_lt_pow_left (adjusted_pow_lt m c d hm hgap) ha.ne'
    have hraised : 2 ^ (k * c) * m ^ (a * c) ≤ (3 * m + 1) ^ (a * c) := by
      simpa only [mul_pow, ← pow_mul] using Nat.pow_le_pow_left hprefix c
    rw [Nat.mul_comm k c, Nat.mul_comm a c] at hraised
    have htwo : (2 : ℕ) ^ (d * a) ≤ 2 ^ (c * k) :=
      Nat.pow_le_pow_right (by decide) hdensity
    exact hstrict.not_ge ((Nat.mul_le_mul_right _ htwo).trans hraised)

end Collatz.P.S0030Aux

open Collatz

/-- Start at the minimum of a tail lying entirely above the cutoff. -/
theorem Collatz.P.S0030 : Collatz.S.S0030 := by
  intro n c d _hn hgap hunbounded N
  have hU : ¬ Collatz.Loop.BoundedOrbit n := by
    rintro ⟨B, hB⟩
    obtain ⟨j, hj⟩ := hunbounded B
    exact (hB j).not_gt hj
  obtain ⟨t₀, ht₀⟩ := Collatz.Loop.eventually_ge n hU (4 ^ c + 1)
  let start := max N t₀
  have hex : ∃ m : ℕ, ∃ t, start ≤ t ∧ T^[t] n = m :=
    ⟨T^[start] n, start, le_rfl, rfl⟩
  classical
  obtain ⟨t, ht, htm⟩ := Nat.find_spec hex
  have hm : 4 ^ c < Nat.find hex := by
    have hcutoff := ht₀ t ((le_max_right N t₀).trans ht)
    rw [htm] at hcutoff
    omega
  refine ⟨t, (le_max_left N t₀).trans ht, fun k hk => ?_⟩
  rw [htm]
  apply Collatz.P.S0030Aux.density hm hgap hk
  intro j _
  apply Nat.find_min' hex
  refine ⟨j + t, le_trans ht (by omega), ?_⟩
  rw [Function.iterate_add_apply, htm]
