import Collatz.S.S0062

theorem Collatz.P.S0062 : Collatz.S.S0062 := by
  intro n a k hn hg hp
  let x : ℚ := 3 * n + 1
  let s : ℚ := 3 * n / x
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  have hx : 0 < x := by dsimp [x]; positivity
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hprod : (2 : ℚ) ^ k * (n : ℚ) ^ a ≤ x ^ a := by dsimp [x]; exact_mod_cast hp
  have hcoef : s ^ a ≤ (3 : ℚ) ^ a / 2 ^ k := calc
    _ = (3 : ℚ) ^ a * (n : ℚ) ^ a / x ^ a := by simp only [s, div_pow, mul_pow]
    _ ≤ 3 ^ a * (n : ℚ) ^ a / (2 ^ k * (n : ℚ) ^ a) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hprod
    _ = _ := by field_simp
  -- Bernoulli applied to s = 1 - 1/x bounds the relative power gap.
  have hb := (one_add_mul_sub_le_pow (show -1 ≤ s by linarith) a).trans hcoef
  have he : 1 + (a : ℚ) * (s - 1) = (x - a) / x := by
    dsimp [s, x]
    field_simp
    ring
  rw [he] at hb
  have hlin := (div_le_div_iff₀ hx (by positivity : (0 : ℚ) < 2 ^ k)).mp hb
  have hgap : (3 : ℚ) ^ a < 2 ^ k := by exact_mod_cast hg
  have hresult : 3 * (n : ℚ) * (2 ^ k - 3 ^ a) ≤ a * 2 ^ k := by
    dsimp [x] at hlin
    linarith
  exact_mod_cast (show (3 : ℚ) * n * ((2 ^ k - 3 ^ a : ℕ) : ℚ) ≤ a * 2 ^ k by
    simpa only [Nat.cast_sub hg.le, Nat.cast_pow, Nat.cast_ofNat] using hresult)
