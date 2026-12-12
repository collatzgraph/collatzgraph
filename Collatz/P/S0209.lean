import Collatz.S.S0209
import Collatz.P.S0046
import Collatz.Known.Sol.T003
import Collatz.Known.Sol.T004

/-! Near-returns in the quadratic regime. We prove the strict bound
4*(endpoint-n) < a. The numerical window first forces a long prefix.
To control the additive term we sum reciprocal coefficients in blocks
of 19, rotating at a maximum in each block. -/

namespace Collatz.P.S0209Aux

open Collatz Collatz.Loop Collatz.P.S0046Aux

theorem advance {n k a : ℕ} (size : 2*k^2 ≤ n) (ha : 0 < a) (ak : a < k)
    (cross : 3^a < 2^k) (prod : 2^k * n^a ≤ (3*n+1)^a)
    (u v p q c : ℕ) (lo : 2^u ≤ 3^v) (hi : 3^q < 2^p)
    (det : p*v = u*q+1) (err : 3^q * (c+1) ≤ 2^p * c)
    (prev : c+1 ≤ 6*k) : u+p ≤ k := by
  by_contra! hk
  have sep := farey_gap u v p q k a lo hi det cross hk
  have hgap : 3^a*(c+1) ≤ 2^k * c := by
    apply Nat.le_of_mul_le_mul_left (c := 3^q) _ (by positivity)
    calc
      _ = (3^q*(c+1))*3^a := by ac_rfl
      _ ≤ (2^p*c)*3^a := Nat.mul_le_mul_right _ err
      _ = 2^p*3^a*c := by ac_rfl
      _ ≤ 2^k*3^q*c := Nat.mul_le_mul_right _ sep
      _ = _ := by ac_rfl
  have impossible : 6*k*k < 6*k*k := calc
    _ ≤ 3*n := by nlinarith only [size]
    _ ≤ (c+1)*a := bound_n_of_gap ha hgap prod
    _ < (c+1)*k := Nat.mul_lt_mul_of_pos_left ak (by omega)
    _ ≤ _ := Nat.mul_le_mul_right _ prev
  exact impossible.false

/-- This conclusion already holds for the two numerical inequalities,
without a relation between a and the parities of n. -/
theorem length {n k a : ℕ} (size : 2*k^2 ≤ n)
    (cross : 3^a < 2^k) (prod : 2^k * n^a ≤ (3*n+1)^a) :
    301994 ≤ k := by
  have ha : 0 < a := by
    by_contra! h
    have e : a = 0 := by omega
    simp only [e,pow_zero,mul_one] at cross prod
    omega
  have ak : a < k := by
    by_contra! h
    exact cross.not_ge ((Nat.pow_le_pow_right (by decide) h).trans
      (Nat.pow_le_pow_left (by decide) _))
  have step := advance size ha ak cross prod
  have h0 : 8 ≤ k := step 3 2 5 3 6
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by omega)
  have h1 : 65 ≤ k := step 19 12 46 29 40
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by omega)
  have h2 : 485 ≤ k := step 84 53 401 253 322
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by omega)
  have h3 : 17349 ≤ k := step 1054 665 16295 10281 2722
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by omega)
  have h4 : 75235 ≤ k := step 50508 31867 24727 15601 54961
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by omega)
  exact step 176251 111202 125743 79335 272872
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by omega)

noncomputable def q (n t : ℕ) : ℝ := 2 ^ t / 3 ^ oddCount T n t

theorem q_pos (n t : ℕ) : 0 < q n t := by unfold q; positivity

@[simp] theorem q_zero (n : ℕ) : q n 0 = 1 := by simp [q, oddCount]

theorem q_add (n t k : ℕ) : q n (t + k) = q n t * q (T^[t] n) k := by
  simp only [q, oddCount_add, pow_add]
  ring

theorem norm_lower (n t : ℕ) : (n : ℝ) ≤ (T^[t] n : ℝ) * q n t := by
  have h : n * 3 ^ oddCount T n t ≤ T^[t] n * 2 ^ t := by
    rw [mul_comm n, mul_comm (T^[t] n), T003_affine]
    exact Nat.le_add_right _ _
  rw [q, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  exact_mod_cast h

theorem norm_mono (n : ℕ) {i j : ℕ} (h : i ≤ j) :
    (T^[i] n : ℝ) * q n i ≤ T^[j] n * q n j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [q_add, Nat.add_comm i k, Function.iterate_add_apply, mul_comm (q n i), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (norm_lower _ _) (q_pos _ _).le

noncomputable def mass (n t : ℕ) : ℝ := T^[t] n * q n t

/-- The exact telescoping identity uses every input, without a parity filter. -/
theorem sum_identity (n k : ℕ) :
    4 * mass n k + q n k = 4 * n + 1 + ∑ i ∈ Finset.range k, q n i := by
  induction k with
  | zero => simp [mass]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih, mass, mass, q_add,
      Function.iterate_succ_apply']
    let x := T^[k] n
    rcases Nat.mod_two_eq_zero_or_one x with he | ho
    · have step : 2 * (T x : ℝ) = x := by exact_mod_cast two_T_even' he
      have coef : q x 1 = 2 := by norm_num [q, oddCount, he]
      change 4 * ((T x : ℝ) * (q n k * q x 1)) + q n k * q x 1 =
        4 * ((x : ℝ) * q n k) + q n k + q n k
      rw [coef]
      linarith [congrArg (fun r : ℝ => r * q n k) step]
    · have step : 2 * (T x : ℝ) = 3 * x + 1 := by exact_mod_cast two_T_odd' ho
      have coef : q x 1 = 2 / 3 := by norm_num [q, oddCount, ho]
      change 4 * ((T x : ℝ) * (q n k * q x 1)) + q n k * q x 1 =
        4 * ((x : ℝ) * q n k) + q n k + q n k
      rw [coef]
      linarith [congrArg (fun r : ℝ => r * q n k) step]


/-- Envelope indexed by the backward distance from the largest term.
For a point after the maximum, the index wraps around modulo 19. -/
def expo (d : ℕ) : ℕ := 12*d/19
noncomputable def roof (d : ℕ) : ℝ := 3^expo d / 2^d

theorem forward {x d : ℕ} (hd : d < 19) (h : q x d ≤ 1) :
    q x d ≤ roof (19-d) := by
  have h₂ : 2^d ≤ 3^oddCount T x d := by
    rw [q,div_le_one (by positivity)] at h
    exact_mod_cast h
  have h₃ : 12*d ≤ 19*oddCount T x d := by
    by_cases dz : d = 0
    · simp [dz]
    have lt : (3:ℕ)^(5*d) < 3^(8*oddCount T x d) := calc
      _ = (3^5)^d := pow_mul _ _ _
      _ < (2^8)^d := Nat.pow_lt_pow_left (by decide) dz
      _ = (2^d)^8 := by rw [← pow_mul, Nat.mul_comm 8, pow_mul]
      _ ≤ (3^oddCount T x d)^8 := Nat.pow_le_pow_left h₂ _
      _ = _ := by rw [← pow_mul,Nat.mul_comm]
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp lt
    omega
  have up : 12 ≤ expo (19-d) + oddCount T x d := by unfold expo; omega
  rw [q,roof,div_le_div_iff₀ (by positivity) (by positivity),← pow_add,
    ← pow_add, Nat.add_sub_of_le hd.le]
  exact (by norm_num : (2:ℝ)^19 ≤ 3^12).trans
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) up)

theorem backward {x d : ℕ} (h : 1 ≤ q x d) : 1 ≤ roof d * q x d := by
  have h₃ : 3^oddCount T x d ≤ 2^d := by
    rw [q,one_le_div (by positivity)] at h
    exact_mod_cast h
  have le : (3:ℕ)^(19*oddCount T x d) ≤ 3^(12*d) := calc
    _ = (3^oddCount T x d)^19 := by rw [← pow_mul,Nat.mul_comm 19]
    _ ≤ (2^d)^19 := Nat.pow_le_pow_left h₃ _
    _ = (2^19)^d := by rw [← pow_mul, Nat.mul_comm d,pow_mul]
    _ ≤ (3^12)^d := Nat.pow_le_pow_left (by decide) _
    _ = _ := (pow_mul _ _ _).symm
  have up : oddCount T x d ≤ expo d := by
    have := (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp le
    unfold expo
    omega
  rw [roof,q,div_mul_div_comm,one_le_div (by positivity),mul_comm (2^d : ℝ)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) up) (by positivity)

theorem window_term {n t i j : ℕ} (hi : i < 19) (hj : j < 19)
    (top : q n (t + i) ≤ q n (t + j)) :
    q n (t + i) ≤ roof ((j + 19 - i) % 19) * q n (t + j) := by
  rcases lt_or_ge j i with lt | le
  · have e : q n (t + i) = q n (t + j) * q (T^[t + j] n) (i - j) := by
      rw [← q_add, show t + j + (i - j) = t + i by omega]
    rw [e, mul_le_iff_le_one_right (q_pos _ _)] at top
    rw [e, show (j + 19 - i) % 19 = 19 - (i - j) by omega, mul_comm (roof _)]
    exact mul_le_mul_of_nonneg_left (forward (by omega) top) (q_pos _ _).le
  · have e : q n (t + j) = q n (t + i) * q (T^[t + i] n) (j - i) := by
      rw [← q_add, show t + i + (j - i) = t + j by omega]
    rw [e, le_mul_iff_one_le_right (q_pos _ _)] at top
    rw [e, show (j + 19 - i) % 19 = j - i by omega, mul_left_comm,
      le_mul_iff_one_le_right (q_pos _ _)]
    exact backward top

theorem window (n t : ℕ) (B : ℝ)
    (high : ∀ i, i < 19 → q n (t + i) ≤ B) :
    262144 * (∑ i ∈ Finset.range 19, q n (t + i)) ≤ 3130233 * B := by
  obtain ⟨j, hj, top⟩ := (Finset.range 19).exists_max_image (fun i => q n (t + i)) (by simp)
  have hj' := Finset.mem_range.mp hj
  have rot : (∑ i ∈ Finset.range 19, roof ((j + 19 - i) % 19)) =
      ∑ d ∈ Finset.range 19, roof d := by
    apply Finset.sum_bij (fun i _ => (j + 19 - i) % 19)
    · intro i _; exact Finset.mem_range.mpr (Nat.mod_lt _ (by decide))
    · intro i hi l hl eq
      simp only [Finset.mem_range] at hi hl
      omega
    · intro d hd
      have := Finset.mem_range.mp hd
      exact ⟨(j + 19 - d) % 19, Finset.mem_range.mpr (Nat.mod_lt _ (by decide)), by omega⟩
    · intro _ _; rfl
  have v : (∑ d ∈ Finset.range 19, roof d) = 3130233 / 262144 := by
    norm_num [Finset.sum_range_succ, roof, expo]
  have le : (∑ i ∈ Finset.range 19, q n (t + i)) ≤
      ∑ i ∈ Finset.range 19, roof ((j + 19 - i) % 19) * q n (t + j) := by
    exact Finset.sum_le_sum (fun i hi => window_term (Finset.mem_range.mp hi) hj' (top i hi))
  rw [← Finset.sum_mul, rot, v] at le
  linarith [high j hj']

theorem blocks (n m : ℕ) (B : ℝ)
    (high : ∀ i, i < 19 * m → q n i ≤ B) :
    262144 * (∑ i ∈ Finset.range (19 * m), q n i) ≤ (3130233 * (m : ℝ)) * B := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ] at high ⊢
    rw [Finset.sum_range_add, Nat.cast_succ]
    specialize ih (fun i hi => high i (by omega))
    have last := window n (19 * m) B (fun i hi => high _ (by omega))
    linarith

theorem prefix_scaled {n p : ℕ} {B : ℝ} (pos : 0 < B) (hp : 301994 ≤ p)
    (high : ∀ i, i < p → q n i ≤ B) :
    1000 * (∑ i ∈ Finset.range p, q n i) ≤ 629 * (p : ℝ) * B := by
  let m := p / 19
  let r := p % 19
  have split : 19 * m + r = p := by unfold m r; omega
  have main := blocks n m (B) (fun i hi => high _ (by omega))
  have tail : (∑ i ∈ Finset.range r, q n (19 * m + i)) ≤ (r : ℝ) * B := calc
    _ ≤ ∑ _ ∈ Finset.range r, B := Finset.sum_le_sum (fun i hi =>
      high _ (by have := Finset.mem_range.mp hi; omega))
    _ = _ := by simp
  have b : 1000*(3130233 * m + 262144 * r) ≤ 262144 * 629 * p := by unfold m r; omega
  have br : 1000*(3130233 * (m : ℝ) + 262144 * r) ≤ 262144 * 629 * p := by exact_mod_cast b
  have sum := Finset.sum_range_add (fun i => q n i) (19 * m) r
  rw [split] at sum
  rw [sum]
  linarith [mul_le_mul_of_nonneg_right br pos.le]


theorem ratio {n k a : ℕ} (hn : 1000 ≤ n)
    (h : 2^k*n^a ≤ (3*n+1)^a) : 17*k ≤ 27*a := by
  have inner : (3*n+1)^17 ≤ 2^27*n^17 := by
    apply Nat.le_of_mul_le_mul_left (c := 1000^17) _ (by positivity)
    calc
      _ = (1000*(3*n+1))^17 := (mul_pow _ _ _).symm
      _ ≤ (3001*n)^17 := Nat.pow_le_pow_left (by omega) _
      _ = 3001^17*n^17 := mul_pow _ _ _
      _ ≤ (1000^17*2^27)*n^17 := Nat.mul_le_mul_right _ (by decide)
      _ = _ := Nat.mul_assoc _ _ _
  have hp : 2^(17*k) * (n^17)^a ≤ 2^(27*a) * (n^17)^a := calc
    _ = (2^k*n^a)^17 := by
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm 17 k, Nat.mul_comm 17 a]
    _ ≤ ((3*n+1)^a)^17 := Nat.pow_le_pow_left h _
    _ = ((3*n+1)^17)^a := by rw [← pow_mul, ← pow_mul, Nat.mul_comm a]
    _ ≤ (2^27*n^17)^a := Nat.pow_le_pow_left inner _
    _ = _ := by rw [mul_pow, pow_mul]
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (Nat.le_of_mul_le_mul_right hp (by positivity))

/-- The same argument works already for n ≥ 158k once k is long. -/
theorem quarter_aux {n k : ℕ} (hn : 158*k ≤ n) (hk : 301994 ≤ k)
    (cross : 3^oddCount T n k < 2^k) (stay : ∀ j, j ≤ k → n ≤ T^[j] n) :
    4*(T^[k] n - n) < oddCount T n k := by
  have np : 0 < n := by omega
  have kr := ratio (by omega : 1000 ≤ n) (Collatz.P.S0007 n k np stay)
  have large : 1 < q n k := by
    rw [q,lt_div_iff₀ (by positivity),one_mul]
    exact_mod_cast cross
  have nr : (0:ℝ) < n := by exact_mod_cast np
  have endpt := stay k le_rfl
  have pm : (T^[k] n : ℝ) < mass n k :=
    lt_mul_of_one_lt_right (by exact_mod_cast (np.trans_le endpt)) large
  have bp : 0 < mass n k / (n:ℝ) := div_pos (by
    exact (show (0:ℝ) < T^[k] n by exact_mod_cast np.trans_le endpt).trans pm) nr
  have high (i : ℕ) (hi : i < k) : q n i ≤ mass n k / (n:ℝ) := by
    rw [le_div_iff₀ nr, mul_comm]
    refine le_trans ?_ (norm_mono n hi.le)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast stay i hi.le) (q_pos _ _).le
  have avg := prefix_scaled bp hk high
  rw [← mul_div_assoc, le_div_iff₀ nr] at avg
  have eq := sum_identity n k
  have small : (4000*(n:ℝ)-629*k) * mass n k < 4000*(n:ℝ)*n := by
    linarith only [avg, mul_lt_mul_of_pos_right large nr, congrArg (fun x : ℝ => x*n) eq]
  have hn' : 158*(k:ℝ) ≤ n := by exact_mod_cast hn
  have kp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have step : (0:ℝ) < 4000*n-629*k := by linarith
  have ne : 4*(T^[k] n : ℝ) - 4*n < oddCount T n k := by
    by_contra! ge
    have ke : 17*(k:ℝ) ≤ 27*oddCount T n k := by exact_mod_cast kr
    have cmp : 17*(k:ℝ)+108*n ≤ 108*mass n k := by linarith only [ke,ge,pm]
    linarith only [mul_le_mul_of_nonneg_left cmp step.le,small,
      mul_le_mul_of_nonneg_right hn' kp.le,sq_nonneg (k:ℝ)]
  rw [Nat.mul_sub]
  have h : 4*T^[k] n < oddCount T n k + 4*n := by exact_mod_cast sub_lt_iff_lt_add.mp ne
  omega

theorem quarter {n k : ℕ} (hn : 2 ≤ n) (size : 2*k^2 ≤ n)
    (cross : 3^oddCount T n k < 2^k) (stay : ∀ j, j ≤ k → n ≤ T^[j] n) :
    301994 ≤ k ∧ 4*(T^[k] n - n) < oddCount T n k := by
  have hk := length size cross (Collatz.P.S0007 n k (by omega) stay)
  exact ⟨hk,quarter_aux (by nlinarith only [size,hk]) hk cross stay⟩

end Collatz.P.S0209Aux

theorem Collatz.P.S0209 : Collatz.S.S0209 := by
  intro n k hn size cross stay
  have := (Collatz.P.S0209Aux.quarter hn size cross stay).2
  omega
