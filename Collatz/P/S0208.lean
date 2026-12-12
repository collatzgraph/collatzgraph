import Collatz.S.S0208
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Sharpness of the two-inequality relaxation. We construct one-sided
approximants by alternating mediants, then allow any fixed coefficient
c with 3*c*(log 3)^2 < log 2. The odd count is a free variable. -/

namespace Collatz.P.S0208Aux

open Real

noncomputable def gap (p q : ℕ) : ℝ := p * log 2 - q * log 3

theorem nonzero {p q : ℕ} (hp : 0 < p) : gap p q ≠ 0 := by
  intro h
  have eq : (2:ℝ)^p = 3^q := by
    apply log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
    rw [log_pow,log_pow]
    exact sub_eq_zero.mp h
  have e : (2:ℕ)^p = 3^q := by exact_mod_cast eq
  have hodd : Odd ((3:ℕ)^q) := Odd.pow (by decide)
  rw [← e] at hodd
  exact (Nat.not_even_iff_odd.mpr hodd) (even_two.pow_of_ne_zero hp.ne')

theorem gap_add (p q r s j : ℕ) :
    gap (p+j*r) (q+j*s) = gap p q + j*gap r s := by
  unfold gap
  push_cast
  ring

theorem advance {x y : ℝ} (hx : 0 < x) (hy : y < 0) :
    ∃ j : ℕ, y+j*x ≤ 0 ∧ 0 < y+(j+1:ℕ)*x := by
  let j := ⌊-y/x⌋₊
  have a : (j:ℝ)*x ≤ -y := (le_div_iff₀ hx).mp (Nat.floor_le (div_nonneg (neg_nonneg.mpr hy.le) hx.le))
  have b : -y < ((j:ℝ)+1)*x := (div_lt_iff₀ hx).mp (Nat.lt_floor_add_one _)
  refine ⟨j,by linarith,?_⟩
  push_cast
  linarith

/-- Upper and lower rationals with determinant one. Extend the lower
end up to the sign change, then extend the upper end back down to
the next sign change. This also ensures the larger denominator is on
the lower side at the end of each pair of moves. -/
theorem pairs (N : ℕ) : ∃ p q r s : ℕ,
    0 < p ∧ 0 < r ∧ N < q ∧ q ≤ s ∧
    0 < gap p q ∧ gap r s < 0 ∧ p*s = r*q+1 := by
  induction N with
  | zero =>
    refine ⟨2,1,1,1,by decide,by decide,by decide,le_rfl,?_,?_,by decide⟩
    · norm_num [gap]
      linarith [Real.log_two_gt_d9,Real.log_three_lt_d9]
    · norm_num [gap]
      linarith [Real.log_two_lt_d9,Real.log_three_gt_d9]
  | succ N ih =>
    obtain ⟨p,q,r,s,hp,hr,hq,hs,hE,hF,det⟩ := ih
    obtain ⟨i,lo,hi⟩ := advance hE hF
    let P := r+(i+1)*p
    let Q := s+(i+1)*q
    let R := r+i*p
    let S := s+i*q
    have E : 0 < gap P Q := by rw [show P = r+(i+1)*p from rfl,
      show Q = s+(i+1)*q from rfl, gap_add]; exact hi
    have F : gap R S < 0 := by
      apply lt_of_le_of_ne _ (nonzero (by unfold R; omega))
      rw [show R = r+i*p from rfl,show S = s+i*q from rfl,gap_add]
      exact lo
    have D : P*S = R*Q+1 := by unfold P S R Q; nlinarith only [det]
    obtain ⟨j,u,v⟩ := advance (neg_pos.mpr F) (neg_neg_of_pos E)
    have pp : 0 < P := by unfold P; omega
    have rr : 0 < R := by unfold R; omega
    have qq : N+1 < Q := by unfold Q; rw [Nat.succ_mul]; omega
    refine ⟨P+j*R,Q+j*S,P+(j+1)*R,Q+(j+1)*S,by omega,by omega,by omega,
      by rw [Nat.succ_mul]; omega,?_,?_,?_⟩
    · apply lt_of_le_of_ne _ (nonzero (by omega)).symm
      rw [gap_add]
      linarith only [u]
    · rw [gap_add]
      linarith only [v]
    · nlinarith only [D]

theorem upper (N : ℕ) : ∃ k a : ℕ, N < a ∧ a < k ∧ 0 < gap k a ∧
    (a:ℝ)*gap k a < log 2 := by
  obtain ⟨k,a,r,s,_,_,ha,le,pos,neg,det⟩ := pairs N
  have ak : a < k := by
    by_contra! bad
    unfold gap at pos
    linarith only [pos,mul_le_mul_of_nonneg_right
      (show (k:ℝ) ≤ a by exact_mod_cast bad) (log_pos (by norm_num : (1:ℝ)<2)).le,
      mul_le_mul_of_nonneg_left (log_le_log (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ) ≤ 3))
        (Nat.cast_nonneg a)]
  refine ⟨k,a,ha,ak,pos,?_⟩
  have di : (k:ℝ)*s = (r:ℝ)*a + 1 := by exact_mod_cast det
  have id : (s:ℝ)*gap k a = log 2 + (a:ℝ)*gap r s := by
    unfold gap
    linear_combination log 2 * di
  have lt := mul_neg_of_pos_of_neg (show (0:ℝ)<a by exact_mod_cast (show 0 < a by omega)) neg
  exact (mul_le_mul_of_nonneg_right (show (a:ℝ) ≤ s by exact_mod_cast le) pos.le).trans_lt
    (by linarith only [id,lt])

/-- Arithmetic for converting the one-sided approximation into a
quadratic lower bound. The slack in c absorbs rounding n up. -/
theorem square_bound {x y c A K : ℝ} (px : 0 < x) (hx : x ≤ 1) (py : 0 < y) (pc : 0 < c)
    (big : 1 ≤ A) (pos : 0 < K*x-A*y) (tight : A*(K*x-A*y) < x)
    (slack : 3*c*(2*y*x+x^2)+4*x ≤ A^2*(x-3*c*y^2)) :
    (3*(c*K^2+1)+1)*x ≤ A^2 := by
  have le : K*x-A*y ≤ x := (le_mul_of_one_le_left pos.le big).trans tight.le
  have sq : (K*x-A*y)^2 ≤ x^2 := pow_le_pow_left₀ pos.le le 2
  have hu : (K*x)^2 ≤ (A*y)^2 + (2*y*x+x^2) := by
    linarith only [sq,mul_le_mul_of_nonneg_left tight.le py.le]
  have lx : x^2 ≤ x := by nlinarith only [mul_le_mul_of_nonneg_right hx px.le]
  apply le_of_mul_le_mul_right _ px
  linarith only [slack,mul_le_mul_of_nonneg_left hu (show 0 ≤ 3*c by positivity),lx]

/-- There is no parity claim in this step. -/
theorem feasible {n k a : ℕ} (hn : 0 < n)
    (lo : 0 < (k:ℝ)*log 2-a*log 3)
    (hi : (k:ℝ)*log 2-a*log 3 ≤ a * (1/(3*(n:ℝ)+1))) :
    3^a < 2^k ∧ 2^k * n^a ≤ (3*n+1)^a := by
  have np : (0:ℝ)<n := by exact_mod_cast hn
  have l := one_sub_inv_le_log_of_pos (by positivity : 0 < (3*(n:ℝ)+1)/(3*n))
  rw [inv_div, show 1-3*(n:ℝ)/(3*n+1) = 1/(3*n+1) by field_simp; ring,
    log_div (by positivity) (by positivity),log_mul (by norm_num) np.ne'] at l
  constructor
  · have e : (3:ℝ)^a < 2^k := by
      apply (log_lt_log_iff (by positivity) (by positivity)).mp
      rw [log_pow,log_pow]
      exact sub_pos.mp lo
    exact_mod_cast e
  · have e : (2:ℝ)^k*n^a ≤ (3*(n:ℝ)+1)^a := by
      apply (log_le_log_iff (by positivity) (by positivity)).mp
      rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow]
      linarith only [hi,mul_le_mul_of_nonneg_left l (Nat.cast_nonneg a)]
    exact_mod_cast e


/-- Every fixed c below log 2 / (3*(log 3)^2) works. -/
theorem quadratic (c : ℝ) (pc : 0 < c) (hc : 3*c*(log 3)^2 < log 2)
    (N : ℕ) : ∃ n k a : ℕ, N ≤ k ∧ c*(k:ℝ)^2 ≤ n ∧ 3^a < 2^k ∧
      2^k*n^a ≤ (3*n+1)^a := by
  let C := 3*c*(2*log 3*log 2+(log 2)^2)+4*log 2
  have delta := sub_pos.mpr hc
  obtain ⟨B,hB⟩ := exists_nat_gt (C / (log 2 - 3*c*(log 3)^2))
  obtain ⟨k,a,ha,ak,pos,tight⟩ := upper (N+B)
  have lower : B ≤ a^2 := (show B ≤ a by omega).trans (Nat.le_self_pow (by decide) _)
  have slack : C ≤ (a:ℝ)^2*(log 2-3*c*(log 3)^2) := by
    have bnd : (B:ℝ) ≤ (a:ℝ)^2 := by exact_mod_cast lower
    exact (div_le_iff₀ delta).mp (hB.le.trans bnd)
  have lx := log_pos (by norm_num : (1:ℝ) < 2)
  have ly := log_pos (by norm_num : (1:ℝ) < 3)
  have ap : (1:ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
  have cond := square_bound lx (by linarith [log_two_lt_d9]) ly pc ap pos tight slack
  let n := ⌊c*(k:ℝ)^2⌋₊+1
  have high : (n:ℝ) ≤ c*(k:ℝ)^2+1 := by
    dsimp [n]
    push_cast
    exact add_le_add_left (Nat.floor_le (by positivity)) _
  have low : c*(k:ℝ)^2 ≤ n := by
    simpa only [n,Nat.cast_add,Nat.cast_one] using (Nat.lt_floor_add_one (c*(k:ℝ)^2)).le
  refine ⟨n,k,a,by omega,low,feasible (by unfold n; omega) pos ?_⟩
  have up : (3*(n:ℝ)+1)*log 2 ≤ (a:ℝ)^2 := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ lx.le) cond
    linarith only [high]
  have scale := mul_le_mul_of_nonneg_left tight.le (show 0 ≤ 3*(n:ℝ)+1 by positivity)
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by linarith only [ap] : (0:ℝ)<a)
  unfold gap at scale
  linarith only [scale,up]

theorem numerical (N : ℕ) : ∃ n k a : ℕ,
    N ≤ k ∧ 191*k^2 ≤ 1000*n ∧ 3^a < 2^k ∧ 2^k*n^a ≤ (3*n+1)^a := by
  have c : 3*(191/1000:ℝ)*(log 3)^2 < log 2 := by
    have le : (log 3)^2 ≤ (1.099:ℝ)^2 :=
      pow_le_pow_left₀ (log_pos (by norm_num)).le (by linarith [log_three_lt_d9]) 2
    linarith only [le,log_two_gt_d9]
  obtain ⟨n,k,a,hk,hn,h⟩ := quadratic _ (by norm_num) c N
  exact ⟨n,k,a,hk,by exact_mod_cast (show 191*(k:ℝ)^2 ≤ 1000*n by linarith only [hn]),h⟩

end Collatz.P.S0208Aux

theorem Collatz.P.S0208 : Collatz.S.S0208 := by
  intro N
  obtain ⟨n,k,a,hk,hn,rest⟩ := Collatz.P.S0208Aux.numerical N
  exact ⟨n,k,a,hk,by omega,rest⟩
