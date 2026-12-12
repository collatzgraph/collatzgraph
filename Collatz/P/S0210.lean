import Collatz.S.S0210
import Collatz.P.S0211
import Collatz.P.S0209

/-! Use the actual parity word to narrow the numerical window.
Over 1054 consecutive steps, the reciprocal coefficients, normalized by
their maximum, are bounded in some order by a geometric progression.
The permutation comes from the approximation 665/1054 to log 2 / log 3.
We only use the average over a block, so there is no enumeration. -/

namespace Collatz.P.S0210Aux

open Collatz Collatz.Loop Collatz.P.S0209Aux Real

theorem slope : 0 ≤ 665 * log 3 - 1054 * log 2 ∧
    665 * log 3 - 1054 * log 2 ≤ 1 / 22000 := by
  obtain ⟨l,u,l',u'⟩ := Collatz.P.S0211Aux.logs
  constructor <;> linarith only [l,u,l',u']

theorem lq (n i : ℕ) : log (q n i) = (i:ℝ) * log 2 - oddCount T n i * log 3 := by
  rw [q, log_div (by positivity) (by positivity), log_pow, log_pow]

def index (i j : ℕ) := 665 * (j + 1054 - i) % 1054

theorem sep {n t i j : ℕ} (hi : i < 1054) (hj : j < 1054)
    (top : q n (t+i) ≤ q n (t+j)) :
    1054 * (log (q n (t+i)) - log (q n (t+j))) ≤
      1054 * (1/22000) - (index i j:ℝ) * log 3 := by
  let a := oddCount T n (t+i)
  let b := oddCount T n (t+j)
  let A := 665 * (j+1054-i) + 1054 * a
  let B := 1054 * b + 1054 * 665
  have eq : 1054 * (log (q n (t+i)) - log (q n (t+j))) =
      ((j:ℝ)-i) * (665 * log 3 - 1054 * log 2) - ((A:ℝ) - B) * log 3 := by
    rw [lq,lq]
    unfold A B a b
    push_cast [Nat.cast_sub (by omega : i ≤ j + 1054)]
    ring
  rw [eq]
  have j' : (j:ℝ) ≤ 1054 := by exact_mod_cast hj.le
  have i' : (i:ℝ) ≤ 1054 := by exact_mod_cast hi.le
  have bounds : -(1054 * (1/22000)) ≤ ((j:ℝ)-i) * (665 * log 3 - 1054 * log 2) ∧
      ((j:ℝ)-i) * (665 * log 3 - 1054 * log 2) ≤ 1054 * (1/22000) := by
    have u : (j:ℝ)-i ≤ 1054 := by linarith [Nat.cast_nonneg (α:=ℝ) i]
    have l : (-1054:ℝ) ≤ (j:ℝ)-i := by linarith [Nat.cast_nonneg (α:=ℝ) j]
    constructor <;> linarith only [mul_le_mul_of_nonneg_right u slope.1,
      mul_le_mul_of_nonneg_right l slope.1,slope.2]
  have ll : 1 ≤ log 3 := by linarith only [Collatz.P.S0211Aux.logs.2.2.1]
  have ba : B ≤ A := by
    by_contra! h
    have h' : (A:ℝ)+1 ≤ B := by exact_mod_cast h
    have ne := log_le_log (q_pos _ _) top
    linarith only [ne,eq,bounds.1,ll,mul_le_mul_of_nonneg_right h' (by linarith : 0 ≤ log 3)]
  have e : index i j + B ≤ A := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le ba
    have modA : A % 1054 = index i j := by
      unfold A index
      rw [Nat.add_mul_mod_self_left]
    have hB : B % 1054 = 0 := by
      unfold B
      rw [← Nat.mul_add, Nat.mul_mod_right]
    rw [hd, Nat.add_mod, hB, zero_add, Nat.mod_mod] at modA
    rw [← modA, hd, Nat.add_comm _ B]
    exact Nat.add_le_add_left (Nat.mod_le _ _) _
  have e' : (index i j:ℝ) + B ≤ A := by exact_mod_cast e
  linarith only [bounds.2,mul_le_mul_of_nonneg_right e' (by linarith : 0 ≤ log 3)]

theorem rotate (j : ℕ) (hj : j < 1054) (f : ℕ → ℝ) :
    (∑ i ∈ Finset.range 1054, f (index i j)) = ∑ d ∈ Finset.range 1054, f d := by
  let inv (d : ℕ) := (j + 1054 - ((485 * d) % 1054)) % 1054
  have aux (a : ℕ) : 485 * (665 * a) % 1054 = a % 1054 := by
    rw [← Nat.mul_assoc,show 485 * 665 = 1 + 1054 * 306 by decide,
      Nat.add_mul,one_mul,Nat.mul_assoc,Nat.add_mul_mod_self_left]
  have aux' (a : ℕ) : 665 * (485 * a) % 1054 = a % 1054 := by
    rw [Nat.mul_left_comm]; exact aux _
  apply Finset.sum_nbij' (fun i => index i j) inv
  · intro i _; exact Finset.mem_range.mpr (Nat.mod_lt _ (by decide))
  · intro d _; exact Finset.mem_range.mpr (Nat.mod_lt _ (by decide))
  · intro i hi
    have hi' := Finset.mem_range.mp hi
    unfold inv index
    rw [Nat.mul_mod_mod,aux]
    omega
  · intro d hd
    have hd' := Finset.mem_range.mp hd
    have r : (j + 1054 - inv d) % 1054 = (485 * d) % 1054 := by
      have t := Nat.mod_lt (485*d) (by decide : 0 < 1054)
      generalize hx : 485*d % 1054 = l at t
      unfold inv
      rw [hx]
      omega
    unfold index
    rw [← Nat.mul_mod_mod, r,Nat.mul_mod_mod,aux',Nat.mod_eq_of_lt hd']
  · intro _ _; rfl

noncomputable def z : ℝ := exp (-(log 3 / 1054))

theorem geom : (∑ i ∈ Finset.range 1054, z ^ i) * exp (1/22000) ≤ 6403/10 := by
  let S := ∑ i ∈ Finset.range 1054, z ^ i
  have zn : 0 ≤ z := (exp_pos _).le
  have sn : 0 ≤ S := Finset.sum_nonneg (fun _ _ => pow_nonneg zn _)
  have zlim : z ≤ 1 - 104124/100000000 := by
    unfold z
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    linarith only [add_one_le_exp (log 3/1054),Collatz.P.S0211Aux.logs.2.2.1]
  have znth : z ^ 1054 = 1/3 := by
    unfold z
    rw [← exp_nat_mul, show (↑(1054:ℕ):ℝ) * (-(log 3 / 1054)) = -log 3 by
      norm_num; ring, exp_neg, exp_log (by norm_num : (0:ℝ) < 3), one_div]
  have g : S * (z - 1) = 1/3 - 1 := (geom_sum_mul z 1054).trans (by rw [znth])
  have e : exp (1/22000) ≤ 22000/21999 := by
    have lo := add_one_le_exp (-(1/22000))
    rw [exp_neg, ← one_div, le_div_iff₀ (exp_pos _)] at lo
    linarith only [lo]
  change S * exp (1/22000) ≤ _
  linarith only [g,mul_le_mul_of_nonneg_left zlim sn,mul_le_mul_of_nonneg_left e sn]

theorem term_bound {n t i j : ℕ} (hi : i < 1054) (hj : j < 1054)
    (top : q n (t+i) ≤ q n (t+j)) :
    q n (t+i) ≤ z^(index i j) * exp (1/22000) * q n (t+j) := by
  unfold z
  rw [← exp_nat_mul, ← exp_add, ← div_le_iff₀ (q_pos _ _),
      ← log_le_log_iff (div_pos (q_pos _ _) (q_pos _ _)) (exp_pos _),
      log_exp, log_div (q_pos _ _).ne' (q_pos _ _).ne']
  linarith only [sep hi hj top]

theorem block (n t : ℕ) {M : ℝ} (high : ∀ i, i < 1054 → q n (t+i) ≤ M) :
    10 * (∑ i ∈ Finset.range 1054, q n (t+i)) ≤ 6403 * M := by
  obtain ⟨j,hj,top⟩ := (Finset.range 1054).exists_max_image (fun i => q n (t+i)) (by simp)
  have hj' := Finset.mem_range.mp hj
  have le : (∑ i ∈ Finset.range 1054, q n (t+i)) ≤
      ∑ i ∈ Finset.range 1054, z^(index i j) * exp (1/22000) * q n (t+j) :=
    Finset.sum_le_sum (fun i hi => term_bound (Finset.mem_range.mp hi) hj' (top i hi))
  rw [← Finset.sum_mul,← Finset.sum_mul,rotate j hj' (fun d => z^d)] at le
  linarith only [le, mul_le_mul_of_nonneg_right geom (q_pos n (t+j)).le,high j hj']

theorem long_blocks (n t m : ℕ) {M : ℝ}
    (high : ∀ i, i < 1054*m → q n (t+i) ≤ M) :
    10 * (∑ i ∈ Finset.range (1054*m), q n (t+i)) ≤ 6403 * (m:ℝ) * M := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ] at high ⊢
    rw [Finset.sum_range_add, Nat.cast_succ]
    specialize ih (fun i hi => high i (by omega))
    have last := block n (t+1054*m) (M:=M) (fun i hi => by rw [Nat.add_assoc]; exact high _ (by omega))
    simp only [Nat.add_assoc] at last
    linarith

/-- A short block decomposition of the remainder keeps the loss small. -/
theorem avg {n k : ℕ} {M : ℝ} (pos : 0 < M) (hk : 301994 ≤ k)
    (high : ∀ i, i < k → q n i ≤ M) :
    10000 * (∑ i ∈ Finset.range k, q n i) ≤ 6076 * (k : ℝ) * M := by
  let m := k / 1054
  let b := k % 1054 / 19
  let r := k % 1054 % 19
  have split : 19*b + 1054*m + r = k := by unfold m b r; omega
  have short := blocks n b M (fun i hi => high _ (by omega))
  have long := long_blocks n (19*b) m (M:=M) (fun i hi => high _ (by omega))
  have tail : (∑ i ∈ Finset.range r, q n (19*b + 1054*m + i)) ≤ (r:ℝ) * M := calc
    _ ≤ ∑ _ ∈ Finset.range r, M := Finset.sum_le_sum (fun i hi =>
      high _ (by have := Finset.mem_range.mp hi; omega))
    _ = _ := by simp
  have b0 : 10000*(3130233*b + 262144*r) + 1000*262144*6403*m ≤ 262144*6076*k := by
    have bm : b ≤ 55 := by unfold b; omega
    have rm : r ≤ 18 := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide))
    omega
  have b1 : 10000*(3130233*(b:ℝ) + 262144*r) + 1000*262144*6403*m ≤ 262144*6076*k := by
    exact_mod_cast b0
  have s := Finset.sum_range_add (q n) (19*b+1054*m) r
  rw [split,Finset.sum_range_add] at s
  rw [s]
  linarith only [short,long,tail,mul_le_mul_of_nonneg_right b1 pos.le]

/-- In particular this bounds the distance to a power of three using
the actual orbit. The linear error is valid for long prefixes. -/
theorem excess {n k : ℕ} (np : 0 < n) (hk : 301994 ≤ k)
    (cross : 3^oddCount T n k < 2^k) (stay : ∀ j, j ≤ k → n ≤ T^[j] n) :
    (40000*(n:ℝ) - 6076*k)*mass n k < 40000*(n:ℝ)*n := by
  have large : 1 < q n k := by
    rw [q,lt_div_iff₀ (by positivity),one_mul]
    exact_mod_cast cross
  have nr : (0:ℝ) < n := by exact_mod_cast np
  have bp : 0 < mass n k / (n:ℝ) := div_pos ((show (0:ℝ) < (T^[k] n) by
    exact_mod_cast np.trans_le (stay k le_rfl)).trans_le
      (le_mul_of_one_le_right (by positivity) large.le)) nr
  have high (i : ℕ) (hi : i < k) : q n i ≤ mass n k / (n:ℝ) := by
    rw [le_div_iff₀ nr, mul_comm]
    refine le_trans ?_ (norm_mono n hi.le)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast stay i hi.le) (q_pos _ _).le
  have bound := avg bp hk high
  rw [← mul_div_assoc, le_div_iff₀ nr] at bound
  linarith only [bound, mul_lt_mul_of_pos_right large nr,
    congrArg (fun x : ℝ => x*n) (sum_identity n k)]

theorem real_window (k a : ℕ)
    (lo : 0 < (k:ℝ)*log 2 - a*log 3)
    (hi : 28447896173828460 * ((k:ℝ)*log 2 - a*log 3) ≤ 6076*k) :
    17087915 ≤ k := by
  obtain ⟨l,u,l',u'⟩ := Collatz.P.S0211Aux.logs
  apply lattice_bound k a (log 2) (log 3) (1/(3*984572810981)) (by norm_num) lo
  · linarith only [hi,mul_le_mul_of_nonneg_left l (Nat.cast_nonneg k),
      mul_le_mul_of_nonneg_left u' (Nat.cast_nonneg a),Nat.cast_nonneg (α:=ℝ) k]
  · linarith only [l,u']
  · linarith only [u,l']

/-- The orbit threshold is smaller than sharpness of the free-count
relaxation allows. No assumption that the endpoint returns is used. -/
theorem actual {n k : ℕ} (hn : 711200000000 ≤ n)
    (cross : 3^oddCount T n k < 2^k) (stay : ∀ j, j ≤ k → n ≤ T^[j] n) :
    17087915 ≤ k := by
  by_cases hk : 17087915 ≤ k
  · exact hk
  have len : 301994 ≤ k := by
    by_contra! h
    exact h.not_ge (Collatz.P.S0209Aux.length
      (by nlinarith only [hn,h] : 2*k^2 ≤ n) cross (Collatz.P.S0007 n k (by omega) stay))
  have small := excess (by omega) len cross stay
  have large : 1 < q n k := by
    rw [q,lt_div_iff₀ (by positivity),one_mul]
    exact_mod_cast cross
  have nr : (711200000000:ℝ) ≤ n := by exact_mod_cast hn
  have kr : (k:ℝ) ≤ 17087915 := by exact_mod_cast (by omega : k ≤ 17087915)
  have pos : (28447896173828460:ℝ) ≤ 40000*n - 6076*k := by linarith only [nr,kr]
  have ge : (n:ℝ)*q n k ≤ mass n k :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast stay k le_rfl) (q_pos _ _).le
  have up : (40000*(n:ℝ) - 6076*k)*q n k < 40000*(n:ℝ) := by
    apply lt_of_mul_lt_mul_right _ (Nat.cast_nonneg n)
    linarith only [small,mul_le_mul_of_nonneg_left ge (by linarith : 0 ≤ 40000*(n:ℝ)-6076*k)]
  apply real_window k (oddCount T n k)
  · rw [← lq]
    exact log_pos large
  · rw [← lq]
    linarith only [up,log_le_sub_one_of_pos (q_pos n k),
      mul_le_mul_of_nonneg_right pos (sub_nonneg.mpr large.le)]

end Collatz.P.S0210Aux

theorem Collatz.P.S0210 : Collatz.S.S0210 := by
  intro n k hn cross stay
  exact Collatz.P.S0210Aux.actual (by omega : 711200000000 ≤ n) cross stay
