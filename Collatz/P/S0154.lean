import Collatz.S.S0154
import Collatz.Known.Sol.T006
import Mathlib.NumberTheory.DiophantineApproximation.Basic

namespace Collatz.P.S0154Aux
open Collatz.Loop Finset

/-!
# Long finite coefficient stopping times

Start at n = 2^(64L) v - 1 with 1 ≤ v < 2^(8L). The first 64L steps
are odd. In the tail, cut at records of 8 times the odd count minus
5 times elapsed time. All suffixes at such a cut contract, so the
input to the next window is a rounded linear function of v plus a
small integer. We can exclude atypical parity counts simultaneously
for every possible cut, count and offset. The first crossing is
strictly after 216L and no later than 287L. At least one quarter of
the v in the sampling range satisfy these estimates and v ≥ 2^(8L-2).

A bounded ratio between available scales gives a polynomial lower
count for every sufficiently large cutoff (theorem polynomial).

The Diophantine input is proved below. The idea is related to the
two-dimensional p-adic subspace theorem (Schlickewei, 1977), using
X, X-Y at infinity and X, Y at 2 and 3. We only need arbitrarily
large good scales. Predetermining a finite family of scales in fixed
ratios permits a direct auxiliary-polynomial argument, with the
nonvanishing step supplied by separation in coordinate slices.
-/

/-! ## A finite auxiliary polynomial

Choose separated scales with a common base parameter. Degrees run in the
opposite direction. Each coordinate contributes the same amount to the
scale-weighted degree. A second-moment estimate leaves room to impose
three families of linear conditions on the coefficients.
-/

section Box
variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Grid (d : ι → ℕ) := ∀ i, Fin (d i+1)

def dot (w f : ι → ℕ) : ℕ := ∑ i, w i * f i

def vec {d : ι → ℕ} (e : Grid d) : ι → ℕ := fun i => e i

def bias {d : ι → ℕ} (w : ι → ℕ) (i : ι) (e : Grid d) : ℤ :=
  (w i:ℤ) * (2 * ((e i).val:ℤ) - (d i:ℤ))

omit [DecidableEq ι] in
lemma bias_sum {d : ι → ℕ} (w : ι → ℕ) (e : Grid d) :
    (∑ i, bias w i e) = 2 * (dot w (vec e):ℤ) - (dot w d : ℤ) := by
  unfold bias dot vec
  simp only [Nat.cast_sum,Nat.cast_mul,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intros
  ring

private lemma mixed {d : ι → ℕ} (w : ι → ℕ) {i j : ι} (h : i ≠ j) :
    (∑ e : Grid d, bias w i e * bias w j e) = 0 := by
  let rev : Equiv.Perm (Grid d) := Equiv.piCongrRight
    (fun k => if k = i then Fin.revPerm else Equiv.refl _)
  have H (e : Grid d) : bias w i (rev e) * bias w j (rev e) =
      -(bias w i e * bias w j e) := by
    have a : rev e i = (e i).rev := by simp [rev]
    have b : rev e j = e j := by simp [rev,h.symm]
    have r : ((rev e i).val:ℤ) = d i - ((e i).val:ℤ) := by
      rw [a,Fin.val_rev]
      have := (e i).isLt
      omega
    unfold bias
    rw [r,b]
    ring
  have a := Equiv.sum_comp rev (fun e => bias w i e * bias w j e)
  simp only [H, sum_neg_distrib] at a
  omega

def exceptional (d w : ι → ℕ) (D : ℕ) : Finset (Grid d) :=
  univ.filter fun e => Fintype.card ι * (D:ℤ) < |∑ i, bias w i e|

lemma few (d w : ι → ℕ) (D : ℕ) (hD : 0 < D)
    (hn : 8000000 ≤ Fintype.card ι)
    (hw : ∀ i, w i * d i ≤ 1500*D) :
    3 * (exceptional d w D).card < Fintype.card (Grid d) := by
  let n := Fintype.card ι
  let N := Fintype.card (Grid d)
  have npos : (8000000:ℤ) ≤ n := by exact_mod_cast hn
  have Npos : 0 < N := Fintype.card_pos
  have l : ((exceptional d w D).card:ℤ) * ((n:ℤ)*D)^2 ≤
      ∑ e : Grid d, (∑ i, bias w i e)^2 := by
    calc
      _ = ∑ _e ∈ exceptional d w D, ((n:ℤ)*D)^2 := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ e ∈ exceptional d w D, (∑ i, bias w i e)^2 := by
        apply sum_le_sum
        intro e he
        rw [← sq_abs (∑ i, bias w i e)]
        exact pow_le_pow_left₀ (by positivity) (mem_filter.mp he).2.le _
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)
  have a (e : Grid d) (i : ι) : (bias w i e)^2 ≤ ((1500:ℤ)*D)^2 := by
    have hi : (e i).val ≤ d i := Nat.le_of_lt_succ (e i).isLt
    have u : (w i:ℤ) * (e i).val ≤ (w i:ℤ) * d i := by exact_mod_cast Nat.mul_le_mul_left (w i) hi
    have v : (w i:ℤ) * d i ≤ 1500*(D:ℤ) := by exact_mod_cast hw i
    have b : |bias w i e| ≤ (1500:ℤ)*D := by
      unfold bias
      rw [abs_le]
      have : (0:ℤ) ≤ (w i:ℤ) * (e i).val := by positivity
      constructor <;> linarith
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) b _
  have diag (i : ι) : (∑ e : Grid d, bias w i e * ∑ j, bias w j e) =
      ∑ e : Grid d, (bias w i e)^2 := by
    simp_rw [mul_sum]
    rw [sum_comm, sum_eq_single i]
    · simp [sq]
    · intro j _ h
      exact mixed w h.symm
    · simp
  have u : (∑ e : Grid d, (∑ i, bias w i e)^2) ≤
      (n:ℤ) * ((N:ℤ) * ((1500:ℤ)*D)^2) := by
    simp_rw [sq (∑ _i, _), sum_mul]
    rw [sum_comm]
    calc
      _ = ∑ i, ∑ e : Grid d, (bias w i e)^2 := sum_congr rfl fun i _ => diag i
      _ ≤ ∑ _i : ι, ∑ _e : Grid d, ((1500:ℤ)*D)^2 :=
        sum_le_sum (fun i _ => sum_le_sum (fun e _ => a e i))
      _ = _ := by simp [sum_const,n,N]
  have h := l.trans u
  have b : 3 * ((exceptional d w D).card:ℤ) < N := by
    have np : (0:ℤ) < n := by omega
    apply lt_of_mul_lt_mul_right _ (show (0:ℤ) ≤ n*(D:ℤ)^2 by positivity)
    apply lt_of_mul_lt_mul_right _ np.le
    have goal := mul_lt_mul_of_pos_right
      (show (6750000:ℤ) < n by omega)
      (by positivity : (0:ℤ) < (N:ℤ)*n*(D:ℤ)^2)
    linarith only [goal,h]
  exact_mod_cast b

def chooseRow {d : ι → ℕ} (f : ι → ℕ) (e : Grid d) : ℤ :=
  ∏ i, ((e i).val.choose (f i):ℤ)

def moment {d : ι → ℕ} (c : Grid d → ℤ) (f : ι → ℕ) : ℤ :=
  ∑ e, c e * chooseRow f e

def AuxForm {d : ι → ℕ} (c : Grid d → ℤ) (a b r : ι → ℕ) (D : ℕ) : Prop :=
  c ≠ 0 ∧ (∀ e, c e ≠ 0 → 2 * dot a (vec e) ≤ dot a d + Fintype.card ι * D ∧
    dot b d ≤ 2 * dot b (vec e) + Fintype.card ι * D) ∧
    ∀ f, 2 * dot r f + Fintype.card ι * D < dot r d → moment c f = 0

lemma form_exists (d a b r : ι → ℕ) (D : ℕ) (hD : 0 < D)
    (hn : 8000000 ≤ Fintype.card ι) (ha : ∀ i, a i * d i ≤ 1500*D)
    (hb : ∀ i, b i * d i ≤ 1500*D) (hr : ∀ i, r i * d i ≤ 1500*D) :
    ∃ c : Grid d → ℤ, AuxForm c a b r D := by
  classical
  let A := exceptional d a D ∪ exceptional d b D
  let R := exceptional d r D
  let M : Matrix (↥A ⊕ ↥R) (Grid d) ℤ :=
    Matrix.of (fun i e => Sum.elim (fun j : ↥A => if j.val = e then (1:ℤ) else 0)
      (fun j : ↥R => chooseRow (vec j.val) e) i)
  have small : Fintype.card (↥A ⊕ ↥R) < Fintype.card (Grid d) := by
    rw [Fintype.card_sum,Fintype.card_coe,Fintype.card_coe]
    have u := card_union_le (exceptional d a D) (exceptional d b D)
    unfold A R
    have h₁ := few d a D hD hn ha
    have h₂ := few d b D hD hn hb
    have h₃ := few d r D hD hn hr
    omega
  have non : ¬ Function.Injective M.mulVecLin := by
    intro h
    have hh := LinearMap.finrank_le_finrank_of_injective h
    rw [Module.finrank_pi,Module.finrank_pi] at hh
    omega
  unfold Function.Injective at non
  push Not at non
  obtain ⟨x,y,he,hne⟩ := non
  let c := x-y
  have hc : M.mulVecLin c = 0 := by rw [show c = x-y from rfl, map_sub, he, sub_self]
  have zero (j : ↥A) : c j.val = 0 := by
    have h := congrFun hc (Sum.inl j)
    simpa [M,Matrix.mulVec, dotProduct,ite_mul] using h
  refine ⟨c,sub_ne_zero.mpr hne,?_,?_⟩
  · intro e he'
    have h : e ∉ A := fun h => he' (zero ⟨e,h⟩)
    simp only [A,mem_union,exceptional,mem_filter,mem_univ,true_and,bias_sum] at h
    have h₁ := abs_le.mp (not_lt.mp (not_or.mp h).1)
    have h₂ := abs_le.mp (not_lt.mp (not_or.mp h).2)
    omega
  · intro f hf
    by_cases h : ∀ i, f i ≤ d i
    · let j : Grid d := fun i => ⟨f i,Nat.lt_succ_of_le (h i)⟩
      have hj : j ∈ R := by
        apply mem_filter.mpr
        refine ⟨mem_univ _,?_⟩
        rw [bias_sum,show vec j = f from rfl]
        exact lt_abs.mpr (Or.inr (by omega))
      have k := congrFun hc (Sum.inr (⟨j,hj⟩ : ↥R))
      change (∑ e, chooseRow f e * c e) = 0 at k
      simpa only [moment,mul_comm] using k
    · push Not at h
      obtain ⟨i,hi⟩ := h
      apply sum_eq_zero
      intro e _
      apply mul_eq_zero_of_right
      apply prod_eq_zero (mem_univ i)
      have : (e i).val < f i := lt_of_le_of_lt (Nat.le_of_lt_succ (e i).isLt) hi
      simp [Nat.choose_eq_zero_of_lt this]

private lemma choose_shift (x k : ℕ) :
    (x:ℤ) * x.choose k = (k:ℤ) * x.choose k + ((k:ℤ)+1) * x.choose (k+1) := by
  have e := Nat.add_one_mul_choose_eq x k
  rw [Nat.choose_succ_succ'] at e
  have h := congrArg (Nat.cast : ℕ → ℤ) e
  push_cast at h
  linarith

def incr (f : ι → ℕ) (i : ι) (j : ι) := f j + if i = j then 1 else 0

lemma dot_incr (w f : ι → ℕ) (i : ι) :
    dot w (incr f i) = dot w f + w i := by
  simp [dot,incr,mul_add,sum_add_distrib]

lemma row_incr {d : ι → ℕ} (e : Grid d) (f : ι → ℕ) (i : ι) :
    ((e i).val:ℤ) * chooseRow f e =
      (f i:ℤ) * chooseRow f e + ((f i:ℤ)+1) * chooseRow (incr f i) e := by
  unfold chooseRow
  rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _
    (fun j => ((e j).val.choose (incr f i j):ℤ)) (mem_univ i)]
  have h : (∏ j ∈ univ.erase i, ((e j).val.choose (incr f i j):ℤ)) =
      ∏ j ∈ univ.erase i, ((e j).val.choose (f j):ℤ) := by
    apply prod_congr rfl
    intro j hj
    simp [incr,(mem_erase.mp hj).1.symm]
  rw [h,show incr f i i = f i + 1 by simp [incr]]
  linear_combination (∏ j ∈ univ.erase i, ((e j).val.choose (f j):ℤ)) * choose_shift (e i).val (f i)

def weight {d : ι → ℕ} (S : Finset (ι × ℕ)) (e : Grid d) : ℤ :=
  ∏ j ∈ S, ((e j.1).val - (j.2:ℤ))

def cost (r : ι → ℕ) (S : Finset (ι × ℕ)) : ℕ :=
  ∑ j ∈ S, r j.1

lemma preserve {d : ι → ℕ} {c : Grid d → ℤ} {a b r : ι → ℕ} {D : ℕ}
    (h : AuxForm c a b r D) (S : Finset (ι × ℕ)) (f : ι → ℕ)
    (hf : 2 * (dot r f + cost r S) + Fintype.card ι * D < dot r d) :
    moment (fun e => c e * weight S e) f = 0 := by
  induction S using Finset.induction_on generalizing f with
  | empty =>
    simp [cost] at hf
    simpa [weight] using h.2.2 f hf
  | @insert x S hx ih =>
    rcases x with ⟨i,k⟩
    rw [show cost r (insert (i,k) S) = r i + cost r S by simp [cost,hx]] at hf
    have l := ih f (by omega)
    have u := ih (incr f i) (by rw [dot_incr]; omega)
    unfold moment at *
    rw [← show ((f i:ℤ)-k) * (∑ e, c e * weight S e * chooseRow f e) +
      ((f i:ℤ)+1) * (∑ e, c e * weight S e * chooseRow (incr f i) e) = 0 by simp [l,u]]
    rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    have eq : weight (insert (i,k) S) e =
        ((e i).val - (k:ℤ)) * weight S e := by simp [weight,hx]
    simp only [eq]
    linear_combination (c e * weight S e) * row_incr e f i

/-- The homogeneous monomials evaluated at (X,U), with U = X-Y. -/
def mon {d : ι → ℕ} (X U : ι → ℤ) (e : Grid d) : ℤ :=
  ∏ i, U i ^ (e i).val * X i ^ (d i - (e i).val)

def value {d : ι → ℕ} (c : Grid d → ℤ) (X U : ι → ℤ) :=
  ∑ e, c e * mon X U e

lemma expand_one (X Y : ℤ) (d e : ℕ) (he : e ≤ d) :
    (X-Y)^e * X^(d-e) = ∑ f : Fin (d+1),
      (e.choose f.val:ℤ) * ((-Y)^f.val * X^(d-f.val)) := by
  rw [Fin.sum_univ_eq_sum_range
    (fun f => (e.choose f:ℤ) * ((-Y)^f * X^(d-f))) d.succ]
  rw [sub_eq_neg_add, add_pow, sum_mul]
  apply Eq.trans _ (sum_subset (range_mono (Nat.succ_le_succ he)) (by
    intro i _ hi
    have a : e < i := by rw [mem_range] at hi; omega
    simp [Nat.choose_eq_zero_of_lt a]))
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  rw [show d-i = (e-i)+(d-e) by omega,pow_add]
  ring

lemma translate {d : ι → ℕ} (c : Grid d → ℤ) (X Y : ι → ℤ) :
    value c X (fun i => X i-Y i) =
      ∑ f : Grid d, moment c (vec f) * mon X (fun i => -Y i) f := by
  have h (e : Grid d) : mon X (fun i => X i-Y i) e =
      ∑ f : Grid d, chooseRow (vec f) e * mon X (fun i => -Y i) f := by
    unfold mon chooseRow vec
    simp_rw [← prod_mul_distrib]
    rw [← Fintype.prod_sum (κ:=fun i => Fin (d i+1)) (fun i j =>
      ((e i).val.choose j.val:ℤ) * ((-Y i)^j.val * X i^(d i-j.val)))]
    exact prod_congr rfl (fun i _ =>
      expand_one (X i) (Y i) (d i) (e i).val (Nat.le_of_lt_succ (e i).isLt))
  unfold value
  simp_rw [h,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro f _
  simp [moment,sum_mul,mul_assoc]

omit [DecidableEq ι] in
lemma mon_size {d : ι → ℕ} {X U : ι → ℤ} (e : Grid d) :
    (mon X U e).natAbs =
    ∏ i, (U i).natAbs ^ (e i).val * (X i).natAbs ^ (d i - (e i).val) := by
  simp [mon,Int.natAbs_prod,Int.natAbs_mul,Int.natAbs_pow]

omit [DecidableEq ι] in
lemma dot_sub (w d : ι → ℕ) (e : Grid d) :
    dot w (fun i => d i - (e i).val) + dot w (vec e) = dot w d := by
  unfold dot vec
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  exact (mul_add _ _ _).symm.trans (by rw [Nat.sub_add_cancel (Nat.le_of_lt_succ (e i).isLt)])

omit [DecidableEq ι] in
lemma pow_prod_le {g w : ι → ℕ} {A : ℕ} (h : ∀ i, g i ≤ 2^(A*w i)) (f : ι → ℕ) :
    ∏ i, g i ^ f i ≤ 2^(A * dot w f) := by
  unfold dot
  rw [mul_sum,← prod_pow_eq_pow_sum]
  apply prod_le_prod
  intro i _
  rw [← mul_assoc,pow_mul]
  exact Nat.pow_le_pow_left (h i) _

omit [DecidableEq ι] in
lemma pow_le_prod {g w : ι → ℕ} {A : ℕ} (h : ∀ i, 2^(A*w i) ≤ g i) (f : ι → ℕ) :
    2^(A * dot w f) ≤ ∏ i, g i ^ f i := by
  unfold dot
  rw [mul_sum,← prod_pow_eq_pow_sum]
  apply prod_le_prod
  intro i _
  rw [← mul_assoc,pow_mul]
  exact Nat.pow_le_pow_left (h i) _

omit [DecidableEq ι] in
lemma pow_prod_dvd {g w : ι → ℕ} {p : ℕ} (h : ∀ i, p^(w i) ∣ g i) (f : ι → ℕ) :
    p^(dot w f) ∣ ∏ i, g i ^ f i := by
  unfold dot
  rw [← prod_pow_eq_pow_sum]
  apply prod_dvd_prod_of_dvd
  intro i _
  rw [pow_mul]
  exact pow_dvd_pow_of_dvd (h i) _

def slots (d : ι → ℕ) : Finset (ι × ℕ) :=
  univ.biUnion (fun i => (range (d i+1)).image (Prod.mk i))

def mass {d : ι → ℕ} (c : Grid d → ℤ) (S : Finset (ι × ℕ)) : ℕ :=
  ∑ e, (c e * weight S e).natAbs

/-- All coefficient choices can be made before fixing the common
base parameter. Only finitely many rounded logarithms occur. -/
lemma uniform_form (d : ι → ℕ) (hd : ∀ i, 0 < d i) (D : ℕ) (hD : 0 < D)
    (hn : 8000000 ≤ Fintype.card ι) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ a b r : ι → ℕ,
      (∀ i, a i * d i ≤ 1500*D) → (∀ i, b i * d i ≤ 1500*D) →
      (∀ i, r i * d i ≤ 1500*D) →
      ∃ c : Grid d → ℤ, AuxForm c a b r D ∧
        ∀ S ⊆ slots d, mass c S < 2^A := by
  classical
  let U := Fintype.piFinset (fun _i : ι => range (1500*D+1))
  let I := U ×ˢ U ×ˢ U
  let P : (ι → ℕ) → Prop := fun a => ∀ i, a i * d i ≤ 1500*D
  have mem {a} (ha : P a) : a ∈ U := by
    apply Fintype.mem_piFinset.mpr
    intro i
    exact mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_mul_of_pos_right _ (hd i)).trans (ha i)))
  have ex (z : (ι → ℕ) × (ι → ℕ) × (ι → ℕ)) : ∃ c : Grid d → ℤ,
      P z.1 → P z.2.1 → P z.2.2 → AuxForm c z.1 z.2.1 z.2.2 D := by
    by_cases h : P z.1 ∧ P z.2.1 ∧ P z.2.2
    · obtain ⟨c,hc⟩ := form_exists d z.1 z.2.1 z.2.2 D hD hn h.1 h.2.1 h.2.2
      exact ⟨c,fun _ _ _ => hc⟩
    · exact ⟨0,fun a b r => (h ⟨a,b,r⟩).elim⟩
  choose C hC using ex
  let K := ∑ z ∈ I, ∑ S ∈ (slots d).powerset, mass (C z) S
  refine ⟨K+2,by omega,?_⟩
  intro a b r ha hb hr
  refine ⟨C (a,b,r),hC (a,b,r) ha hb hr,?_⟩
  intro S hS
  have m : (a,b,r) ∈ I := mem_product.mpr ⟨mem ha,mem_product.mpr ⟨mem hb,mem hr⟩⟩
  have H : mass (C (a,b,r)) S ≤ K := by
    apply le_trans _ (single_le_sum (f:=fun z => ∑ s ∈ (slots d).powerset, mass (C z) s)
      (fun z _ => Nat.zero_le _) m)
    exact single_le_sum (f:=mass (C (a,b,r))) (fun i _ => Nat.zero_le _) (mem_powerset.mpr hS)
  exact (show mass (C (a,b,r)) S ≤ K+2 by omega).trans_lt Nat.lt_two_pow_self

/-- In a single coordinate slice, two distinct monomials differ by more
than the threshold. This does not require generic logarithms. -/
private lemma slice1 {x u i j D F : ℕ} (hF : 0 < F) (hu : 0 < u) (hx : 0 < x)
    (sep : F*u < x) (hij : i < j) (hj : j ≤ D) :
    F * (u^j * x^(D-j)) < u^i * x^(D-i) := by
  have ux : u ≤ x := (Nat.le_mul_of_pos_left _ hF).trans sep.le
  let k := j-i-1
  have a : F * u^(k+1) < x^(k+1) := by
    rw [pow_succ',pow_succ',← mul_assoc]
    exact (Nat.mul_lt_mul_of_pos_right sep (by positivity : 0 < u^k)).trans_le
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ux k))
  calc
    _ = (u^i * x^(D-j)) * (F * u^(k+1)) := by
      rw [show j = i+(k+1) by unfold k; omega, pow_add]
      ring
    _ < _ := Nat.mul_lt_mul_of_pos_left a (by positivity)
    _ = _ := by rw [mul_assoc,← pow_add,show D-j+(k+1) = D-i by unfold k; omega]

lemma slice {d : ι → ℕ} {X U : ι → ℤ} {F : ℕ} (hF : 0 < F)
    (hu : ∀ i, 0 < (U i).natAbs) (sep : ∀ i, F*(U i).natAbs < (X i).natAbs)
    (e f : Grid d) (i : ι) (he : ∀ j, j ≠ i → e j = f j) (hlt : e i < f i) :
    F * (mon X U f).natAbs < (mon X U e).natAbs := by
  have hx (j : ι) : 0 < (X j).natAbs := lt_of_le_of_lt (Nat.zero_le _) (sep j)
  let m := fun (a : Grid d) j =>
    (U j).natAbs^(a j).val * (X j).natAbs^(d j-(a j).val)
  rw [mon_size,mon_size]
  change F * ∏ j, m f j < ∏ j, m e j
  have eq : (∏ j ∈ univ.erase i, m e j) = ∏ j ∈ univ.erase i, m f j :=
    prod_congr rfl (fun j hj => by unfold m; rw [he j (mem_erase.mp hj).1])
  rw [← mul_prod_erase _ (m f) (mem_univ i), ← mul_prod_erase _ (m e) (mem_univ i),
    eq, ← mul_assoc]
  apply Nat.mul_lt_mul_of_pos_right
  · exact slice1 hF (hu i) (hx i) (sep i) hlt (Nat.le_of_lt_succ (f i).isLt)
  · apply prod_pos
    intro j _
    exact Nat.mul_pos (pow_pos (hu j) _) (pow_pos (hx j) _)

/-! ## A low cost operator isolating a leading monomial

Among all terms within a factor F of the largest, classify competitors
by the last coordinate that differs. Given the earlier coordinates, at
most one exponent in that coordinate is possible, by the slice lemma.
Thus a product of a few linear factors in the exponents kills all
competitors. No assumption of rational independence is made.
-/

variable [LinearOrder ι]

abbrev Earlier (d : ι → ℕ) (i : ι) :=
  ∀ j : {j // j < i}, Fin (d j.val + 1)

lemma isolate {d r : ι → ℕ} {D F : ℕ}
    (cheap : ∀ i, 2 * (Fintype.card (Earlier d i) * r i) ≤ D)
    (M : Grid d → ℕ) (B : Finset (Grid d)) (x : Grid d)
    (top : ∀ e ∈ B, M e ≤ M x)
    (sep : ∀ e f : Grid d, ∀ i, (∀ j, j ≠ i → e j = f j) →
      e i < f i → F * M f < M e) :
    ∃ S ⊆ slots d, 2 * cost r S ≤ Fintype.card ι * D ∧ weight S x ≠ 0 ∧
      ∀ e ∈ B, e ≠ x → weight S e = 0 ∨ F*M e < M x := by
  classical
  let V := fun i => B.filter (fun e =>
    M x ≤ F * M e ∧ e i ≠ x i ∧ ∀ j, i < j → e j = x j)
  let T := fun i => (V i).image (fun e => (i,(e i).val))
  let S := univ.biUnion T
  have small (i) : (V i).card ≤ Fintype.card (Earlier d i) := by
    rw [← card_univ]
    apply card_le_card_of_injOn (fun (e : Grid d) (j : {j // j < i}) => e j.val)
    · exact fun _ _ => mem_univ _
    · intro e he f hf eq
      obtain ⟨be,me,_,ee⟩ := mem_filter.mp he
      obtain ⟨bf,mf,_,ef⟩ := mem_filter.mp hf
      have same (j) (h : j ≠ i) : e j = f j := by
        rcases lt_or_gt_of_ne h with h|h
        · exact congrFun eq ⟨j,h⟩
        · rw [ee j h,ef j h]
      funext j
      by_cases h : j = i
      · subst j
        rcases lt_trichotomy (e i) (f i) with l|l|l
        · exact ((sep e f i same l).not_ge ((top e be).trans mf)).elim
        · rw [l]
        · exact ((sep f e i (fun j h => (same j h).symm) l).not_ge ((top f bf).trans me)).elim
      · rw [same j h]
  refine ⟨S,?_,?_,?_,?_⟩
  · intro p hp
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
    obtain ⟨e,_,rfl⟩ := mem_image.mp hi
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr
      ⟨(e i).val,mem_range.mpr (e i).isLt,rfl⟩⟩
  · have dis : (↑(univ : Finset ι) : Set ι).PairwiseDisjoint T := by
      intro i _ j _ h
      apply Finset.disjoint_left.mpr
      intro x hx hy
      obtain ⟨e,_,rfl⟩ := mem_image.mp hx
      obtain ⟨f,_,he⟩ := mem_image.mp hy
      exact h (congrArg Prod.fst he).symm
    unfold cost S
    rw [sum_biUnion dis,mul_sum]
    calc
      _ ≤ ∑ _i : ι, D := by
        apply sum_le_sum
        intro i _
        have card : (T i).card ≤ Fintype.card (Earlier d i) := card_image_le.trans (small i)
        have e : (∑ j ∈ T i, r j.1) = (T i).card * r i := by
          calc
            _ = ∑ _j ∈ T i, r i := by
              apply sum_congr rfl
              intro k hk
              obtain ⟨e,_,rfl⟩ := mem_image.mp hk
              rfl
            _ = _ := by simp
        rw [e]
        exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ card)).trans (cheap i)
      _ = _ := by simp
  · apply prod_ne_zero_iff.mpr
    intro p hp
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
    obtain ⟨e,he,rfl⟩ := mem_image.mp hi
    have h := (mem_filter.mp he).2.2.1
    exact sub_ne_zero.mpr (by simpa using (Fin.val_ne_of_ne h.symm))
  · intro e he h
    by_cases h' : F*M e < M x
    · exact Or.inr h'
    left
    let J := univ.filter (fun i => e i ≠ x i)
    have ne : J.Nonempty := by
      obtain ⟨i,hi⟩ := Function.ne_iff.mp h
      exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    let i := J.max' ne
    have hi : i ∈ J := max'_mem _ _
    have vi : e ∈ V i := by
      refine mem_filter.mpr ⟨he,not_lt.mp h',(mem_filter.mp hi).2,?_⟩
      intro j hj
      by_contra diff
      exact hj.not_ge (le_max' J j (mem_filter.mpr ⟨mem_univ _,diff⟩))
    have m : (i,(e i).val) ∈ S :=
      mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr ⟨e,vi,rfl⟩⟩
    exact prod_eq_zero m (by simp)

def act {d : ι → ℕ} (c : Grid d → ℤ) (S : Finset (ι × ℕ)) (e : Grid d) :=
  c e * weight S e

/-- The isolated term cannot be cancelled by the rest. -/
lemma nonzero_value {d r : ι → ℕ} {D F : ℕ} (hF : 0 < F)
    (cheap : ∀ i, 2 * (Fintype.card (Earlier d i) * r i) ≤ D)
    {X U : ι → ℤ} (hu : ∀ i, 0 < (U i).natAbs)
    (sep : ∀ i, F*(U i).natAbs < (X i).natAbs)
    {c : Grid d → ℤ} (hc : c ≠ 0) (hm : ∀ S ⊆ slots d, mass c S < F) :
    ∃ S ⊆ slots d, 2 * cost r S ≤ Fintype.card ι * D ∧ value (act c S) X U ≠ 0 := by
  classical
  let B := univ.filter (fun e => c e ≠ 0)
  have ne : B.Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hc
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  let M := fun e : Grid d => (mon X U e).natAbs
  obtain ⟨x,hx,top⟩ := B.exists_max_image M ne
  obtain ⟨S,hS,costS,lead,rest⟩ := isolate cheap M B x top (slice hF hu sep)
  refine ⟨S,hS,costS,?_⟩
  have pos : 0 < M x := by
    unfold M
    rw [mon_size]
    apply prod_pos
    intro i _
    exact Nat.mul_pos (pow_pos (hu i) _)
      (pow_pos (lt_of_le_of_lt (Nat.zero_le _) (sep i)) _)
  have a : 0 < (act c S x).natAbs :=
    Int.natAbs_pos.mpr (mul_ne_zero (mem_filter.mp hx).2 lead)
  let G := fun e => act c S e * mon X U e
  let V := univ.erase x
  have upper : F * (∑ e ∈ V, G e).natAbs < F * M x := by
    calc
      _ ≤ F * ∑ e ∈ V, (G e).natAbs := Nat.mul_le_mul_left _ (Int.natAbs_sum_le _ _)
      _ ≤ ∑ e ∈ V, (act c S e).natAbs * M x := by
        rw [mul_sum]
        apply sum_le_sum
        intro e he
        unfold G
        rw [Int.natAbs_mul,mul_left_comm]
        by_cases be : c e = 0
        · simp [act,be]
        rcases rest e (mem_filter.mpr ⟨mem_univ _,be⟩) (mem_erase.mp he).1 with h|h
        · simp [act,h]
        · exact Nat.mul_le_mul_left _ h.le
      _ ≤ ∑ e, (act c S e).natAbs * M x :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; omega)
      _ < _ := by
        rw [← sum_mul]
        exact Nat.mul_lt_mul_of_pos_right (hm S hS) pos
  intro zero
  have eq : (∑ e ∈ V, G e) = -G x := by
    apply eq_neg_of_add_eq_zero_left
    unfold V
    rw [sum_erase_add _ _ (mem_univ x)]
    exact zero
  rw [eq,Int.natAbs_neg] at upper
  have h := Nat.lt_of_mul_lt_mul_left upper
  unfold G at h
  rw [Int.natAbs_mul] at h
  exact h.not_ge (Nat.le_mul_of_pos_left _ a)

omit [LinearOrder ι] in
lemma upper_value {d : ι → ℕ} (S : Finset (ι × ℕ)) (c : Grid d → ℤ)
    (X U : ι → ℤ) (B : ℕ) (h : ∀ e, c e ≠ 0 → (mon X U e).natAbs ≤ B) :
    (value (act c S) X U).natAbs ≤ mass c S * B := by
  unfold value mass
  apply (Int.natAbs_sum_le _ _).trans
  rw [sum_mul]
  apply sum_le_sum
  intro e _
  rw [Int.natAbs_mul]
  by_cases he : c e = 0
  · simp [act,he]
  · exact Nat.mul_le_mul_left _ (h e he)

end Box

/-! ## The three estimates on the same integer

A resonance would be an approximation with small denominator and error
at most one unit after multiplication by the number of samples. We need
only arbitrarily large scales with no resonance. -/

def Resonance (L : ℕ) : Prop :=
  ∃ m t p q z : ℕ, m ≤ 704*L ∧ 2^t ≤ 3^m ∧ 0 < q ∧ q ≤ 2^L ∧
    3^m*q ≠ 2^t*p ∧ 3^m*q ≤ 2^t*p+z ∧ 2^t*p ≤ 3^m*q+z ∧ 2^(8*L)*z ≤ 2^t

/-- Logarithmic weights in units of A, with rounding slack explicitly
included. The quantities x and y have a large 3-part and 2-part
respectively, and x-y is small at the ordinary absolute value. -/
structure Point (A w : ℕ) where
  x : ℤ
  y : ℤ
  m : ℕ
  a : ℕ
  r : ℕ
  u : ℕ
  b : ℕ
  ha : a ≤ 1408*w
  hr : r ≤ a
  hu : u + 7*w = r
  hb : b + u = a+2*w
  high : x.natAbs ≤ 2^(A*(a+2*w))
  low : 2^(A*a) ≤ 3^m
  div3 : 3^m ∣ x.natAbs
  div2 : 2^(A*r) ∣ y.natAbs
  close : (x-y).natAbs ≤ 2^(A*u)
  pos : 0 < (x-y).natAbs
  apart : 2^A * (x-y).natAbs < x.natAbs

lemma point_exists {A w : ℕ} (hA : 0 < A) (hw : 0 < w)
    (bad : Resonance (A*w)) : Nonempty (Point A w) := by
  obtain ⟨m,t,p,q,z,hm,ht,hq,hb,ne,lo,hi,hz⟩ := bad
  let x : ℤ := ((3^m*q : ℕ):ℤ)
  let y : ℤ := ((2^t*p : ℕ):ℤ)
  let k := Nat.log 2 (3^m)
  let a := k/A
  let r := t/A
  let u := r-7*w
  have hx : x.natAbs = 3^m*q := Int.natAbs_natCast _
  have hy : y.natAbs = 2^t*p := Int.natAbs_natCast _
  have pos : 0 < (x-y).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr
    (by unfold x y; exact_mod_cast ne))
  have diff : (x-y).natAbs ≤ z := by
    unfold x y
    omega
  have l : 2^k ≤ 3^m := Nat.pow_log_le_self _ (by positivity)
  have v : 3^m < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
  have t₁ : t ≤ k := by
    have e := ht.trans_lt v
    exact Nat.lt_succ_iff.mp ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp e)
  have t₂ : 8*(A*w) ≤ t := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    exact (Nat.le_mul_of_pos_right _ (by omega : 0 < z)).trans hz
  have r₁ : r ≤ a := Nat.div_le_div_right t₁
  have r₂ : 8*w ≤ r := (Nat.le_div_iff_mul_le hA).mpr (by linarith)
  have a₁ : a ≤ 1408*w := by
    have h : 2^k ≤ (2^2)^m := l.trans (Nat.pow_le_pow_left (by decide) _)
    rw [← pow_mul] at h
    have e := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h
    apply Nat.le_of_mul_le_mul_left _ hA
    exact (Nat.mul_div_le k A).trans (by linarith)
  have u₁ : u + 7*w = r := Nat.sub_add_cancel (by omega)
  have lt : t < A*(r+1) := Nat.lt_mul_div_succ _ hA
  have h₁ : (x-y).natAbs ≤ 2^(A*u) := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^(8*(A*w)))
    rw [← pow_add]
    apply le_trans ((Nat.mul_le_mul_left _ diff).trans hz)
    apply Nat.pow_le_pow_right (by decide)
    have t₃ := Nat.mul_le_mul_left A hw
    linarith [congrArg (A * ·) u₁]
  refine ⟨⟨x,y,m,a,r,u,a+2*w-u,a₁,r₁,u₁,Nat.sub_add_cancel (by omega),?_,?_,
    ?_,?_,h₁,pos,?_⟩⟩
  · rw [hx]
    apply le_trans (Nat.mul_le_mul v.le hb)
    rw [← pow_add]
    have h := Nat.lt_mul_div_succ k hA
    change k < A*(a+1) at h
    apply Nat.pow_le_pow_right (by decide)
    linarith [Nat.mul_le_mul_left A hw]
  · exact (Nat.pow_le_pow_right (by decide) (Nat.mul_div_le k A)).trans l
  · rw [hx]; exact dvd_mul_right _ _
  · rw [hy]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (Nat.mul_div_le t A)) _
  · rw [hx]
    calc
      _ ≤ 2^A * 2^(A*u) := Nat.mul_le_mul_left _ h₁
      _ < 2^(A*a) := by
        rw [← pow_add]
        apply Nat.pow_lt_pow_right (by decide)
        rw [show A + A*u = A*(u+1) by ring]
        exact Nat.mul_lt_mul_of_pos_left (by omega) hA
      _ ≤ 2^k := Nat.pow_le_pow_right (by decide) (Nat.mul_div_le k A)
      _ ≤ _ := l.trans (Nat.le_mul_of_pos_right _ hq)

noncomputable def deg : ℕ → ℕ
  | 0 => 3000
  | i+1 => deg i * (deg i + 1)

lemma deg_pos (i : ℕ) : 0 < deg i := by
  induction i with
  | zero => norm_num [deg]
  | succ i ih => rw [deg]; positivity

lemma deg_eq (i : ℕ) : 3000 * ∏ j ∈ range i, (deg j+1) = deg i := by
  induction i with
  | zero => simp [deg]
  | succ i ih => rw [prod_range_succ,← mul_assoc,ih,deg]

lemma earlier_card {n : ℕ} (i : Fin n) :
    3000 * Fintype.card (Earlier (fun j : Fin n => deg j.val) i) = deg i.val := by
  classical
  let E : {j : Fin n // j < i} ≃ Fin i.val :=
    { toFun := fun j => ⟨j.val.val,j.property⟩
      invFun := fun j => ⟨⟨j.val,j.isLt.trans i.isLt⟩,j.isLt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  unfold Earlier
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  have h := Equiv.prod_comp E (fun j => deg j.val+1)
  rw [Fin.prod_univ_eq_prod_range (fun j => deg j + 1)] at h
  exact (congrArg (3000 * ·) h).trans (deg_eq i.val)

lemma scale_system (n : ℕ) :
    ∃ (d w : Fin n → ℕ) (D : ℕ), 0 < D ∧ (∀ i, 0 < d i) ∧ (∀ i, 0 < w i) ∧
      (∀ i, w i * d i = D) ∧ (∀ i, 3000 * Fintype.card (Earlier d i) = d i) := by
  let d := fun i : Fin n => deg i.val
  let w := fun i => ∏ j ∈ univ.erase i, d j
  exact ⟨d,w,∏ i, d i,prod_pos (fun i _ => deg_pos _),fun i => deg_pos _,
    fun i => prod_pos (fun j _ => deg_pos _),fun i => prod_erase_mul _ _ (mem_univ i),
    earlier_card⟩

section Estimates
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The common power of 3 is read in the original basis. The common
power of 2 is read after translating by 1. They multiply. -/
lemma lower_value {d : ι → ℕ} {c : Grid d → ℤ} {X Y : ι → ℤ}
    {a m r : ι → ℕ} {A : ℕ} (h₃ : ∀ i, 3^(m i) ∣ (X i).natAbs)
    (h₂ : ∀ i, 2^(A*r i) ∣ (Y i).natAbs)
    (bound : ∀ i, 2^(A*a i) ≤ 3^(m i))
    (non : value c X (fun i => X i-Y i) ≠ 0) :
    ∃ e f : Grid d, c e ≠ 0 ∧ moment c (vec f) ≠ 0 ∧
      2^(A * (dot a (fun i => d i - (e i).val) + dot r (vec f))) ≤
        (value c X (fun i => X i-Y i)).natAbs := by
  classical
  let B := univ.filter (fun e => c e ≠ 0)
  let R := univ.filter (fun f : Grid d => moment c (vec f) ≠ 0)
  let V := value c X (fun i => X i-Y i)
  let J := fun e : Grid d => dot m (fun i => d i - (e i).val)
  have be : B.Nonempty := by
    by_contra h
    apply non
    apply sum_eq_zero
    intro e _
    by_cases he : c e = 0
    · rw [he,zero_mul]
    exact (h ⟨e,mem_filter.mpr ⟨mem_univ _,he⟩⟩).elim
  have re : R.Nonempty := by
    by_contra h
    apply non
    rw [translate]
    apply sum_eq_zero
    intro f _
    by_cases hf : moment c (vec f) = 0
    · rw [hf,zero_mul]
    exact (h ⟨f,mem_filter.mpr ⟨mem_univ _,hf⟩⟩).elim
  obtain ⟨e,he,me⟩ := B.exists_min_image J be
  obtain ⟨f,hf,mf⟩ := R.exists_min_image (fun j => dot r (vec j)) re
  refine ⟨e,f,(mem_filter.mp he).2,(mem_filter.mp hf).2,?_⟩
  have div₃ : 3^(J e) ∣ V.natAbs := by
    suffices ((3^(J e):ℕ):ℤ) ∣ V by simpa only [Int.natAbs_natCast] using
      (Int.natAbs_dvd_natAbs.mpr this)
    apply Finset.dvd_sum
    intro g _
    by_cases hg : c g = 0
    · simp [hg]
    apply dvd_mul_of_dvd_right
    apply Int.natAbs_dvd_natAbs.mp
    rw [Int.natAbs_natCast,mon_size,prod_mul_distrib]
    apply dvd_mul_of_dvd_right
    exact dvd_trans (pow_dvd_pow 3 (me g (mem_filter.mpr ⟨mem_univ _,hg⟩)))
      (pow_prod_dvd h₃ (fun i => d i - (g i).val))
  have div₂ : 2^(A * dot r (vec f)) ∣ V.natAbs := by
    suffices ((2^(A * dot r (vec f)):ℕ):ℤ) ∣ V by simpa only [Int.natAbs_natCast] using
      (Int.natAbs_dvd_natAbs.mpr this)
    unfold V
    rw [translate]
    apply Finset.dvd_sum
    intro g _
    by_cases hg : moment c (vec g) = 0
    · simp [hg]
    apply dvd_mul_of_dvd_right
    apply Int.natAbs_dvd_natAbs.mp
    rw [Int.natAbs_natCast,mon_size,prod_mul_distrib]
    apply dvd_mul_of_dvd_left
    have mk : A * dot r (vec f) ≤ dot (fun i => A*r i) (vec g) := by
      apply le_trans (Nat.mul_le_mul_left A (mf g (mem_filter.mpr ⟨mem_univ _,hg⟩)))
      simp [dot,mul_sum,mul_assoc]
    simp only [Int.natAbs_neg]
    exact dvd_trans (pow_dvd_pow 2 mk) (pow_prod_dvd h₂ (vec g))
  have cp := ((show Nat.Coprime 3 2 by decide).pow_left (J e)).pow_right (A*dot r (vec f))
  have h := Nat.le_of_dvd (Int.natAbs_pos.mpr non) (cp.mul_dvd_of_dvd_of_dvd div₃ div₂)
  rw [mul_add, pow_add]
  apply le_trans _ h
  apply Nat.mul_le_mul_right
  have b := pow_le_prod bound (fun i => d i - (e i).val)
  simp only [← pow_mul,prod_pow_eq_pow_sum] at b
  exact b

omit [DecidableEq ι] in
lemma dot_scale (w d : ι → ℕ) (D : ℕ) (h : ∀ i, w i * d i = D) :
    dot w d = Fintype.card ι * D := by
  simp [dot,h]

omit [DecidableEq ι] in
lemma dot_linear {a w b : ι → ℕ} {k : ℕ} (h : ∀ i, a i = w i + k * b i) (d : ι → ℕ) :
    dot a d = dot w d + k * dot b d := by
  simp [dot,h,add_mul,mul_assoc,mul_sum,sum_add_distrib]

omit [DecidableEq ι] in
lemma dot_pair {a w b : ι → ℕ} (h : ∀ i, a i + w i = b i) (d : ι → ℕ) :
    dot a d + dot w d = dot b d := by
  unfold dot
  rw [← sum_add_distrib]
  exact sum_congr rfl (fun i _ => by rw [← add_mul,h])

omit [DecidableEq ι] in
lemma mon_upper {d w a b r u : ι → ℕ} {A D : ℕ} {X U : ι → ℤ}
    (hs : ∀ i, w i*d i = D) (hu : ∀ i, u i+7*w i = r i)
    (hb : ∀ i, b i + u i = a i + 2*w i)
    (high : ∀ i, (X i).natAbs ≤ 2^(A*(a i+2*w i)))
    (close : ∀ i, (U i).natAbs ≤ 2^(A*u i))
    (e : Grid d) (he : dot b d ≤ 2*dot b (vec e) + Fintype.card ι * D) :
    (mon X U e).natAbs ≤ 2^(A*((dot a d + dot r d - 4*(Fintype.card ι*D))/2)) := by
  let g := fun i => a i+2*w i
  let l := fun i => d i - (e i).val
  have eq₁ : dot g d = dot a d + 2 * dot w d :=
    dot_linear (fun _ => rfl) _
  have eq₂ : dot b d + dot u d = dot g d := dot_pair hb d
  have eq₃ : dot r d = dot u d + 7 * dot w d := dot_linear (fun i => (hu i).symm) _
  have eq₄ : dot b (vec e) + dot u (vec e) = dot g (vec e) := dot_pair hb _
  have eq₅ : dot g l + dot g (vec e) = dot g d := dot_sub g d e
  have eq₆ := dot_scale w d D hs
  rw [mon_size,prod_mul_distrib]
  apply le_trans (Nat.mul_le_mul (pow_prod_le close (vec e)) (pow_prod_le high l))
  rw [← pow_add,← mul_add]
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.mul_le_mul_left
  change dot u (vec e) + dot g l ≤ _
  omega

end Estimates

/-- A resonance on every one of these finitely many scales contradicts
the three size estimates. The number n is a parameter throughout. -/
lemma contradiction_of_points {n A D : ℕ} (hn : 8000000 ≤ n) (hD : 0 < D)
    {d w : Fin n → ℕ} (hs : ∀ i, w i*d i = D)
    (degree : ∀ i, 3000 * Fintype.card (Earlier d i) = d i)
    (forms : ∀ a b r : Fin n → ℕ, (∀ i, a i*d i ≤ 1500*D) → (∀ i, b i*d i ≤ 1500*D) →
      (∀ i, r i*d i ≤ 1500*D) →
      ∃ c : Grid d → ℤ, AuxForm c a b r D ∧ ∀ S ⊆ slots d, mass c S < 2^A)
    (P : ∀ i, Point A (w i)) : False := by
  let a := fun i => (P i).a
  let r := fun i => (P i).r
  let b := fun i => (P i).b
  let X := fun i => (P i).x
  let Y := fun i => (P i).y
  let U := fun i => X i-Y i
  have price (v : Fin n → ℕ) (hv : ∀ i, v i ≤ 1500*w i) (i) : v i*d i ≤ 1500*D := by
    rw [← hs i, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (hv i)
  have a₁ : ∀ i, a i * d i ≤ 1500*D := price a (fun i =>
    (P i).ha.trans (Nat.mul_le_mul_right _ (by decide)))
  have b₁ : ∀ i, b i * d i ≤ 1500*D := price b (by
    intro i
    unfold b
    have := (P i).hb
    have := (P i).ha
    omega)
  have r₁ : ∀ i, r i * d i ≤ 1500*D := fun i =>
    (Nat.mul_le_mul_right _ (P i).hr).trans (a₁ i)
  have cheap (i) : 2 * (Fintype.card (Earlier d i) * r i) ≤ D := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 1500)
    calc
      _ = r i * (3000 * Fintype.card (Earlier d i)) := by ring
      _ ≤ _ := by rw [degree]; exact r₁ i
  obtain ⟨c,form,small⟩ := forms a b r a₁ b₁ r₁
  obtain ⟨S,hS,hsum,nz⟩ := nonzero_value (by positivity : 0 < 2^A) cheap
    (X:=X) (U:=U) (fun i => (P i).pos) (fun i => (P i).apart) form.1 small
  obtain ⟨e,f,he,hf,hval⟩ := lower_value (X:=X) (Y:=Y) (m:=fun i => (P i).m)
    (r:=r) (a:=a) (A:=A) (c:=act c S) (fun i => (P i).div3)
    (fun i => (P i).div2) (fun i => (P i).low) nz
  let R := Fintype.card (Fin n) * D
  let L := (dot a d + dot r d - 4*R)/2
  have upper : (value (act c S) X U).natAbs < 2^(A*(L+1)) := by
    have h (j : Grid d) (hj : c j ≠ 0) : (mon X U j).natAbs ≤ 2^(A*L) :=
      mon_upper (u:=fun i => (P i).u) (r:=r) (a:=a) (w:=w) (b:=b) hs
        (fun i => (P i).hu) (fun i => (P i).hb) (fun i => (P i).high)
        (fun i => (P i).close) j (form.2.1 j hj).2
    apply lt_of_le_of_lt (upper_value S c X U _ h)
    rw [mul_add,mul_one,pow_add,mul_comm (2^(A*L))]
    exact Nat.mul_lt_mul_of_pos_right (small S hS) (by positivity)
  have h₁ := (form.2.1 e (left_ne_zero_of_mul he)).1
  have h₂ : dot r d ≤ 2 * (dot r (vec f) + cost r S) + R :=
    le_of_not_gt fun h => hf (preserve form S (vec f) h)
  have h₃ := dot_sub a d e
  have two : 2 ≤ R := by
    unfold R
    rw [Fintype.card_fin]
    exact (show 2 ≤ n by omega).trans (Nat.le_mul_of_pos_right _ hD)
  have enough : 7*R ≤ dot r d := by
    change 7 * (Fintype.card (Fin n)*D) ≤ _
    rw [← dot_scale w d D hs, dot, dot, mul_sum]
    apply sum_le_sum
    intro i _
    rw [← mul_assoc]
    apply Nat.mul_le_mul_right
    unfold r
    have h := (P i).hu
    omega
  have h₄ : L+1 ≤ dot a (fun i => d i - (e i).val) + dot r (vec f) := by
    unfold L
    change 2 * cost r S ≤ R at hsum
    change 2 * dot a (vec e) ≤ dot a d + R at h₁
    omega
  exact upper.not_ge ((Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left A h₄)).trans hval)

/-- In every interval (N,C(N+1)] there is a multiple of 20000
without a small-denominator resonance, for one absolute C. -/
lemma free_scale : ∃ C : ℕ, ∀ N : ℕ,
    ∃ h L : ℕ, 200 ≤ h ∧ L = 20000*h ∧ N < L ∧ L ≤ C*(N+1) ∧ ¬ Resonance L := by
  classical
  obtain ⟨n,hn⟩ : ∃ n : ℕ, 8000000 ≤ n := ⟨8000000,le_rfl⟩
  obtain ⟨d,w,D,hD,hd,hw,hs,degD⟩ := scale_system n
  obtain ⟨A₀,hA₀,H⟩ := uniform_form d hd D hD (by rw [Fintype.card_fin]; exact hn)
  refine ⟨20000*(A₀+200)*D,?_⟩
  intro N
  let A := 20000*(A₀+N+200)
  have hA : 0 < A := by unfold A; omega
  by_contra! bad
  have pts (i : Fin n) : Nonempty (Point A (w i)) := by
    apply point_exists hA (hw i)
    have h : A ≤ A*w i := Nat.le_mul_of_pos_right _ (hw i)
    apply bad ((A₀+N+200)*w i) (A*w i)
    · exact (show 200 ≤ A₀+N+200 by omega).trans (Nat.le_mul_of_pos_right _ (hw i))
    · unfold A; ring
    · exact lt_of_lt_of_le (by unfold A; omega) h
    · have wi := (Nat.le_mul_of_pos_right (w i) (hd i)).trans (hs i).le
      have s : A₀+N+200 ≤ (A₀+200)*(N+1) := by nlinarith
      apply le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left 20000 s) wi)
      exact le_of_eq (by ring)
  refine contradiction_of_points hn hD hs degD ?_ (fun i => Classical.choice (pts i))
  intro a b r ha hb hr
  obtain ⟨c,form,small⟩ := H a b r ha hb hr
  exact ⟨c,form,fun S hS => (small S hS).trans_le
    (Nat.pow_le_pow_right (by decide) (by unfold A; omega))⟩

/-! ## Sampling the tail -/

/-- An integer form of the reduced Dirichlet approximation. -/
lemma dirichlet {M D B : ℕ} (hB : 1 < B) (hD : 0 < D) (hM : D ≤ M) :
    ∃ p q z : ℕ, 0 < p ∧ 0 < q ∧ q ≤ B ∧ p.Coprime q ∧
      M*q ≤ D*p + z ∧ D*p ≤ M*q + z ∧ B*z ≤ D := by
  obtain ⟨a,ha,hq⟩ := Real.exists_rat_abs_sub_le_and_den_le
    ((M:ℝ) / D) (Nat.zero_lt_of_lt hB)
  have hq' := a.den_pos
  rw [Rat.cast_def, div_sub_div _ _ (by positivity) (by positivity),
    abs_div, abs_of_pos (by positivity : (0:ℝ) < D * a.den),
    div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← mul_assoc,
    mul_comm (D:ℝ) (a.num:ℝ)] at ha
  have h := le_of_mul_le_mul_right ha (by positivity : (0:ℝ) < a.den)
  rw [← abs_of_pos (by positivity : (0:ℝ) < B + 1), ← abs_mul] at h
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  have hp : 0 < a.num := by
    by_contra! hn
    have hn' : (a.num:ℝ) * D ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
      (by exact_mod_cast hn) (by positivity)
    have h₃ : (D:ℝ) ≤ M * (a.den:ℝ) := by
      exact_mod_cast (hM.trans (Nat.le_mul_of_pos_right M hq'))
    have h₄ : (0:ℝ) < D := by positivity
    have h₅ : (0:ℝ) < B := by positivity
    nlinarith
  let p := a.num.natAbs
  let q := a.den
  have he : (a.num:ℝ) = (p:ℝ) := by
    rw [← Int.cast_natCast, show (p : ℤ) = a.num from Int.natAbs_of_nonneg hp.le]
  rw [he] at h₁ h₂
  let z := (M*q - D*p) + (D*p - M*q)
  refine ⟨p,q,z,by unfold p; omega,hq',hq,a.reduced,by unfold z; omega,
    by unfold z; omega,?_⟩
  change (_ : ℝ) ≤ ((M:ℝ) * q - (p:ℝ) * D) * _ at h₁
  change ((M:ℝ) * q - (p:ℝ) * D) * _ ≤ _ at h₂
  rcases le_total (D*p) (M*q) with l|l
  · have hz : (z:ℝ) = (M:ℝ) * q - (p:ℝ) * D := by
      rw [mul_comm (p:ℝ), ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_sub l]
      congr 1
      unfold z
      omega
    rw [← hz] at h₂
    exact_mod_cast (show (B:ℝ)*z ≤ D by nlinarith [show (0:ℝ) ≤ z by positivity])
  · have hz : (z:ℝ) = (p:ℝ) * D - (M:ℝ) * q := by
      rw [mul_comm (p:ℝ), ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_sub l]
      congr 1
      unfold z
      omega
    exact_mod_cast (show (B:ℝ)*z ≤ D by nlinarith [show (0:ℝ) ≤ z by positivity])

/-- For the relevant multipliers all the Dirichlet denominators have
at least s bits. No assertion is needed once the coefficient has fallen. -/
lemma good_den {L m t s : ℕ} (free : ¬ Resonance L) (hL : 0 < L) (hm : m ≤ 704*L)
    (hs : s ≤ L) (hM : (2:ℕ)^(t+s) ≤ 3^m) :
    ∃ p q z : ℕ, 2^s ≤ q ∧ q ≤ 2^(8*L) ∧ p.Coprime q ∧
      3^m*q ≤ 2^(t+s)*p + z ∧ 2^(t+s)*p ≤ 3^m*q + z ∧ 2^(8*L)*z ≤ 2^(t+s) := by
  have hB : 1 < (2:ℕ)^(8*L) := one_lt_pow₀ (by decide) (by omega)
  obtain ⟨p,q,z,_,hq,hu,hpq,lo,hi,hz⟩ := dirichlet hB (by positivity) hM
  refine ⟨p,q,z,?_,hu,hpq,lo,hi,hz⟩
  by_contra! small
  have ne : 3^m*q ≠ 2^(t+s)*p := by
    intro he
    have hd : 2^s ∣ 3^m*q := by
      rw [he]
      exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega : s ≤ t+s)) _
    have cp := ((show Nat.Coprime 2 3 by decide).pow_left s).pow_right m
    exact small.not_ge (Nat.le_of_dvd hq (cp.dvd_of_dvd_mul_left hd))
  have qb : q ≤ 2^L := small.le.trans (Nat.pow_le_pow_right (by decide) hs)
  exact free ⟨m,t+s,p,q,z,hm,hM,hq,qb,ne,lo,hi,hz⟩

/-- Count a single residue of a Beatty sequence using a reduced rational
slope. The two coordinates are the block of q inputs and the numerator
of the rational approximation, translated to the chosen residue. -/
lemma beatty {M D S B p q z : ℕ} (hD : 0 < D) (hS : 0 < S)
    (hq : S ≤ q) (hu : q ≤ B) (cp : p.Coprime q)
    (lo : M*q ≤ D*S*p + z) (hi : D*S*p ≤ M*q + z) (hz : B*z ≤ D*S) (r : ℕ) :
    S * ((range B).filter (fun v => M*v / D % S = r)).card ≤ 10*B := by
  let U := (range B).filter (fun v => M*v / D % S = r)
  let k := fun v => M*v / D / S
  let w := fun v => p*v+1 - q*k v
  have hq' : 0 < q := by omega
  have aux (v : ℕ) (hv : v ∈ U) :
      w v + q*k v = p*v+1 ∧ r*q/S ≤ w v ∧ w v ≤ r*q/S + q/S + 3 := by
    obtain ⟨hv',hr⟩ := mem_filter.mp hv
    have hvB := (mem_range.mp hv').le
    have e : S * k v + r = M*v / D := by
      rw [← hr]
      exact Nat.div_add_mod _ _
    have a := Nat.mul_div_le (M*v) D
    have b := Nat.lt_mul_div_succ (M*v) hD
    rw [← e] at a b
    have c := Nat.mul_le_mul_right v lo
    have d := Nat.mul_le_mul_right v hi
    have f := (Nat.mul_le_mul_left z hvB).trans ((mul_comm z B).le.trans hz)
    have l : S * (q*k v) + r*q ≤ S * (p*v+1) := by
      apply Nat.le_of_mul_le_mul_left _ hD
      linarith only [Nat.mul_le_mul_right q a, c, f]
    have u : S * (p*v) ≤ S * (q*k v) + r*q + q + S := by
      apply Nat.le_of_mul_le_mul_left _ hD
      linarith only [Nat.mul_le_mul_right q b.le,d,f]
    have eq : w v + q*k v = p*v+1 :=
      Nat.sub_add_cancel (Nat.le_of_mul_le_mul_left (by omega : S*(q*k v) ≤ S*(p*v+1)) hS)
    rw [← eq, mul_add] at l
    have ew : S * (p*v) + S = S * w v + S * (q*k v) := by
      rw [← mul_add, eq, mul_add, mul_one]
    refine ⟨eq, Nat.le_of_mul_le_mul_left (by have := Nat.mul_div_le (r*q) S; omega) hS, ?_⟩
    apply Nat.le_of_lt_succ
    apply Nat.lt_of_mul_lt_mul_left (a:=S)
    have a₁ := Nat.lt_mul_div_succ (r*q) hS
    have a₂ := Nat.lt_mul_div_succ q hS
    rw [Nat.succ_eq_add_one]
    linarith only [a₁,a₂,u,ew]
  have hcard : U.card ≤ ((range (B/q+1)) ×ˢ (Icc (r*q/S) (r*q/S + q/S + 3))).card := by
    apply card_le_card_of_injOn (fun v => (v/q,w v))
    · intro v hv
      have a := (mem_range.mp (mem_filter.mp hv).1).le
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right a)),
        mem_Icc.mpr (aux v hv).2⟩
    · intro v hv u h₁ he
      have eq : w v = w u := congrArg Prod.snd he
      have div : v/q = u/q := congrArg Prod.fst he
      have m : p*v+1 ≡ p*u+1 [MOD q] := by
        rw [← (aux v hv).1, ← (aux u h₁).1, eq]
        simp [Nat.ModEq]
      have h := Nat.ModEq.cancel_left_of_coprime cp.symm
        (Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) m)
      change v%q = u%q at h
      have e := Nat.div_add_mod v q
      rw [h,div,Nat.div_add_mod] at e
      exact e.symm
  rw [card_product,card_range,Nat.card_Icc] at hcard
  have h₁ : q * (B/q+1) ≤ 2*B := by rw [mul_add,mul_one]; have := Nat.mul_div_le B q; omega
  have h₂ : S * (q/S+4) ≤ 5*q := by rw [mul_add]; have := Nat.mul_div_le q S; omega
  calc
    _ ≤ S * ((B/q+1)*(q/S+4)) := Nat.mul_le_mul_left _ (by
      change U.card ≤ _
      rw [show r*q/S + q/S + 3 + 1 - r*q/S = q/S + 4 by
        rw [add_assoc (r*q/S), add_assoc (r*q/S), Nat.add_sub_cancel_left, add_assoc]] at hcard
      exact hcard)
    _ = (S*(q/S+4)) * (B/q+1) := by ring
    _ ≤ 5*q * (B/q+1) := Nat.mul_le_mul_right _ h₂
    _ ≤ 10*B := by linarith

/-- Both one-sided deviations are bounded by the same exponential tilt. -/
private lemma deviation {s h j : ℕ} (hs : 2000*h ≤ s) (U : Finset ℕ)
    (hU : U ⊆ range (2^s)) (w : ℝ) (hw : 0 < w)
    (key : ∀ r ∈ U, (w^j)^s ≤ (w ^ oddCount T r s)^25)
    (rate : ((1+w)/2)^25 ≤ (63/64) * w^j) :
    2^h * U.card ≤ 2^s := by
  have mass : (U.card:ℝ)^25 * (w^j)^s ≤ ((1+w)^s)^25 := by
    by_cases hu : U.Nonempty
    · obtain ⟨r,hr,min⟩ := U.exists_min_image (fun r => w ^ oddCount T r s) hu
      have bound : (U.card:ℝ) * w ^ oddCount T r s ≤ (1+w)^s := by
        rw [← weighted_sum w s]
        calc
          _ = ∑ _i ∈ U, w ^ oddCount T r s := by rw [sum_const,nsmul_eq_mul]
          _ ≤ ∑ i ∈ U, w ^ oddCount T i s := sum_le_sum min
          _ ≤ _ := sum_le_sum_of_subset_of_nonneg hU (by intros; positivity)
      have a := pow_le_pow_left₀ (by positivity) bound 25
      rw [mul_pow] at a
      exact (mul_le_mul_of_nonneg_left (key r hr) (by positivity)).trans a
    · simp [not_nonempty_iff_eq_empty.mp hu]
      positivity
  have decay : ((2:ℝ)^h)^25 * (63/64)^s ≤ 1 := by
    have a : (63/64:ℝ)^s ≤ (63/64)^(2000*h) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hs
    apply le_trans (mul_le_mul_of_nonneg_left a (by positivity))
    rw [← pow_mul, mul_comm h, pow_mul, pow_mul, ← mul_pow]
    apply pow_le_one₀ (by positivity)
    rw [show 2000 = 80 * 25 by decide, pow_mul (63/64:ℝ), ← mul_pow]
    exact pow_le_one₀ (by positivity) (by norm_num)
  have rate' : (1+w)^25 ≤ 2^25 * (63/64) * w^j := by
    rw [div_pow,div_le_iff₀ (by positivity)] at rate
    linarith
  have b := mass.trans (by
    rw [← pow_mul, mul_comm s, pow_mul]
    exact pow_le_pow_left₀ (by positivity) rate' s :
      ((1+w)^s)^25 ≤ (2^25 * (63/64) * w^j)^s)
  rw [mul_pow,mul_pow] at b
  have c := le_of_mul_le_mul_right b (by positivity : 0 < (w^j)^s)
  have e : ((2:ℝ)^h * U.card)^25 ≤ ((2:ℝ)^s)^25 := by
    rw [mul_pow]
    apply le_trans (mul_le_mul_of_nonneg_left c (by positivity))
    calc
      _ = ((2:ℝ)^s)^25 * ((2^h)^25 * (63/64)^s) := by
        rw [← pow_mul 2 25, mul_comm 25, pow_mul]
        ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) decay
  exact_mod_cast le_of_pow_le_pow_left₀ (by decide : (25:ℕ) ≠ 0) (by positivity) e

def rare (s : ℕ) :=
  ((range (2^s)).filter (fun r => 25 * oddCount T r s < 12*s)) ∪
    ((range (2^s)).filter (fun r => 13*s < 25 * oddCount T r s))

lemma rare_card {s h : ℕ} (hs : 2000*h ≤ s) :
    2^h * (rare s).card ≤ 2 * 2^s := by
  unfold rare
  apply le_trans (Nat.mul_le_mul_left _ (card_union_le _ _))
  rw [mul_add,two_mul (2^s)]
  apply Nat.add_le_add
  · apply deviation (j:=12) hs _ (filter_subset _ _) (12/13) (by norm_num) _ (by norm_num)
    intro r hr
    have e := (mem_filter.mp hr).2
    rw [← pow_mul,← pow_mul]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  · apply deviation (j:=13) hs _ (filter_subset _ _) (13/12) (by norm_num) _ (by norm_num)
    intro r hr
    have e := (mem_filter.mp hr).2
    rw [← pow_mul,← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- Scaling a cardinality estimate before taking a union avoids any
integer-division rounding loss. -/
lemma union_bound {ι : Type} {J : Finset ι} {f : ι → Finset ℕ} {d b : ℕ}
    (h : ∀ j ∈ J, d * (f j).card ≤ b) : d * (J.biUnion f).card ≤ J.card * b := by
  apply le_trans (Nat.mul_le_mul_left d card_biUnion_le)
  rw [mul_sum, ← smul_eq_mul, ← sum_const]
  exact sum_le_sum h

def obstruction (B m t e s : ℕ) :=
  (rare s).biUnion (fun r => (range B).filter
    (fun v => (3^m*v / 2^t + e) % 2^s = (r+1) % 2^s))

lemma obstruction_bound {B m t e s h p q z : ℕ} (hs : 2000*h ≤ s)
    (hq : 2^s ≤ q) (hu : q ≤ B) (cp : p.Coprime q)
    (lo : 3^m*q ≤ 2^(t+s)*p + z) (hi : 2^(t+s)*p ≤ 3^m*q + z)
    (hz : B*z ≤ 2^(t+s)) :
    2^h * (obstruction B m t e s).card ≤ 20 * B := by
  rw [pow_add] at lo hi hz
  have card : 2^s * (obstruction B m t e s).card ≤ (rare s).card * (10*B) := by
    unfold obstruction
    apply union_bound
    intro r _
    let U := (range B).filter (fun v => (3^m*v / 2^t + e) % 2^s = (r+1) % 2^s)
    change 2^s * U.card ≤ _
    by_cases h : U.Nonempty
    · obtain ⟨v,hv⟩ := h
      apply le_trans _ (beatty (by positivity : 0 < 2^t) (by positivity) hq hu cp lo hi hz
        (3^m*v / 2^t % 2^s))
      apply Nat.mul_le_mul_left
      apply card_le_card
      intro u hu'
      obtain ⟨hu₁,hu₂⟩ := mem_filter.mp hu'
      exact mem_filter.mpr ⟨hu₁,Nat.ModEq.add_right_cancel (Nat.ModEq.refl e)
        (hu₂.trans (mem_filter.mp hv).2.symm)⟩
    · simp [not_nonempty_iff_eq_empty.mp h]
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^s)
  calc
    _ = 2^h * (2^s * (obstruction B m t e s).card) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ card
    _ = (2^h * (rare s).card) * (10*B) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (rare_card hs)
    _ = _ := by ring

private lemma absorb {h : ℕ} (hh : 200 ≤ h) :
    40 * (20000000*h)^4 < 2^h := by
  induction h, hh using Nat.le_induction with
  | base => decide
  | succ h hh ih =>
    rw [pow_succ 2]
    have a : (h+1)^4 ≤ h^4 * 2 := by
      have b : 10*(h+1) ≤ 11*h := by omega
      have c := Nat.pow_le_pow_left b 4
      rw [mul_pow,mul_pow] at c
      have hn : 0 ≤ h^4 := Nat.zero_le _
      linarith
    rw [mul_pow]
    rw [mul_pow] at ih
    linarith

/-- Simultaneous control, including all admissible offsets and all
candidate times. There is no independence assumption between blocks. -/
def Typical (L v : ℕ) : Prop :=
  ∀ t d e s : ℕ, t ≤ 640*L → d ≤ t → e ≤ t+1 → L ≤ 10*s → s ≤ L →
    2^(t+s) ≤ 3^(64*L+d) →
    ∀ y : ℕ, 3^(64*L+d)*v / 2^t + e = y+1 →
    12*s ≤ 25 * oddCount T y s ∧ 25 * oddCount T y s ≤ 13*s

lemma selection : ∃ C : ℕ, ∀ N : ℕ,
    ∃ (L : ℕ) (V : Finset ℕ), N < L ∧ L ≤ C*(N+1) ∧ 2^(8*L-2) ≤ V.card ∧
      ∀ v ∈ V, 2^(8*L-2) ≤ v ∧ v < 2^(8*L) ∧ Typical L v := by
  obtain ⟨C,scales⟩ := free_scale
  refine ⟨C,?_⟩
  intro N
  obtain ⟨h,L,hh,hl,hn,size,free⟩ := scales N
  let B := 2^(8*L)
  let J := range (640*L + 2)
  let I := J ×ˢ J ×ˢ J ×ˢ J
  let f : ℕ × ℕ × ℕ × ℕ → Finset ℕ := fun (t,d,e,s) =>
    if t ≤ 640*L ∧ d ≤ t ∧ e ≤ t+1 ∧ L ≤ 10*s ∧ s ≤ L ∧ 2^(t+s) ≤ 3^(64*L+d)
    then obstruction B (64*L+d) t e s else ∅
  have hL : 0 < L := by omega
  have hc₁ : 2^h * (I.biUnion f).card ≤ I.card * (20*B) := by
    apply union_bound
    rintro ⟨t,d,e,s⟩ _
    dsimp [f]
    split
    · rename_i a
      obtain ⟨ht,hd,_,hs,hu,hm⟩ := a
      obtain ⟨p,q,z,hq,hb,cp,lo,hi,hz⟩ :=
        good_den free hL (by omega : 64*L+d ≤ 704*L) hu hm
      exact obstruction_bound (by omega : 2000*h ≤ s) hq hb cp lo hi hz
    · simp
  have hc₂ : 40 * I.card < 2^h := by
    apply lt_of_le_of_lt _ (absorb hh)
    simp only [I,J,card_product,card_range]
    rw [show (640*L+2)*((640*L+2)*((640*L+2)*(640*L+2))) = (640*L+2)^4 by ring]
    exact Nat.mul_le_mul_left 40 (Nat.pow_le_pow_left (by omega) _)
  have hb : 1 < B := one_lt_pow₀ (by decide) (by omega)
  have a : 2*(I.biUnion f).card < B := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^h)
    linarith only [hc₁,Nat.mul_lt_mul_of_pos_right hc₂ (show 0 < B by omega)]
  let K := 2^(8*L-2)
  have eqK : B = K*4 := by
    change 2^(8*L) = 2^(8*L-2)*2^2
    rw [← pow_add,Nat.sub_add_cancel (by omega : 2 ≤ 8*L)]
  refine ⟨L,(Ico K B) \ I.biUnion f,hn,size,?_,?_⟩
  · apply le_trans _ (le_card_sdiff _ _)
    rw [Nat.card_Ico]
    change K ≤ _
    omega
  intro v hv
  obtain ⟨hv,good⟩ := mem_sdiff.mp hv
  refine ⟨(mem_Ico.mp hv).1,(mem_Ico.mp hv).2,?_⟩
  intro t d e s ht hd he hs hu hm y eq
  let r := y % 2^s
  have hr : r < 2^s := Nat.mod_lt _ (by positivity)
  have count : oddCount T r s = oddCount T y s := by
    apply oddCount_congr
    apply (T002_part1 _ _ _).mpr
    exact Nat.mod_eq_of_lt hr
  by_contra! bad
  apply good
  refine mem_biUnion.mpr ⟨(t,d,e,s),?_,?_⟩
  · simp only [I,J,mem_product,mem_range]
    omega
  · dsimp [f]
    rw [ite_eq_left ⟨ht,hd,he,hs,hu,hm⟩]
    apply mem_biUnion.mpr
    refine ⟨r,?_,mem_filter.mpr ⟨mem_range.mpr (mem_Ico.mp hv).2,?_⟩⟩
    · simp only [rare,mem_union,mem_filter,mem_range,hr,count,true_and]
      omega
    · rw [eq]
      exact (Nat.mod_add_mod y (2^s) 1).symm

/-! ## Records in the tail -/

lemma add_count (y i j : ℕ) : oddCount T y (i+j) =
    oddCount T y i + oddCount T (T^[i] y) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← add_assoc,oddCount,ih,oddCount,add_assoc,add_comm i j,
      Function.iterate_add_apply]

lemma count_le (y i : ℕ) : oddCount T y i ≤ i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [oddCount]; omega

lemma count_mono (y : ℕ) {i j : ℕ} (h : i ≤ j) :
    oddCount T y i ≤ oddCount T y j := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_count]
  omega

lemma low {a b : ℕ} (h : 8*a ≤ 5*b) : 3^a ≤ 2^b := by
  apply (Nat.pow_le_pow_iff_left (by decide : (5:ℕ) ≠ 0)).mp
  rw [← pow_mul 3 a,mul_comm a,pow_mul 3,← pow_mul 2 b,mul_comm b]
  exact (Nat.pow_le_pow_left (by decide : 3^5 ≤ 2^8) a).trans
    (by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) h)

lemma high {a b : ℕ} (h : 12*b ≤ 19*a) : 2^b ≤ 3^a := by
  apply (Nat.pow_le_pow_iff_left (by decide : (12:ℕ) ≠ 0)).mp
  rw [← pow_mul 2 b,mul_comm b,← pow_mul 3 a,mul_comm a,pow_mul 3]
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) h).trans
    (by rw [pow_mul]; exact Nat.pow_le_pow_left (by decide) a)

lemma late {a b : ℕ} (h : 65*a ≤ 41*b) : 3^a ≤ 2^b := by
  apply (Nat.pow_le_pow_iff_left (by decide : (41:ℕ) ≠ 0)).mp
  rw [← pow_mul 3 a,mul_comm a,pow_mul 3,← pow_mul 2 b,mul_comm b]
  exact (Nat.pow_le_pow_left (by decide : 3^41 ≤ 2^65) a).trans
    (by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) h)

def score (y i : ℕ) : ℤ := 8 * (oddCount T y i : ℤ) - 5 * (i:ℤ)
def Valley (y t : ℕ) : Prop := ∀ i ≤ t, score y t ≤ score y i

/-- At a new low of the score every suffix is contracting, so the
accumulated additive term is bounded by the elapsed time. -/
lemma affine {y t : ℕ} (ht : Valley y t) :
    3^oddCount T y t * y ≤ 2^t * T^[t] y ∧
    2^t * T^[t] y ≤ 3^oddCount T y t * y + 2^t * t := by
  let w := fun i => 2^i * 3^(oddCount T y t - oddCount T y i)
  have aux (i : ℕ) (hi : i ≤ t) :
      3^oddCount T y t * y ≤ w i * T^[i] y ∧
      w i * T^[i] y ≤ 3^oddCount T y t * y + 2^t * i := by
    induction i with
    | zero => simp [w,oddCount]
    | succ i ih =>
      obtain ⟨a,b⟩ := ih (by omega)
      let z := T^[i] y
      let r := oddCount T y t - oddCount T y (i+1)
      have E : 3^(z%2) * z ≤ 2*T z ∧ 2*T z ≤ 3^(z%2) * z + 1 := by
        rcases Nat.mod_two_eq_zero_or_one z with h|h <;> simp [T,h] <;> omega
      have H : 2^i * 3^r ≤ 2^t := by
        have h := ht (i+1) hi
        unfold score at h
        have e : 8*r ≤ 5*(t-i) := by unfold r; omega
        exact (Nat.mul_le_mul_left (2^i) (low e)).trans (by
          rw [← pow_add, Nat.add_sub_of_le (by omega : i ≤ t)])
      have eq : w i = 2^i * 3^r * 3^(z%2) := by
        unfold w
        rw [mul_assoc,← pow_add]
        have s := count_mono y hi
        change oddCount T y i + z%2 ≤ oddCount T y t at s
        have e : r = oddCount T y t - (oddCount T y i + z%2) := rfl
        rw [show r + z%2 = oddCount T y t - oddCount T y i by omega]
      rw [eq] at a b
      rw [Function.iterate_succ_apply']
      change 3^oddCount T y t * y ≤ 2^(i+1) * 3^r * T z ∧
        2^(i+1) * 3^r * T z ≤ _
      change _ ≤ 2^i * 3^r * 3^(z%2) * z at a
      change 2^i * 3^r * 3^(z%2) * z ≤ _ at b
      rw [pow_succ 2 i]
      constructor
      · linarith only [a,Nat.mul_le_mul_left (2^i * 3^r) E.1]
      · linarith only [b,H,Nat.mul_le_mul_left (2^i * 3^r) E.2]
  simpa [w] using aux t le_rfl

/-- At record times the actual input is the unrounded linear term
rounded down, plus an integer between -1 and t. -/
lemma local_count {L v y t : ℕ} (good : Typical L v) (hy : y+1 = 3^(64*L)*v)
    (valley : Valley y t) (ht : t ≤ 640*L)
    (safe : 2^(64*L+t) ≤ 3^(64*L+oddCount T y t)) (s : ℕ) (hs : L ≤ 10*s)
    (hu : s ≤ L) :
    12*s ≤ 25 * oddCount T (T^[t] y) s ∧ 25 * oddCount T (T^[t] y) s ≤ 13*s := by
  let a := 3^(64*L+oddCount T y t)*v
  have eq : a = 3^oddCount T y t * (y+1) := by
    unfold a
    rw [hy,pow_add]
    ring
  have c : 3^oddCount T y t ≤ 2^t := by
    apply low
    have h := valley 0 (by omega)
    simp [score,oddCount] at h
    omega
  have ⟨lo,hi⟩ := affine valley
  have hd : 0 < (2:ℕ)^t := by positivity
  have h₁ : a/2^t ≤ T^[t] y + 1 := by
    apply Nat.le_of_mul_le_mul_left _ hd
    apply le_trans (Nat.mul_div_le _ _)
    rw [eq,mul_add,mul_one,mul_add,mul_one]
    omega
  let e := T^[t] y + 1 - a/2^t
  have he : e ≤ t+1 := by
    have h₂ := Nat.lt_mul_div_succ a hd
    have h₃ : T^[t] y < a/2^t+1+t := by
      apply Nat.lt_of_mul_lt_mul_left (a:=2^t)
      have h₄ : 3^oddCount T y t*y ≤ a := by rw [eq,mul_add]; omega
      rw [mul_add (2^t) (_+1)]
      omega
    unfold e
    omega
  have m := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (by omega : t+s ≤ 64*L+t)).trans safe
  exact good t _ e s ht (count_le _ _) he hs hu m _ (Nat.add_sub_of_le h₁)

def Regular (y t : ℕ) : Prop :=
  Valley y t ∧ 12*t ≤ 25 * oddCount T y t ∧ 25 * oddCount T y t ≤ 13*t

/-- From a regular record before crossing, the least score in the next
window is another regular record at least one tenth of a window away. -/
lemma advance {L v y t : ℕ} (good : Typical L v) (hy : y+1 = 3^(64*L)*v)
    (reg : Regular y t) (hL : 0 < L) (ht : t ≤ 640*L)
    (safe : 2^(64*L+t) ≤ 3^(64*L+oddCount T y t)) :
    ∃ j : ℕ, t < j ∧ j ≤ t+L ∧ Regular y j := by
  obtain ⟨valley,a,b⟩ := reg
  have f := local_count good hy valley ht safe
  have h := (f L (by omega) le_rfl).2
  obtain ⟨j,hj,min⟩ := (Icc t (t+L)).exists_min_image (score y)
    ⟨t,mem_Icc.mpr ⟨le_rfl,by omega⟩⟩
  obtain ⟨hj₁,hj₂⟩ := mem_Icc.mp hj
  have bound := min (t+L) (mem_Icc.mpr ⟨by omega,le_rfl⟩)
  have less : 5 * score y j + 3 * (L:ℤ) ≤ 5 * score y t := by
    unfold score at bound ⊢
    rw [add_count] at bound
    omega
  have len : L ≤ 10*(j-t) ∧ t < j := by
    unfold score at less
    have ac := count_mono y hj₁
    omega
  refine ⟨j,len.2,hj₂,?_,?_⟩
  · intro i hi
    by_cases hit : i ≤ t
    · exact le_trans (by omega : score y j ≤ score y t) (valley i hit)
    · exact min i (mem_Icc.mpr ⟨by omega,hi.trans hj₂⟩)
  · have g := f (j-t) len.1 (by omega)
    have c := add_count y t (j-t)
    rw [Nat.add_sub_of_le hj₁] at c
    omega

lemma cover {L v y : ℕ} (good : Typical L v) (hy : y+1 = 3^(64*L)*v) (hL : 0 < L)
    (t : ℕ) (ht : t ≤ 640*L)
    (safe : ∀ i < t, 2^(64*L+i) ≤ 3^(64*L+oddCount T y i)) :
    12*t ≤ 25 * oddCount T y t + 12*L ∧ 25 * oddCount T y t ≤ 13*t+25*L := by
  classical
  by_cases h : t = 0
  · simp [h,oddCount]
  let U := (range t).filter (Regular y)
  have z : 0 ∈ U := by
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_,by simp [oddCount]⟩
    intro i hi
    rw [show i = 0 by omega]
  have ne : U.Nonempty := ⟨0,z⟩
  let i := U.max' ne
  have hi : i ∈ U := max'_mem U ne
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hi
  have hit := mem_range.mp h₁
  obtain ⟨j,hij,hj,rj⟩ := advance good hy h₂ hL (by omega) (safe i hit)
  have tj : t ≤ j := by
    by_contra! h'
    have a : j ≤ i := le_max' U j (mem_filter.mpr ⟨mem_range.mpr h',rj⟩)
    omega
  have a := count_mono y hit.le
  have b := count_mono y tj
  obtain ⟨_,lo,_⟩ := h₂
  obtain ⟨_,_,up⟩ := rj
  omega

lemma crossing {L v y : ℕ} (good : Typical L v) (hy : y+1 = 3^(64*L)*v) (hL : 12 < L) :
    ∃ t : ℕ, 152*L < t ∧ t ≤ 223*L ∧ 3^(64*L+oddCount T y t) < 2^(64*L+t) ∧
      ∀ i < t, 2^(64*L+i) ≤ 3^(64*L+oddCount T y i) := by
  have ex : ∃ t : ℕ, t ≤ 223*L ∧ 3^(64*L+oddCount T y t) < 2^(64*L+t) := by
    by_contra! h
    have h₁ := (cover good hy (by omega) (223*L) (by omega) (fun i hi => h i hi.le)).2
    have h₂ : 65 * (64*L+oddCount T y (223*L)) ≤ 41 * (64*L+223*L-1) := by omega
    exact (h _ le_rfl).not_gt ((late h₂).trans_lt (Nat.pow_lt_pow_right (by decide) (by omega)))
  let t := Nat.find ex
  have ⟨ht,drop⟩ := Nat.find_spec ex
  have safe : ∀ i < t, 2^(64*L+i) ≤ 3^(64*L+oddCount T y i) := by
    intro i hi
    exact le_of_not_gt fun contra => Nat.find_min ex hi ⟨by change i < Nat.find ex at hi; omega,contra⟩
  have h₁ := (cover good hy (by omega) t (by omega) safe).1
  refine ⟨t,?_,ht,drop,safe⟩
  by_contra! early
  change 3^(64*L+oddCount T y t) < 2^(64*L+t) at drop
  exact drop.not_ge (high (by omega))

lemma initial {A v n : ℕ} (eq : n+1 = 2^A*v) (i : ℕ) (hi : i ≤ A) :
    oddCount T n i = i ∧ T^[i] n + 1 = 2^(A-i) * (3^i*v) := by
  induction i with
  | zero => simp [oddCount,eq]
  | succ i ih =>
    obtain ⟨a,b⟩ := ih (by omega)
    rw [show A-i = A-(i+1)+1 by omega,pow_succ',mul_assoc] at b
    have ho : T^[i] n % 2 = 1 := by omega
    refine ⟨by rw [oddCount,a,ho],?_⟩
    rw [Function.iterate_succ_apply',pow_succ' 3]
    have c : 2 * (T (T^[i] n) + 1) = 3 * (T^[i] n + 1) := by
      simp [T,ho]
      omega
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    rw [c,b]
    ring

/-- Polynomial multiplicity along unbounded scales. With X = 2^(72L)
there are at least X^(1/9)/4 distinct inputs below X whose first
coefficient crossing k satisfies 3 log₂ n < k < 4 log₂ n. -/
theorem many : ∃ C : ℕ, ∀ N : ℕ,
    ∃ (L : ℕ) (S : Finset ℕ), N < L ∧ L ≤ C*(N+1) ∧ 2^(8*L-2) ≤ S.card ∧
      ∀ n ∈ S, N ≤ n ∧ 2 ≤ n ∧ 2^(72*L-3) ≤ n ∧ n < 2^(72*L) ∧
        ∃ k : ℕ, 3 ^ oddCount T n k < 2^k ∧
          (∀ j < k, 2^j ≤ 3 ^ oddCount T n j) ∧ n^3 < 2^k ∧ 2^k < n^4 := by
  obtain ⟨C,select⟩ := selection
  refine ⟨C*13,?_⟩
  intro N
  obtain ⟨L,V,hN,size,card,typ⟩ := select (N+12)
  let g := fun v => 2^(64*L)*v - 1
  have eq (v) (hv : v ∈ V) : g v + 1 = 2^(64*L)*v := by
    have hp : 0 < v := lt_of_lt_of_le (by positivity) (typ v hv).1
    exact Nat.sub_add_cancel (show 0 < 2^(64*L)*v by positivity)
  have inj : Set.InjOn g ↑V := by
    intro v hv u hu h
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^(64*L))
    rw [← eq v hv, ← eq u hu,h]
  have cap : L ≤ C*13*(N+1) := size.trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (by omega))
  refine ⟨L,V.image g,by omega,cap,by rw [card_image_of_injOn inj]; exact card,?_⟩
  intro n hn
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hn
  obtain ⟨vb,hb,good⟩ := typ v hv
  have start := eq v hv
  have lo : 2^(72*L-3) ≤ g v := by
    have h := Nat.mul_le_mul_left (2^(64*L)) vb
    rw [← pow_add,show 64*L+(8*L-2) = (72*L-3)+1 by omega,pow_succ] at h
    omega
  have hi : g v < 2^(72*L) := by
    have h := Nat.mul_le_mul_left (2^(64*L)) hb.le
    rw [← pow_add,show 64*L+8*L = 72*L by omega] at h
    omega
  have large : 72*L-3 < g v := Nat.lt_two_pow_self.trans_le lo
  obtain ⟨cnt,hy⟩ := initial start (64*L) le_rfl
  rw [Nat.sub_self,pow_zero,one_mul] at hy
  obtain ⟨t,hl,hu,drop,safe⟩ := crossing good hy (by omega)
  refine ⟨by omega,by omega,lo,hi,64*L+t,?_,?_,?_,?_⟩
  · rw [add_count,cnt]
    exact drop
  · intro j hj
    by_cases small : j ≤ 64*L
    · rw [(initial start j small).1]
      exact Nat.pow_le_pow_left (by decide) _
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 64*L ≤ j)
    rw [add_count,cnt]
    exact safe i (by omega)
  · apply lt_of_le_of_lt (Nat.pow_le_pow_left hi.le 3)
    rw [← pow_mul]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  · apply lt_of_lt_of_le _ (Nat.pow_le_pow_left lo 4)
    rw [← pow_mul]
    exact Nat.pow_lt_pow_right (by decide) (by omega)

/-- Uniform polynomial lower count. No estimate for the size of D is
claimed. The same exponent works for every sufficiently large cutoff. -/
theorem polynomial :
    ∃ D : ℕ, 0 < D ∧ ∀ x : ℕ, 2^D ≤ x →
      ∃ S : Finset ℕ, x ≤ S.card^D ∧ ∀ n ∈ S, 2 ≤ n ∧ n ≤ x ∧
        ∃ k : ℕ, 3 ^ oddCount T n k < 2^k ∧
          (∀ j < k, 2^j ≤ 3 ^ oddCount T n j) ∧ n^3 < 2^k ∧ 2^k < n^4 := by
  obtain ⟨C,make⟩ := many
  let D := 72*C+1
  have hd : 0 < D := by unfold D; omega
  refine ⟨D,hd,?_⟩
  intro x hx
  let t := Nat.log 2 x
  have dt : D ≤ t := Nat.le_log_of_pow_le (by decide) hx
  have hp : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hq : 1 ≤ t/D := (Nat.le_div_iff_mul_le hd).mpr (by simpa using dt)
  obtain ⟨L,S,lo,hi,num,all⟩ := make (t/D-1)
  rw [Nat.sub_add_cancel hq] at hi
  have l : 72*L ≤ t := by
    calc
      _ ≤ 72*(C*(t/D)) := Nat.mul_le_mul_left _ hi
      _ ≤ D*(t/D) := by
        rw [← mul_assoc]
        exact Nat.mul_le_mul_right _ (by unfold D; omega)
      _ ≤ t := Nat.mul_div_le _ _
  have u : t+1 ≤ (8*L-2)*D := by
    apply le_trans (Nat.lt_mul_div_succ t hd)
    rw [mul_comm D]
    exact Nat.mul_le_mul_right _ (by omega)
  refine ⟨S,?_,?_⟩
  · apply le_trans (Nat.lt_pow_succ_log_self (by decide : 1 < 2) x).le
    apply le_trans (Nat.pow_le_pow_right (by decide) u)
    rw [pow_mul]
    exact Nat.pow_le_pow_left num _
  · intro n hn
    obtain ⟨_,hn',_,small,h⟩ := all n hn
    exact ⟨hn',small.le.trans ((Nat.pow_le_pow_right (by decide) l).trans
      (Nat.pow_log_le_self 2 hp.ne')),h⟩

end Collatz.P.S0154Aux

theorem Collatz.P.S0154 : Collatz.S.S0154 := by
  intro N
  obtain ⟨_,many⟩ := Collatz.P.S0154Aux.many
  obtain ⟨L,S,_,_,card,h⟩ := many N
  obtain ⟨n,hn⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by positivity) card)
  obtain ⟨l,hn',_,_,k,drop,first,large,_⟩ := h n hn
  exact ⟨n,k,l,hn',drop,first,(Nat.pow_le_pow_right (by omega : 0 < n)
    (by decide : 2 ≤ 3)).trans large.le⟩
