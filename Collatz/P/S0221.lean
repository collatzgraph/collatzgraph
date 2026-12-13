import Collatz.S.S0221
import Collatz.P.S0108
import Collatz.P.S0004
import Collatz.P.S0035
import Collatz.P.S0220
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# An explicit bound on the period from five successive runs

We work with the shortcut map. A run comprises its initial odd entries
and all the halvings up to the start of the next run. In a stretch of
five runs, at least one of the five cuts grows at a controlled rate.
Two of the comparisons use nonconsecutive runs. In particular we compare
a square to a first power across one run and a cube to a first power
across two. The latter requires a separate check against cancellation.

The final estimate combines two bounds. The integer inequality of
S0221 comes from using S0108 at the minimum. For larger run counts
we get 5p < 72 (1.41)^m (15 log₂ p + 1) by the five-run estimate.
Neither argument requires a least period.
-/

namespace Collatz.P.S0221Aux

open Collatz Collatz.Loop

noncomputable def bits (n : ℕ) : ℝ := Real.log n / Real.log 2

theorem bits_le {m n : ℕ} (hm : 0 < m) (h : m ≤ n) : bits m ≤ bits n :=
  div_le_div_of_nonneg_right (Real.log_le_log (by positivity) (by exact_mod_cast h))
    (Real.log_pos (by norm_num)).le

theorem bits_lt {m n : ℕ} (hm : 0 < m) (h : m < n) : bits m < bits n :=
  div_lt_div_of_pos_right (Real.log_lt_log (by positivity) (by exact_mod_cast h))
    (Real.log_pos (by norm_num))

theorem bits_nonneg (n : ℕ) : 0 ≤ bits n := by
  rcases Nat.eq_zero_or_pos n with e | p
  · simp [e,bits]
  · exact le_trans (by simp [bits] : 0 ≤ bits 1) (bits_le (by decide) p)

theorem bits_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) : bits (m*n) = bits m + bits n := by
  unfold bits
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity),add_div]

theorem bits_pow (n i : ℕ) : bits (n^i) = i*bits n := by
  unfold bits
  rw [Nat.cast_pow,Real.log_pow,mul_div_assoc]

@[simp] theorem bits_two (i : ℕ) : bits (2^i) = i := by
  rw [bits_pow,show bits 2=1 from by
    unfold bits
    rw [Nat.cast_ofNat, div_self (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'],mul_one]

theorem log_three : 3/2 ≤ bits 3 ∧ bits 3 ≤ 65/41 := by
  have lo := bits_le (by decide : 0 < 2^3) (by decide : 2^3 ≤ 3^2)
  have hi := bits_le (by decide : 0 < 3^41) (by decide : 3^41 ≤ 2^65)
  rw [bits_two,bits_pow] at lo
  rw [bits_two,bits_pow] at hi
  constructor <;> norm_num at * <;> linarith

theorem halve_bits {e : ℕ} (p : 0 < e) : (e:ℝ) - 1 ≤ bits (2^e-1) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  have le : 2^d ≤ 2^(d+1)-1 := by
    rw [pow_succ]
    have : 0 < 2^d := by positivity
    omega
  have h := bits_le (by positivity) le
  rw [bits_two] at h
  push_cast
  linarith

variable {r s t e f u v w : ℕ}

/-- At a valley x write x+1 = 2^r u. After r odd steps and e
halvings, y+1 = 2^s v. Here y is the next valley. -/
structure Link (r e s u v : ℕ) : Prop where
  ep : 0 < e
  sp : 0 < s
  up : 0 < u
  vp : 0 < v
  path : 3^r*u + (2^e-1) = 2^(e+s)*v

theorem Link.mass (h : Link r e s u v) :
    (e:ℝ)+s+bits v ≤ 65/41*r + bits u + 1 := by
  have eg := h.ep
  have up := h.up
  have vp := h.vp
  have pow : 2 ≤ 2^s := Nat.one_lt_two_pow h.sp.ne'
  have dx : 2^e * 2 ≤ 2^(e+s)*v := by
    rw [pow_add]
    exact (Nat.mul_le_mul_left _ pow).trans (Nat.le_mul_of_pos_right _ vp)
  have main : 2^(e+s)*v ≤ 2^1*(3^r*u) := by have := h.path; omega
  have a := bits_le (by positivity) main
  rw [bits_mul (by positivity) vp,bits_mul (by positivity) (by positivity),bits_two,bits_two,
    bits_mul (by positivity) up,bits_pow,Nat.cast_add,Nat.cast_one] at a
  linarith only [a,mul_le_mul_of_nonneg_left log_three.2 (Nat.cast_nonneg (α:=ℝ) r)]

theorem Link.grow (h : Link r e s u v) :
    (s:ℝ)+bits v ≤ 65/41*r + bits u := by
  have one : (1:ℝ) ≤ e := by exact_mod_cast h.ep
  linarith only [one,h.mass]

theorem plain_odd {x i j z : ℕ} (odd : x%2 = 1) (h : 2^i*x = 2^j*z) : j ≤ i := by
  by_contra! lt
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ j by omega)
  rw [hd, Nat.add_assoc,pow_add,Nat.mul_assoc] at h
  have a := Nat.eq_of_mul_eq_mul_left (by positivity) h
  rw [pow_add,pow_one,Nat.mul_assoc] at a
  omega

theorem valley_det (h : Link r e s u v) (g : Link s f t v w)
    (odd : v%2=1) :
    let U := 3^(r-s)*u
    let V := 3^(s-r)*v
    let M := min (e+s) (f+t)
    2^M ≤ U*2^f ∨ 2^M ≤ V*2^e ∨
      (f+t ≤ e+s ∧ V*(2^e-1) = U*(2^f-1)) := by
  let U := 3^(r-s)*u
  let V := 3^(s-r)*v
  let M := min (e+s) (f+t)
  let A := 2^e-1
  let B := 2^f-1
  let q := 3^(min r s)
  have r3 : 3^r*u = q*U := by
    dsimp [q,U]
    rw [← Nat.mul_assoc,← pow_add,show min r s+(r-s)=r by omega]
  have s3 : 3^s*v = q*V := by
    dsimp [q,V]
    rw [← Nat.mul_assoc,← pow_add,show min r s+(s-r)=s by omega]
  have he : q*U+A = 2^(e+s)*v := by rw [← r3]; exact h.path
  have hf : q*V+B = 2^(f+t)*w := by rw [← s3]; exact g.path
  have m1 : q*U + A ≡ 0 [MOD 2^M] := by
    rw [he,Nat.modEq_zero_iff_dvd]
    exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (min_le_left _ _)) _
  have m2 : q*V + B ≡ 0 [MOD 2^M] := by
    rw [hf,Nat.modEq_zero_iff_dvd]
    exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (min_le_right _ _)) _
  have congr : U*B ≡ V*A [MOD 2^M] := by
    have a := m1.mul_right B
    have b := m2.mul_right A
    rw [Nat.add_mul,zero_mul,Nat.mul_assoc] at a
    rw [Nat.add_mul,zero_mul,Nat.mul_assoc,Nat.mul_comm B A] at b
    exact Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.pow _ _ (by decide : Nat.Coprime 2 3))
      (Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) (a.trans b.symm))
  dsimp only
  by_cases l : 2^M ≤ U*2^f
  · exact Or.inl l
  by_cases m : 2^M ≤ V*2^e
  · exact Or.inr (Or.inl m)
  have same : U*B = V*A := congr.eq_of_lt_of_lt
    (lt_of_le_of_lt (Nat.mul_le_mul_left U (Nat.sub_le _ _)) (lt_of_not_ge l))
    (lt_of_le_of_lt (Nat.mul_le_mul_left V (Nat.sub_le _ _)) (lt_of_not_ge m))
  refine Or.inr (Or.inr ⟨?_,same.symm⟩)
  have rel : 2^(e+s)*(v*B) = 2^(f+t)*(w*A) := by
    rw [← Nat.mul_assoc,← Nat.mul_assoc,← he,← hf,Nat.add_mul,Nat.add_mul,
      Nat.mul_assoc q U,same,Nat.mul_assoc q V,Nat.mul_comm A B]
  apply plain_odd _ rel
  have b : B%2=1 := by
    have fp := g.ep
    obtain ⟨d,ed⟩ := Nat.exists_eq_succ_of_ne_zero fp.ne'
    unfold B
    rw [ed,pow_succ]
    have : 0 < 2^d := by positivity
    omega
  rw [Nat.mul_mod,odd,b]

theorem bits_trim {x y : ℕ} (q : 0 < y) :
    (3:ℝ)/2 * max ((x:ℝ) - r) 0 + bits y ≤ bits (3^(x-r)*y) ∧
    bits (3^(x-r)*y) ≤ (65:ℝ)/41 * max ((x:ℝ) - r) 0 + bits y := by
  have cut : ((x-r : ℕ):ℝ) = max ((x:ℝ)-r) 0 := by
    rcases le_total r x with h | h
    · rw [Nat.cast_sub h,max_eq_left (sub_nonneg.mpr (by exact_mod_cast h))]
    · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,
        max_eq_right (sub_nonpos.mpr (by exact_mod_cast h))]
  rw [bits_mul (by positivity) q,bits_pow,← cut]
  have p : (0:ℝ) ≤ ((x-r:ℕ):ℝ) := by positivity
  constructor <;> linarith only [mul_le_mul_of_nonneg_left log_three.1 p,
    mul_le_mul_of_nonneg_left log_three.2 p]

theorem pair_size {E F U V : ℕ} (hp : 0 < U) (h : 2^(min E F) ≤ U*2^V) :
    min (E:ℝ) F ≤ bits U + V := by
  have a := bits_le (by positivity) h
  rw [bits_two,bits_mul hp (by positivity),bits_two,Nat.cast_min] at a
  exact a

private theorem mixed_even {x y m n : ℕ} (p : x+y ≡ 0 [MOD m]) (hn : Even n) :
    x^n ≡ y^n [MOD m] := by
  have square : x^2 ≡ y^2 [MOD m] := by
    have l := p.mul_right x
    have k := p.mul_right y
    rw [Nat.add_mul,Nat.mul_comm y x,zero_mul] at l
    rw [Nat.add_mul,Nat.add_comm,zero_mul] at k
    rw [sq,sq]
    exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) (l.trans k.symm)
  obtain ⟨k,rfl⟩ := hn
  rw [← two_mul,pow_mul,pow_mul]
  exact square.pow k

private theorem mixed_odd {x y m n : ℕ} (p : x+y ≡ 0 [MOD m]) (hn : Odd n) :
    x^n + y^n ≡ 0 [MOD m] := by
  obtain ⟨k,rfl⟩ := hn
  have q := p.mul_left (y^(2*k))
  rw [Nat.mul_add,mul_zero] at q
  rw [pow_succ,pow_succ]
  exact (((mixed_even p (even_two_mul k)).mul_right x).add_right _).trans q

theorem mixed_power {r e s u v t g z w h a b : ℕ} (A : Link r e s u v) (B : Link t g z w h)
    (ha : Odd a) (hb : Even b) :
    min ((e:ℝ)+s) ((g:ℝ)+z) ≤ 65/41 * max ((a:ℝ)*r - b*t) 0 + a*bits u + b*g + 1 ∨
    min ((e:ℝ)+s) ((g:ℝ)+z) ≤ 65/41 * max ((b:ℝ)*t - a*r) 0 + b*bits w + a*e + 1 := by
  let M := min (e+s) (g+z)
  let X := 2^e-1
  let Y := 2^g-1
  let U := 3^(a*r-b*t)*u^a
  let V := 3^(b*t-a*r)*w^b
  let q := 3^(min (a*r) (b*t))
  have m1 : 3^r*u + X ≡ 0 [MOD 2^M] := by
    rw [A.path,Nat.modEq_zero_iff_dvd]
    exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (min_le_left _ _)) _
  have m2 : 3^t*w + Y ≡ 0 [MOD 2^M] := by
    rw [B.path,Nat.modEq_zero_iff_dvd]
    exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (min_le_right _ _)) _
  have ra : (3^r*u)^a = q*U := by
    dsimp only [q,U]
    rw [mul_pow,← pow_mul,Nat.mul_comm r a,← Nat.mul_assoc,← pow_add,
      show min (a*r) (b*t) + (a*r-b*t) = a*r by omega]
  have tb : (3^t*w)^b = q*V := by
    dsimp only [q,V]
    rw [mul_pow,← pow_mul,Nat.mul_comm t b,← Nat.mul_assoc,← pow_add,
      show min (a*r) (b*t) + (b*t-a*r) = b*t by omega]
  have mod0 : U*Y^b + V*X^a ≡ 0 [MOD 2^M] := by
    have p := (mixed_odd m1 ha).mul_right (Y^b)
    rw [Nat.add_mul,zero_mul,Nat.mul_comm (X^a) (Y^b)] at p
    have c := (((mixed_even m2 hb).mul_right (X^a)).add_left ((3^r*u)^a*Y^b)).trans p
    rw [ra,tb,Nat.mul_assoc q U,Nat.mul_assoc q V,← Nat.mul_add] at c
    apply Nat.ModEq.cancel_left_of_coprime
      (Nat.Coprime.pow M (min (a*r) (b*t)) (by decide : Nat.Coprime 2 3))
    rw [mul_zero]
    exact c
  have up := A.up
  have yp : 0 < Y := Nat.sub_pos_of_lt (Nat.one_lt_two_pow B.ep.ne')
  have posU : 0 < U := by dsimp only [U]; positivity
  have big : 2^M ≤ U*Y^b + V*X^a :=
    Nat.le_of_dvd (by positivity) (Nat.modEq_zero_iff_dvd.mp mod0)
  have bound {c d x i y j : ℕ} (px : 0 < x)
      (l : 2^M ≤ 3^(c-d)*x^i*(2^y-1)^j*2) :
      min ((e:ℝ)+s) ((g:ℝ)+z) ≤ 65/41 * max ((c:ℝ)-d) 0 + i*bits x + j*y + 1 := by
    have l' : 2^M ≤ 3^(c-d)*x^i*2^(j*y+1) := by
      rw [pow_succ,Nat.mul_comm j y,pow_mul,← Nat.mul_assoc]
      exact l.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (Nat.sub_le _ _) _)))
    have p := pair_size (by positivity) l'
    have k := (bits_trim (r:=d) (x:=c) (y:=x^i) (by positivity)).2
    rw [bits_pow] at k
    push_cast at p
    linarith only [p,k]
  rcases le_total (U*Y^b) (V*X^a) with le | le
  · right
    have l := bound (c:=b*t) (d:=a*r) (i:=b) (y:=e) (j:=a) B.up
      (by change 2^M ≤ V*X^a*2; omega)
    push_cast at l
    exact l
  · left
    have l := bound (c:=a*r) (d:=b*t) (i:=a) (y:=g) (j:=b) A.up
      (by change 2^M ≤ U*Y^b*2; omega)
    push_cast at l
    exact l

private theorem cube_odd_factor {x y : ℕ} (hy : y%2 = 1) :
    ∃ D : ℕ, D%2 = 1 ∧ x^3 + y^3 = (x+y)*D := by
  let D := x^2 + y^2 - x*y
  have hD : D + x*y = x^2 + y^2 := by
    apply Nat.sub_add_cancel
    rcases le_total x y with h | h
    · exact (Nat.mul_le_mul_right y h).trans (by rw [← sq]; omega)
    · exact (Nat.mul_le_mul_left x h).trans (by rw [← sq]; omega)
  refine ⟨D, ?_, ?_⟩
  · have p := congrArg (fun n : ℕ => n%2) hD
    rw [Nat.add_mod, Nat.add_mod (x^2), Nat.mul_mod x y, Nat.pow_mod x,
      Nat.pow_mod y, hy] at p
    rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;> rw [hx] at p <;> omega
  · have p : x^3 + y^3 + (x+y)*(x*y) = (x+y)*(x^2+y^2) := by ring
    rw [← hD, Nat.mul_add (x+y) D] at p
    exact Nat.add_right_cancel p

private theorem odd_pow_two_sub_one {k : ℕ} (hk : 0 < k) : (2^k-1)%2 = 1 := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [pow_succ]
  have : 0 < 2^d := by positivity
  omega

theorem cube_against_one {r e s u v t g z w h : ℕ} (A : Link r e s u v) (B : Link t g z w h)
    (odd : v%2=1) (lt : e+s < g+z) :
    (e:ℝ)+s ≤ 65/41 * max (3*(r:ℝ) - t) 0 + 3*bits u + g + 1 ∨
    (e:ℝ)+s ≤ 65/41 * max ((t:ℝ) - 3*r) 0 + bits w + 3*e + 1 := by
  let X := 2^e-1
  let Y := 2^g-1
  let U := 3^(3*r-t)*u^3
  let V := 3^(t-3*r)*w
  let q := 3^(min (3*r) t)
  obtain ⟨D, dodd, cube⟩ := cube_odd_factor (x:=3^r*u) (odd_pow_two_sub_one A.ep)
  have he : q*U + X^3 = 2^(e+s)*(v*D) := by
    have r3 : (3^r*u)^3 = q*U := by
      dsimp only [q,U]
      rw [mul_pow,← pow_mul,Nat.mul_comm r 3,← Nat.mul_assoc,← pow_add,
        show min (3*r) t + (3*r-t) = 3*r by omega]
    rw [← r3, cube, A.path, Nat.mul_assoc]
  have hg : q*V + Y = 2^(g+z)*h := by
    dsimp only [q,V,Y]
    rw [← Nat.mul_assoc,← pow_add,show min (3*r) t + (t-3*r) = t by omega]
    exact B.path
  have congr : U*Y ≡ V*X^3 [MOD 2^(e+s)] := by
    have m1 : q*U + X^3 ≡ 0 [MOD 2^(e+s)] := by
      rw [he,Nat.modEq_zero_iff_dvd]
      exact dvd_mul_right _ _
    have m2 : q*V + Y ≡ 0 [MOD 2^(e+s)] := by
      rw [hg,Nat.modEq_zero_iff_dvd]
      exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 lt.le) _
    have a := m1.mul_right Y
    have b := m2.mul_right (X^3)
    rw [Nat.add_mul,zero_mul,Nat.mul_assoc] at a
    rw [Nat.add_mul,zero_mul,Nat.mul_assoc,Nat.mul_comm Y (X^3)] at b
    exact Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.pow _ _ (by decide : Nat.Coprime 2 3))
      (Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) (a.trans b.symm))
  have big : 2^(e+s) ≤ U*2^g ∨ 2^(e+s) ≤ V*2^(3*e) := by
    by_contra! small
    have same : U*Y = V*X^3 := congr.eq_of_lt_of_lt
      (lt_of_le_of_lt (Nat.mul_le_mul_left U (Nat.sub_le _ _)) small.1)
      (lt_of_le_of_lt (Nat.mul_le_mul_left V (Nat.pow_le_pow_left (Nat.sub_le _ _) 3))
        (by rw [← pow_mul,Nat.mul_comm e 3]; exact small.2))
    have rel : 2^(e+s)*(v*D*Y) = 2^(g+z)*(h*X^3) := by
      rw [← Nat.mul_assoc,← Nat.mul_assoc _ h,← he,← hg,Nat.add_mul,Nat.add_mul,
        Nat.mul_assoc q U,same,Nat.mul_assoc q V,Nat.mul_comm (X^3) Y]
    apply lt.not_ge (plain_odd _ rel)
    rw [Nat.mul_mod, Nat.mul_mod v D, odd, dodd, odd_pow_two_sub_one B.ep]
  rcases big with l | l
  · left
    have up := A.up
    have pos : 0 < U := by dsimp only [U]; positivity
    have p := bits_le (by positivity) l
    rw [bits_two,bits_mul pos (by positivity),bits_two,Nat.cast_add] at p
    have k := (bits_trim (r:=t) (x:=3*r) (y:=u^3) (by positivity)).2
    rw [bits_pow] at k
    push_cast at k
    linarith only [p,k]
  · right
    have wp := B.up
    have pos : 0 < V := by dsimp only [V]; positivity
    have p := bits_le (by positivity) l
    rw [bits_two,bits_mul pos (by positivity),bits_two,Nat.cast_add] at p
    have k := (bits_trim (r:=3*r) (x:=t) wp).2
    push_cast at p k
    linarith only [p,k]

/-! ## Alternatives supplied by two divisibility constraints -/

private def Single (a d u v : ℝ) : Prop :=
  a ≤ u + 65/41*d ∨ a ≤ u ∨ a ≤ v - 65/41*d ∨ a ≤ v

private def Pair (a b d u v : ℝ) : Prop :=
  Single a d u v ∨ Single b d u v

private def Adjacent (r s t e f U V : ℝ) : Prop :=
  Pair (e+s) (f+t) (r-s) (U+f) (V+e) ∨
  (f+t ≤ e+s ∧ V+e-1 ≤ U+f + 65/41*(r-s)) ∨
  (f+t ≤ e+s ∧ V+e-1 ≤ U+f + 3/2*(r-s))

private theorem single_of_max {a d u v : ℝ}
    (h : a ≤ 65/41 * max d 0 + u ∨ a ≤ 65/41 * max (-d) 0 + v) :
    Single a d u v := by
  rcases h with h | h
  · rcases le_total 0 d with p | p
    · rw [max_eq_left p] at h
      exact Or.inl (by linarith)
    · rw [max_eq_right p] at h
      exact Or.inr (Or.inl (by linarith))
  · rcases le_total 0 (-d) with p | p
    · rw [max_eq_left p] at h
      exact Or.inr (Or.inr (Or.inl (by linarith)))
    · rw [max_eq_right p] at h
      exact Or.inr (Or.inr (Or.inr (by linarith)))

private theorem pair_of_max {a b d u v : ℝ}
    (h : min a b ≤ 65/41 * max d 0 + u ∨ min a b ≤ 65/41 * max (-d) 0 + v) :
    Pair a b d u v := by
  rcases le_total a b with p|p
  · rw [min_eq_left p] at h
    exact Or.inl (single_of_max h)
  · rw [min_eq_right p] at h
    exact Or.inr (single_of_max h)

private theorem adjacent (h : Link r e s u v) (g : Link s f t v w) (odd : v%2=1) :
    Adjacent r s t e f (bits u) (bits v) := by
  have up := h.up
  have vp := h.vp
  have a := (bits_trim (r:=s) (x:=r) up).2
  have b := bits_trim (r:=r) (x:=s) vp
  rcases valley_det h g odd with d | d | ⟨d,eq⟩
  · left
    apply pair_of_max
    have l := pair_size (by positivity) d
    rw [Nat.cast_add,Nat.cast_add] at l
    left
    linarith only [l,a]
  · left
    apply pair_of_max
    have l := pair_size (by positivity) d
    rw [Nat.cast_add,Nat.cast_add] at l
    right
    rw [neg_sub]
    linarith only [l,b.2]
  · right
    have ef : (f:ℝ)+t ≤ e+s := by exact_mod_cast d
    have ep : 0 < 2^e-1 := Nat.sub_pos_of_lt (Nat.one_lt_two_pow h.ep.ne')
    have fp : 0 < 2^f-1 := Nat.sub_pos_of_lt (Nat.one_lt_two_pow g.ep.ne')
    have c := congrArg bits eq
    rw [bits_mul (by positivity) ep,bits_mul (by positivity) fp] at c
    have mf := bits_le fp (Nat.sub_le _ _)
    rw [bits_two] at mf
    rcases le_total (r:ℝ) s with l | l
    · rw [max_eq_left (by linarith : 0 ≤ (s:ℝ)-r)] at b
      rw [max_eq_right (by linarith : (r:ℝ)-s ≤ 0)] at a
      exact Or.inr ⟨ef,by linarith only [c,mf,halve_bits h.ep,a,b.1]⟩
    · rw [max_eq_right (by linarith : (s:ℝ)-r ≤ 0)] at b
      rw [max_eq_left (by linarith : 0 ≤ (r:ℝ)-s)] at a
      exact Or.inl ⟨ef,by linarith only [c,mf,halve_bits h.ep,a,b.1]⟩

private theorem powers (A : Link r e s u v) {g z h} (B : Link t g z w h)
    {a b : ℕ} (ha : Odd a) (hb : Even b) :
    Pair ((e:ℝ)+s) ((g:ℝ)+z) ((a:ℝ)*r - b*t)
      (a*bits u + b*g + 1) (b*bits w + a*e + 1) := by
  apply pair_of_max
  rw [neg_sub]
  rcases mixed_power A B ha hb with l|l
  · left; linarith only [l]
  · right; linarith only [l]

private theorem distant_cube {q h z a b : ℕ} (A : Link r e s u v) (B : Link q h z a b)
    (odd : v%2=1) :
    Single ((e:ℝ)+s) ((q:ℝ)-3*r) (bits a+3*e+1) (3*bits u+h+1) ∨
      (h:ℝ)+z ≤ e+s := by
  rcases lt_or_ge (e+s) (h+z) with p|p
  · left
    apply single_of_max
    rw [neg_sub]
    rcases cube_against_one A B odd p with g|g
    · right; linarith only [g]
    · left; linarith only [g]
  · right; exact_mod_cast p


/-! ## Five-run estimate

Suppose none of the first five cuts meets the claimed amortized bound.
Here r,s,t,q,z are successive odd lengths, e,f,g,h are intervening even
lengths, and U,V,W,D are the bit lengths of the odd factors left after
removing the initial powers of two from each valley plus one.
L is the bit length at the first valley with an additive allowance.

The comparisons below retain only the alternatives compatible with the
previous cuts. After the first comparison two cases remain, according
to which term of the determinant supplied the bound. -/

private structure Tight (r s t q z e f g h L U V W D : ℝ) : Prop where
  e1 : 1 ≤ e
  f1 : 1 ≤ f
  g1 : 1 ≤ g
  h1 : 1 ≤ h
  u0 : 0 ≤ U
  v0 : 0 ≤ V
  w0 : 0 ≤ W
  d0 : 0 ≤ D
  big : 1 ≤ L
  tot : r + U + 1 ≤ L
  m : e+s+V ≤ 65/41*r+U+1
  n : f+t+W ≤ 65/41*s+V+1
  o : g+q+D ≤ 65/41*t+W+1
  c1 : (141/100:ℝ)^1 * L < L+24/41*r - 4/5*(e-1)
  c2 : (141/100:ℝ)^2 * L < L+24/41*(r+s) - 4/5*(e+f-2)
  c3 : (141/100:ℝ)^3 * L < L+24/41*(r+s+t) - 4/5*(e+f+g-3)
  c4 : (141/100:ℝ)^4 * L < L+24/41*(r+s+t+q) - 4/5*(e+f+g+h-4)
  c5 : (141/100:ℝ)^5 * L < L+24/41*(r+s+t+q+z) - 4/5*(e+f+g+h-4)

section
variable {r s t q z e f g h L U V W D : ℝ} (B : Tight r s t q z e f g h L U V W D)
include B

private theorem split_initial
    (d : Adjacent r s t e f U V) :
    e+s ≤ V+e ∨ f+t ≤ V+e-65/41*(r-s) := by
  rcases d with ((w1 | w1 | w1 | w1) | (w1 | w1 | w1 | w1)) | ⟨w1,w2⟩ | ⟨w1,w2⟩
  · exfalso; linarith only [B.e1, B.f1, B.u0, B.big, B.tot, B.c2, w1]
  · exfalso; linarith only [B.e1, B.f1, B.big, B.tot, B.c2, w1]
  · exfalso; linarith only [B.e1, B.f1, B.v0, B.tot, B.m, B.c1, B.c2, w1]
  · exact Or.inl w1
  · exfalso; linarith only [B.e1, B.f1, B.g1, B.u0, B.big, B.tot, B.c2, B.c3, w1]
  · exfalso; linarith only [B.e1, B.f1, B.g1, B.u0, B.v0, B.big, B.tot, B.m, B.c3, w1]
  · exact Or.inr w1
  · exfalso; linarith only [B.e1, B.f1, B.g1, B.u0, B.big, B.tot, B.m, B.c3, w1]
  · exfalso; linarith only [B.e1, B.f1, B.g1, B.u0, B.v0, B.tot, B.m, B.c3, w1, w2]
  · exfalso; linarith only [B.e1, B.f1, B.g1, B.u0, B.v0, B.tot, B.m, B.c3, w1, w2]

private theorem first_skip
    (x1 : e+s ≤ V+e)
    (d : Pair (g+q) (e+s) (t-2*r) (W+2*e+1) (2*U+g+1)) :
    e+s ≤ 2*U+g+1-65/41*(t-2*r) := by
  rcases d with (w1 | w1 | w1 | w1) | (w1 | w1 | w1 | w1)
  · exfalso; linarith only [B.e1, B.f1, B.g1, B.h1, B.u0, B.w0, B.tot, B.m, B.n, B.c2, B.c4, x1, w1]
  · exfalso; linarith only [B.e1, B.f1, B.g1, B.h1, B.u0, B.tot, B.m, B.n, B.c2, B.c4, x1, w1]
  · exfalso; linarith only [B.e1, B.f1, B.g1, B.h1, B.u0, B.big, B.tot, B.m, B.c3, B.c4, x1, w1]
  · exfalso; linarith only [B.e1, B.f1, B.g1, B.h1, B.u0, B.w0, B.big, B.tot, B.m, B.n, B.c4, x1, w1]
  · exfalso; linarith only [B.e1, B.f1, B.u0, B.w0, B.tot, B.m, B.n, B.c2, x1, w1]
  · exfalso; linarith only [B.e1, B.f1, B.g1, B.u0, B.tot, B.m, B.n, B.c2, B.c3, x1, w1]
  · exact w1
  · exfalso; linarith only [B.e1, B.f1, B.u0, B.w0, B.tot, B.m, B.n, B.c2, B.c3, x1, w1]

private theorem first_late
    (x1 : e+s ≤ V+e)
    (x2 : e+s ≤ 2*U+g+1-65/41*(t-2*r))
    (d : Adjacent t q z g h W D) :
    h+z ≤ D+g-65/41*(t-q) := by
  rcases d with ((w1 | w1 | w1 | w1) | (w1 | w1 | w1 | w1)) | ⟨w1,w2⟩ | ⟨w1,w2⟩
  · exfalso; linarith only [B.e1, B.f1, B.g1, B.h1, B.u0, B.big, B.tot, B.m, B.n, B.c4, x1, x2, w1]
  · exfalso; linarith only [B.e1, B.f1, B.g1, B.h1, B.u0, B.big, B.tot, B.m, B.n, B.c4, x1, w1]
  · exfalso; linarith only [B.e1, B.f1, B.g1, B.h1, B.u0, B.tot, B.m, B.n, B.o, B.c3, B.c4, x1, x2, w1]
  · exfalso; linarith only [B.e1, B.f1, B.g1, B.h1, B.u0, B.big, B.tot, B.m, B.n, B.o, B.c4, x1, x2, w1]
  · exfalso; linarith only [B.e1, B.f1, B.g1, B.h1, B.u0, B.big, B.tot, B.m, B.n, B.c4, B.c5, x1, x2, w1]
  · exfalso; linarith only [B.e1, B.f1, B.g1, B.h1, B.u0, B.d0, B.big, B.tot, B.m, B.n, B.o, B.c5, x1, x2, w1]
  · exact w1
  · exfalso; linarith only [B.e1, B.f1, B.g1, B.h1, B.u0, B.big, B.tot, B.m, B.n, B.o, B.c5, x1, x2, w1]
  · exfalso; linarith only [B.e1, B.f1, B.g1, B.h1, B.u0, B.d0, B.tot, B.m, B.n, B.c3, B.c5, x1, x2, w1, w2]
  · exfalso; linarith only [B.e1, B.f1, B.g1, B.h1, B.u0, B.d0, B.tot, B.m, B.n, B.c3, B.c5, x1, x2, w1, w2]

private theorem first_cube
    (x1 : e+s ≤ V+e)
    (x2 : e+s ≤ 2*U+g+1-65/41*(t-2*r))
    (x3 : h+z ≤ D+g-65/41*(t-q))
    (d : Single (e+s) (q-3*r) (D+3*e+1) (3*U+h+1) ∨ h+z ≤ e+s) :
    False := by
  rcases d with (w1 | w1 | w1 | w1) | w1
  · linarith only [B.e1, B.f1, B.g1, B.u0, B.d0, B.tot, B.m, B.n, B.o, B.c2, x1, x2, w1]
  · linarith only [B.e1, B.f1, B.g1, B.h1, B.u0, B.tot, B.m, B.n, B.o, B.c2, B.c5, x1, x2, x3, w1]
  · linarith only [B.e1, B.f1, B.g1, B.h1, B.u0, B.big, B.tot, B.m, B.n, B.o, B.c5, x1, x3, w1]
  · linarith only [B.e1, B.f1, B.g1, B.u0, B.d0, B.tot, B.m, B.n, B.o, B.c3, B.c5, x1, x2, x3, w1]
  · linarith only [B.e1, B.f1, B.g1, B.h1, B.u0, B.d0, B.big, B.tot, B.m, B.n, B.o, B.c5, x1, x2, w1]

private theorem second_cube
    (x1 : f+t ≤ V+e-65/41*(r-s))
    (d : Pair (e+s) (f+t) (3*r-2*s) (3*U+2*f+1) (2*V+3*e+1)) :
    f+t ≤ 2*V+3*e+1-65/41*(3*r-2*s) := by
  rcases d with (w1 | w1 | w1 | w1) | (w1 | w1 | w1 | w1)
  · exfalso; linarith only [B.e1, B.f1, B.g1, B.u0, B.big, B.tot, B.m, B.c3, x1, w1]
  · exfalso; linarith only [B.e1, B.f1, B.g1, B.v0, B.tot, B.m, B.c1, B.c3, x1, w1]
  · exfalso; linarith only [B.e1, B.f1, B.g1, B.v0, B.tot, B.m, B.c1, B.c3, x1, w1]
  · exfalso; linarith only [B.e1, B.f1, B.g1, B.u0, B.v0, B.tot, B.m, B.c3, x1, w1]
  · exfalso; linarith only [B.e1, B.f1, B.g1, B.u0, B.big, B.tot, B.m, B.c3, x1, w1]
  · exfalso; linarith only [B.e1, B.f1, B.g1, B.v0, B.tot, B.m, B.c1, B.c3, x1, w1]
  · exact w1
  · exfalso; linarith only [B.e1, B.f1, B.g1, B.u0, B.v0, B.tot, B.m, B.c3, x1, w1]

private theorem second_far
    (x1 : f+t ≤ V+e-65/41*(r-s))
    (x2 : f+t ≤ 2*V+3*e+1-65/41*(3*r-2*s))
    (d : Single (e+s) (q-3*r) (D+3*e+1) (3*U+h+1) ∨ h+z ≤ e+s) :
    e+s ≤ 3*U+h+1 := by
  rcases d with (w1 | w1 | w1 | w1) | w1
  · exfalso; linarith only [B.e1, B.f1, B.g1, B.v0, B.d0, B.tot, B.m, B.n, B.o, B.c1, B.c3, x1, w1]
  · exfalso; linarith only [B.e1, B.f1, B.g1, B.h1, B.u0, B.v0, B.tot, B.m, B.n, B.o, B.c3, B.c4, x1, w1]
  · exfalso; linarith only [B.e1, B.f1, B.g1, B.h1, B.u0, B.v0, B.tot, B.m, B.c4, x1, x2, w1]
  · exact w1
  · exfalso; linarith only [B.e1, B.f1, B.g1, B.h1, B.u0, B.v0, B.d0, B.tot, B.m, B.n, B.o, B.c5, x1, x2, w1]

private theorem second_skip
    (x1 : f+t ≤ V+e-65/41*(r-s))
    (x3 : e+s ≤ 3*U+h+1)
    (d : Pair (g+q) (e+s) (t-2*r) (W+2*e+1) (2*U+g+1)) :
    False := by
  rcases d with (w1 | w1 | w1 | w1) | (w1 | w1 | w1 | w1)
  · linarith only [B.e1, B.f1, B.g1, B.u0, B.v0, B.tot, B.m, B.n, B.c3, B.c4, x1, x3, w1]
  · linarith only [B.e1, B.f1, B.g1, B.u0, B.v0, B.tot, B.m, B.n, B.c3, B.c4, x1, x3, w1]
  · linarith only [B.e1, B.f1, B.g1, B.h1, B.v0, B.big, B.tot, B.m, B.c3, B.c4, x3, w1]
  · linarith only [B.e1, B.f1, B.g1, B.h1, B.v0, B.big, B.tot, B.m, B.c1, B.c4, x1, w1]
  · linarith only [B.e1, B.f1, B.g1, B.v0, B.d0, B.tot, B.m, B.n, B.o, B.c3, B.c4, x1, x3, w1]
  · linarith only [B.e1, B.f1, B.g1, B.v0, B.d0, B.tot, B.m, B.n, B.o, B.c3, B.c4, x1, x3, w1]
  · linarith only [B.e1, B.f1, B.g1, B.u0, B.d0, B.tot, B.m, B.n, B.o, B.c3, B.c4, x1, x3, w1]
  · linarith only [B.e1, B.f1, B.g1, B.u0, B.v0, B.tot, B.m, B.c3, x1, w1]

private theorem impossible
    (d1 : Adjacent r s t e f U V)
    (cub : Pair (e+s) (f+t) (3*r-2*s) (3*U+2*f+1) (2*V+3*e+1))
    (skip : Pair (g+q) (e+s) (t-2*r) (W+2*e+1) (2*U+g+1))
    (d3 : Adjacent t q z g h W D)
    (diag : Single (e+s) (q-3*r) (D+3*e+1) (3*U+h+1) ∨ h+z ≤ e+s) : False := by
  rcases split_initial B d1 with x | x
  · have y := first_skip B x skip
    exact first_cube B x y (first_late B x y d3) diag
  · have y := second_cube B x cub
    exact second_skip B x (second_far B x y diag) skip

end

/-! ## Decomposition at a change from even to odd -/

def sw (n k : ℕ) : ℕ :=
  ((Finset.range k).filter (fun i => T^[i] n % 2 = 0 ∧ T^[i+1] n % 2 = 1)).card

@[simp] theorem sw_zero (n : ℕ) : sw n 0 = 0 := by
  unfold sw
  rw [Finset.range_zero,Finset.filter_empty,Finset.card_empty]

theorem sw_step (n k : ℕ) :
    sw n (k+1) = sw n k + if T^[k] n % 2 = 0 ∧ T^[k+1] n % 2 = 1 then 1 else 0 := by
  unfold sw
  rw [Finset.range_add_one, Finset.filter_insert]
  split
  · rw [Finset.card_insert_of_notMem]
    exact fun h => (Nat.lt_irrefl k) (Finset.mem_range.mp (Finset.mem_filter.mp h).1)
  · simp

theorem step_add (n i j : ℕ) : T^[i+j] n = T^[j] (T^[i] n) := by
  rw [Nat.add_comm, Function.iterate_add_apply]

theorem sw_add (n i j : ℕ) : sw n (i+j) = sw n i + sw (T^[i] n) j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc,sw_step,sw_step (T^[i] n),ih,Nat.add_assoc,
      step_add n i j, Nat.add_assoc, step_add n i (j+1)]


def OddBlock (x r : ℕ) := ∀ j, j < r → T^[j] x % 2 = 1

theorem OddBlock.totals {x r : ℕ} (o : OddBlock x r) :
    oddCount T x r = r ∧ sw x r = 0 ∧
    2^r * (T^[r] x + 1) = 3^r * (x+1) := by
  induction r with
  | zero => simp [oddCount]
  | succ r ih =>
    obtain ⟨a,b,c⟩ := ih (fun i hi => o i (by omega))
    have odd := o r (by omega)
    have step : 2 * (T^[r+1] x+1) = 3*(T^[r] x+1) := by
      rw [Function.iterate_succ_apply']
      simp [T,odd]
      omega
    refine ⟨by rw [oddCount,a,odd], by rw [sw_step,b]; simp [odd],?_⟩
    rw [pow_succ, Nat.mul_assoc, step,Nat.mul_left_comm, c,pow_succ', Nat.mul_assoc]

theorem OddBlock.powers {x r : ℕ} (o : OddBlock x r) :
    2^r ∣ x+1 ∧ 3^r ∣ T^[r] x+1 := by
  have co : Nat.Coprime (2^r) (3^r) := Nat.Coprime.pow _ _ (by decide)
  have eq := o.totals.2.2
  exact ⟨co.dvd_of_dvd_mul_left ⟨_,eq.symm⟩,co.symm.dvd_of_dvd_mul_left ⟨_,eq⟩⟩


/-- If there is no switch and the endpoint is even, a single odd
run is followed by halvings. We include the endpoint only as a test. -/
theorem flat {n j : ℕ} (hn : n%2 = 1) (hj : T^[j] n%2 = 0) (few : sw n j = 0) :
    ∃ r d, 0 < r ∧ j = r+d ∧ OddBlock n r ∧
      T^[r] n = 2^d*T^[j] n ∧ oddCount T n j = r := by
  induction j with
  | zero => rw [Function.iterate_zero_apply] at hj; omega
  | succ j ih =>
    have old : sw n j = 0 := by rw [sw_step] at few; omega
    rcases Nat.mod_two_eq_zero_or_one (T^[j] n) with a | a
    · obtain ⟨r,d,p,b,o,eq,ct⟩ := ih a old
      have ev : 2 * T^[j+1] n = T^[j] n := by
        rw [Function.iterate_succ_apply']
        simp [T,a]; omega
      refine ⟨r,d+1,p,by omega,o,?_,by rw [oddCount,a,ct,Nat.add_zero]⟩
      rw [pow_succ, Nat.mul_assoc,ev,eq]
    · have all : OddBlock n (j+1) := by
        intro i hi
        by_contra! bad
        have z : T^[i] n%2 = 0 := by omega
        have propagate (t : ℕ) (it : i ≤ t) (tj : t ≤ j) : T^[t] n%2 = 0 := by
          induction t, it using Nat.le_induction with
          | base => exact z
          | succ t it ih =>
            have e := ih (by omega)
            have v : sw n (t+1) = 0 := by
              have w := sw_add n (t+1) (j-(t+1))
              rw [Nat.add_sub_of_le tj,old] at w
              omega
            rw [sw_step,e] at v
            split at v <;> omega
        have := propagate j (by omega) le_rfl
        omega
      exact ⟨j+1,0,by omega,rfl,all,by simp,all.totals.1⟩


theorem flat_div {n k : ℕ} (odd : n%2=1) (no : sw n k = 0) :
    2^oddCount T n k ∣ n+1 := by
  rcases Nat.mod_two_eq_zero_or_one (T^[k] n) with a | a
  · obtain ⟨r,_,_,_,run,_,eq⟩ := flat odd a no
    rw [eq]
    exact run.powers.1
  · have run : OddBlock n k := by
      intro i hi
      by_contra! bad
      have z : T^[i] n%2 = 0 := by omega
      have propagate (t : ℕ) (it : i ≤ t) (tj : t ≤ k) : T^[t] n%2 = 0 := by
        induction t, it using Nat.le_induction with
        | base => exact z
        | succ t it ih =>
          have e := ih (by omega)
          have v : sw n (t+1) = 0 := by
            have w := sw_add n (t+1) (k-(t+1))
            rw [Nat.add_sub_of_le tj,no] at w
            omega
          rw [sw_step,e] at v
          split at v <;> omega
      have := propagate k (by omega) le_rfl
      omega
    rw [run.totals.1]
    exact run.powers.1

theorem cut {n k b : ℕ} (p : 0 < b) (enough : b ≤ sw n k) :
    ∃ i, i < k ∧ sw n i + 1 = b ∧ T^[i] n%2=0 ∧ T^[i+1] n%2=1 ∧ sw n (i+1) = b := by
  induction k with
  | zero => rw [sw_zero] at enough; omega
  | succ k ih =>
    by_cases le : b ≤ sw n k
    · obtain ⟨i,h,a⟩ := ih le
      exact ⟨i,by omega,a⟩
    rw [sw_step] at enough
    split at enough
    · rename_i e
      exact ⟨k,by omega,by omega,e.1,e.2,by rw [sw_step,ite_eq_left e]; omega⟩
    · omega

/-- Peel off a complete odd block and the subsequent nonempty
sequence of halvings. The index i includes the last halving. -/
theorem peel {n k : ℕ} (hn : n%2 = 1) (pos : 0 < sw n k) :
    ∃ i r e u, i ≤ k ∧ 0 < r ∧ 0 < e ∧ 0 < u ∧ u%2 = 1 ∧
      n+1 = 2^r*u ∧ 3^r*u + (2^e-1) = 2^e*(T^[i] n+1) ∧ T^[i] n%2 = 1 ∧
      oddCount T n k = r+oddCount T (T^[i] n) (k-i) ∧
      sw n k = 1+sw (T^[i] n) (k-i) := by
  obtain ⟨j,lt,z,hj,next,ct⟩ := cut (by decide : 0 < 1) pos
  have few : sw n j = 0 := by omega
  obtain ⟨r,d,rp,rj,first,route,oc⟩ := flat hn hj few
  obtain ⟨u,hu⟩ := first.powers.1
  have up : 0 < u := Nat.pos_of_ne_zero (by intro h; rw [h,Nat.mul_zero] at hu; omega)
  have peak : T^[r] n + 1 = 3^r*u := by
    have f := first.totals.2.2
    rw [hu,Nat.mul_left_comm (3^r)] at f
    exact Nat.eq_of_mul_eq_mul_left (by positivity) f
  have ev : 2*T^[j+1] n = T^[j] n := by
    rw [Function.iterate_succ_apply']
    simp [T,hj]; omega
  have route' : T^[r] n = 2^(d+1)*T^[j+1] n := by rw [pow_succ,Nat.mul_assoc,ev,route]
  have odd : u%2 = 1 := by
    have ep : T^[r] n%2 = 0 :=
      Nat.mod_eq_zero_of_dvd (by rw [route',pow_succ']; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    have three : 3^r % 2 = 1 := by rw [Nat.pow_mod]; simp
    have eq := congrArg (fun t => t%2) peak
    rw [Nat.mul_mod,three] at eq
    omega
  refine ⟨j+1,r,d+1,u,lt,rp,by omega,up,odd,hu,?_,next,?_,?_⟩
  · rw [← peak,route',Nat.mul_succ]
    have : 0 < 2^(d+1) := by positivity
    omega
  · have a := oddCount_add n (j+1) (k-(j+1))
    rwa [Nat.add_sub_of_le lt,oddCount,oc,hj,Nat.add_zero] at a
  · have a := sw_add n (j+1) (k-(j+1))
    rwa [Nat.add_sub_of_le lt,ct] at a

theorem Link.build {r s e u v y : ℕ} (ep : 0 < e) (sp : 0 < s)
    (up : 0 < u) (a : 3^r*u + (2^e-1) = 2^e*(y+1)) (b : y+1 = 2^s*v) : Link r e s u v :=
  ⟨ep,sp,up,by by_contra! z; rw [show v=0 by omega,Nat.mul_zero] at b; omega,
    by rw [a,b,pow_add,Nat.mul_assoc]⟩

theorem flat_cost {n k : ℕ} (hn : n%2=1) (flat : sw n k = 0) :
    (oddCount T n k : ℝ) ≤ bits (n+1) := by
  have h := bits_le (by positivity) (Nat.le_of_dvd (Nat.succ_pos n) (flat_div hn flat))
  rwa [bits_two] at h

theorem height_loss {n y : ℕ} (ep : 0 < e) (up : 0 < u) (yp : 0 < y)
    (start : n+1 = 2^r*u) (endpt : 3^r*u+(2^e-1) = 2^e*(y+1)) :
    bits (y+1)+e ≤ bits (n+1)+24/41*r+1 := by
  have main : 2^e*(y+1) ≤ 2^1*(3^r*u) := by
    have en := Nat.one_lt_two_pow ep.ne'
    have ht : 2^e ≤ 3^r*u := by
      rw [Nat.mul_succ] at endpt
      have := Nat.le_mul_of_pos_right (2^e) yp
      omega
    omega
  have a := bits_le (by positivity) main
  rw [bits_mul (by positivity) (by positivity),bits_mul (by positivity) (by positivity),
      bits_two,bits_two,bits_mul (by positivity) up,bits_pow,Nat.cast_one] at a
  rw [start,bits_mul (by positivity) up,bits_two]
  linarith only [a,mul_le_mul_of_nonneg_left log_three.2 (Nat.cast_nonneg (α:=ℝ) r)]


/-- The fixed allowance absorbs rounding in the comparisons, including
at the smallest positive starting values. -/
noncomputable def height (x : ℕ) : ℝ := bits (x+1) + 1

lemma height_floor (x : ℕ) : 1 ≤ height x := by
  unfold height
  linarith only [bits_nonneg (x+1)]

private structure Jump (x k y j d a : ℕ) (b : ℝ) : Prop where
  short : j < k
  odd : y%2=1
  len : sw x k = d + sw y j
  cnt : oddCount T x k = a + oddCount T y j
  fall : height y ≤ height x + 24/41*a - b
  free : 0 ≤ b

private theorem Jump.add {x k y j z i d a f g : ℕ} {b c : ℝ}
    (A : Jump x k y j d a b) (B : Jump y j z i f g c) :
    Jump x k z i (d+f) (a+g) (b+c) := by
  refine ⟨B.short.trans A.short,B.odd,?_,?_,?_,add_nonneg A.free B.free⟩
  · rw [A.len,B.len,add_assoc]
  · rw [A.cnt,B.cnt,add_assoc]
  · rw [Nat.cast_add]; linarith only [A.fall,B.fall]

private theorem getRun {x k : ℕ} (odd : x%2=1) (pos : 0 < sw x k) :
    ∃ y j r e u : ℕ, Jump x k y j 1 r ((e:ℝ)-1) ∧ 0 < r ∧ 0 < e ∧ 0 < u ∧ u%2=1 ∧
      x+1 = 2^r*u ∧ 3^r*u+(2^e-1) = 2^e*(y+1) := by
  obtain ⟨i,r,e,u,ik,rp,ep,up,oddU,start,stop,yo,cnt,len⟩ := peel odd pos
  have ip : 0 < i := by
    by_contra! h
    rw [show i=0 by omega, Function.iterate_zero_apply, Nat.sub_zero] at len
    omega
  have e1 : (1:ℝ) ≤ e := by exact_mod_cast ep
  refine ⟨T^[i] x,k-i,r,e,u,⟨by omega,yo,len,cnt,?_,sub_nonneg.mpr e1⟩,
    rp,ep,up,oddU,start,stop⟩
  unfold height
  linarith only [height_loss ep up (by omega : 0 < T^[i] x) start stop]

private def GoodCut (x k : ℕ) : Prop :=
  ∃ y j d a : ℕ, j < k ∧ y%2=1 ∧ sw x k = d + sw y j ∧
    oddCount T x k = a + oddCount T y j ∧
    1/5 * (height x + 24/41*a) + 4/5 * height y ≤ (141/100:ℝ)^d * height x ∧
    height y ≤ height x + 24/41*a

private theorem no_cut {x k y j d a : ℕ} {b : ℝ} (no : ¬ GoodCut x k)
    (w : Jump x k y j d a b) :
    (141/100:ℝ)^d * height x < height x+24/41*a - 4/5*b := by
  by_contra! h
  exact no ⟨y,j,d,a,w.short,w.odd,w.len,w.cnt,by linarith only [w.fall,h],
    by linarith only [w.fall,w.free]⟩

/-- Some cut after at most five complete runs grows slowly enough,
charging one fifth of the odd-step budget at the starting height. -/
private theorem getFive {x k : ℕ} (odd : x%2=1) (many : 5 ≤ sw x k) :
    GoodCut x k := by
  obtain ⟨y₁,j₁,r,e,u,J₁,_,ep,up,_,eq₀,a₁⟩ := getRun odd (by omega : 0 < sw x k)
  have k₁ := J₁.len
  obtain ⟨y₂,j₂,s,f,v,J₂,sp,fp,vp,ov,eq₁,a₂⟩ := getRun J₁.odd (by omega : 0 < sw y₁ j₁)
  have k₂ := J₂.len
  obtain ⟨y₃,j₃,t,g,w,J₃,tp,gp,wp,_,eq₂,a₃⟩ := getRun J₂.odd (by omega : 0 < sw y₂ j₂)
  have k₃ := J₃.len
  obtain ⟨y₄,j₄,q,h,a,J₄,qp,hp,ap,oa,eq₃,a₄⟩ := getRun J₃.odd (by omega : 0 < sw y₃ j₃)
  have k₄ := J₄.len
  obtain ⟨y₅,j₅,z,l,b,J₅,zp,lp,_,_,eq₄,_⟩ := getRun J₄.odd (by omega : 0 < sw y₄ j₄)
  have L₁ := Link.build ep sp up a₁ eq₁
  have L₂ := Link.build fp tp vp a₂ eq₂
  have L₃ := Link.build gp qp wp a₃ eq₃
  have L₄ := Link.build hp zp ap a₄ eq₄
  have cub := powers L₁ L₂ (show Odd 3 from ⟨1,rfl⟩) (show Even 2 from ⟨1,rfl⟩)
  have skip := powers L₃ L₁ (show Odd 1 from ⟨0,rfl⟩) (show Even 2 from ⟨1,rfl⟩)
  norm_num only [Nat.cast_one, Nat.cast_ofNat, one_mul] at cub skip
  by_contra no
  have J₁₂ := J₁.add J₂
  have J₁₃ := J₁₂.add J₃
  have J₁₄ := J₁₃.add J₄
  have c₂ := no_cut no J₁₂
  have c₃ := no_cut no J₁₃
  have c₄ := no_cut no J₁₄
  have c₅ := no_cut no (J₁₄.add J₅)
  simp only [Nat.cast_add] at c₂ c₃ c₄ c₅
  refine impossible (L := height x) ?_ (adjacent L₁ L₂ ov) cub skip
    (adjacent L₃ L₄ oa) (distant_cube L₁ L₄ ov)
  refine ⟨by exact_mod_cast ep,by exact_mod_cast fp,by exact_mod_cast gp,by exact_mod_cast hp,
    bits_nonneg u,bits_nonneg v,bits_nonneg w,bits_nonneg a,height_floor x,?_,
    L₁.mass,L₂.mass,L₃.mass,no_cut no J₁,?_,?_,?_,?_⟩
  · unfold height
    rw [eq₀,bits_mul (by positivity) up,bits_two]
  · linarith only [c₂]
  · linarith only [c₃]
  · linarith only [c₄]
  · have l1 : (1:ℝ) ≤ l := by exact_mod_cast lp
    linarith only [c₅,l1]


/-- A rough bound suffices for a final segment with fewer than five
complete runs. No lower bound on the entries is needed. -/
private theorem coarse {x k : ℕ} (odd : x%2=1) :
    (oddCount T x k : ℝ) ≤ (2^(sw x k+1)-1:ℝ) * height x := by
  induction k using Nat.strong_induction_on generalizing x with
  | _ k ih =>
    by_cases zero : sw x k = 0
    · rw [zero]
      norm_num [height]
      linarith only [flat_cost odd zero]
    obtain ⟨y,j,r,e,u,B,_,_,up,_,eq,_⟩ := getRun odd (by omega : 0 < sw x k)
    have prev := ih j B.short B.odd
    have small : (r:ℝ) ≤ height x := by
      unfold height
      rw [eq, bits_mul (by positivity) up, bits_two]
      linarith only [bits_nonneg u]
    have step : height y ≤ 2 * height x := by
      linarith only [B.fall,B.free,small,height_floor x]
    have nn := sub_nonneg.mpr (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=sw y j + 1))
    rw [B.cnt,Nat.cast_add,B.len,Nat.add_comm 1, pow_succ _ (sw y j+1)]
    linarith only [prev,small,mul_le_mul_of_nonneg_left step nn]

/-- A uniform bound for the number of odd steps of *any* finite
trajectory starting at an odd entry. The change count includes the
last transition if it lands on an odd entry. -/
theorem five_runs (x k : ℕ) (odd : x%2=1) :
    (oddCount T x k : ℝ) + 41/24 * height x ≤
      9 * (141/100:ℝ)^(sw x k) * height x := by
  induction k using Nat.strong_induction_on generalizing x with
  | _ k ih =>
    have hx : 0 ≤ height x := by linarith only [height_floor x]
    by_cases few : sw x k ≤ 4
    · have a : (2:ℝ)^(sw x k+1)-1 + 41/24 ≤ 9 * (141/100:ℝ)^(sw x k) := by
        generalize sw x k = i at *
        interval_cases i <;> norm_num
      linarith only [coarse (k:=k) odd,mul_le_mul_of_nonneg_right a hx]
    obtain ⟨y,j,d,a,jk,yo,len,cnt,front,gr⟩ := getFive odd (show 5 ≤ sw x k by omega)
    have rest := ih j jk y yo
    rw [cnt,Nat.cast_add,len,pow_add]
    have f : 205/24 ≤ 9 * (141/100:ℝ)^(sw y j) :=
      (show (205:ℝ)/24 ≤ 9 by norm_num).trans
        (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num)))
    have order : 0 ≤ (141/100:ℝ)^d * height x - height y := by
      linarith only [gr,front]
    linarith only [rest,front,mul_nonneg (sub_nonneg.mpr f) order]

/-! ## Period bounds -/

open Real

/-- The estimates share a single rotation. All the quantities in the
conclusions except the indicated y are for the original starting point. -/
private theorem cycle_data {x p : ℕ} (hx : 3 ≤ x) (hp : 0 < p) (cy : T^[p] x = x) :
    5*p < 8*oddCount T x p ∧
    ∃ y : ℕ, y < p^15 ∧ x ≤ 2^p*y ∧
      2 ^ oddCount T x p ≤ (y+1) ^ (2 ^ sw x p) ∧
      (oddCount T x p:ℝ) + 41/24*height y ≤ 9*(141/100:ℝ)^(sw x p)*height y := by
  have p2 : 2 ≤ p := by
    by_contra! l
    rw [show p=1 by omega] at cy
    change T x=x at cy
    rw [T] at cy
    split at cy <;> omega
  have d : 5*p < 8*oddCount T x p := by
    by_contra! w
    have := Collatz.P.S0004 x p (by omega) hp cy w
    omega
  obtain ⟨y,hy,cp,low,a,m,v⟩ := Collatz.P.S0220Aux.rotate hx hp cy
  have b := Collatz.P.S0220Aux.minimum_bound Collatz.P.S0035 (show 0<y by omega) p2 cp low
  have odd : y%2=1 := by
    have hi : y ≤ T y := low 1
    unfold T at hi
    split at hi <;> omega
  change sw y p = sw x p at m
  have t := five_runs y p odd
  rw [a,m] at t
  have a₀ : 2 ^ oddCount T y p ≤ (y+1) ^ (2 ^ sw y p) :=
    Collatz.P.S0108 y p hy hp cp
  rw [a,m] at a₀
  exact ⟨d,y,b,v,a₀,t⟩

/-- Two simultaneous, fully explicit restrictions on the length.
The second bound eventually dominates the first. -/
theorem period {x p : ℕ} (hx : 3 ≤ x) (hp : 0 < p) (cy : T^[p] x = x) :
    2 ^ (5*p) < p ^ (120 * 2 ^ sw x p) ∧
    5*(p:ℝ) < 72 * (141/100:ℝ)^(sw x p) * (15*bits p + 1) := by
  obtain ⟨d,y,b,_,q,t⟩ := cycle_data hx hp cy
  have h : y+1 ≤ p^15 := Nat.succ_le_of_lt b
  constructor
  · calc
      2 ^ (5*p) < 2 ^ (8*oddCount T x p) := Nat.pow_lt_pow_right (by decide) d
      _ = (2 ^ oddCount T x p)^8 := by rw [Nat.mul_comm 8, pow_mul]
      _ ≤ ((p^15) ^ (2 ^ sw x p))^8 :=
          Nat.pow_le_pow_left (q.trans (Nat.pow_le_pow_left h _)) _
      _ = p ^ (120 * 2 ^ sw x p) := by
          rw [← pow_mul, ← pow_mul]
          congr 1
          ring
  · have a := bits_le (by omega) h
    rw [bits_pow,Nat.cast_ofNat] at a
    have live : 5*(p:ℝ) < 8*oddCount T x p := by exact_mod_cast d
    have ht : height y ≤ 15*bits p + 1 := add_le_add_left a 1
    linarith only [t,live,height_floor y,
      mul_le_mul_of_nonneg_left ht (show 0 ≤ (141/100:ℝ)^(sw x p) by positivity)]

/-- K counts the odd steps, m counts changes from even to odd. -/
private theorem estimate {y p K m : ℕ} (hk : 0 < K) (hp : p ≤ 2*K) (hy : y < p^15)
    (bound : (K:ℝ) + 41/24 * height y ≤ 9 * (141/100:ℝ)^m * height y) :
    log K ≤ (m:ℝ)*log (141/100) + log 279 + log (1+log K) := by
  have hk' : (1:ℝ) ≤ K := by exact_mod_cast hk
  have kp : 0 ≤ log K := log_nonneg hk'
  have u : (y:ℝ)+1 ≤ (2*K:ℝ)^15 := by
    exact_mod_cast (show y+1 ≤ (2*K)^15 from
      (Nat.succ_le_of_lt hy).trans (Nat.pow_le_pow_left hp _))
  have e := log_le_log (by positivity) u
  rw [log_pow,log_mul (by norm_num) (by positivity)] at e
  have tall : bits (y+1) ≤ 30*(1+log K) := by
    unfold bits
    rw [Nat.cast_add, Nat.cast_one]
    apply (div_le_iff₀ (log_pos (by norm_num : (1:ℝ)<2))).mpr
    norm_num only [Nat.cast_ofNat] at e
    linarith only [e, kp, log_two_gt_d9, mul_le_mul_of_nonneg_right log_two_gt_d9.le kp]
  have u : 9 * height y ≤ 279 * (1+log K) := by
    unfold height
    linarith only [kp,tall]
  have est : (K:ℝ) ≤ (141/100:ℝ)^m * 279 * (1+log K) := by
    linarith only [bound,height_floor y,
      mul_le_mul_of_nonneg_left u (show 0 ≤ (141/100:ℝ)^m by positivity)]
  have z := log_le_log (by positivity) est
  rwa [log_mul (by positivity) (by positivity),log_mul (by positivity) (by norm_num),log_pow] at z


/-- Solve the self-referential bound on log K with a logarithmic
tangent of slope half the available margin. -/
theorem absorption (c : ℝ) (hc : c*log (141/100) < 1) :
    ∃ M : ℕ, ∀ K m : ℕ, 0 < K →
      log K ≤ (m:ℝ)*log (141/100) + log 279 + log (1+log K) →
      (m:ℝ) ≤ c*log K → K ≤ M := by
  let ε := (1-c*log (141/100))/2
  have ep : 0<ε := by unfold ε; linarith
  obtain ⟨M,hM⟩ := exists_nat_gt (exp ((log 279 + ε - log ε)/ε))
  refine ⟨M,fun K m hK est few => ?_⟩
  have a := log_nonneg (show (1:ℝ) ≤ K by exact_mod_cast hK)
  have b := log_le_sub_one_of_pos (show 0 < ε*(1+log K) by positivity)
  rw [log_mul ep.ne' (by positivity)] at b
  have d := log_nonneg (show (1:ℝ) ≤ 141/100 by norm_num)
  have g : log K ≤ (log 279 + ε - log ε)/ε := by
    rw [le_div_iff₀ ep]
    have t : ε+ε = 1-c*log (141/100) := by unfold ε; ring
    linarith only [est,b,mul_le_mul_of_nonneg_right few d,
      congrArg (fun z : ℝ => z*log K) t]
  exact_mod_cast ((log_le_iff_le_exp (by positivity : (0:ℝ)<K)).mp g).trans hM.le

/-- In particular c = 2.91 works. The constant bounding the entries
is independent of the period and the period need not be least. -/
theorem uniform (c : ℝ) (hc : c*log (141/100) < 1) :
    ∃ B : ℕ, ∀ x p : ℕ, 3 ≤ x → 0 < p → T^[p] x = x →
      (sw x p:ℝ) ≤ c*log (oddCount T x p) → x ≤ B := by
  obtain ⟨M,hM⟩ := absorption c hc
  refine ⟨2^(2*M) * (2*M)^15,?_⟩
  intro x p hx hp cy few
  obtain ⟨d,y,b,v,_,t⟩ := cycle_data hx hp cy
  have est := estimate (by omega) (by omega) b t
  have h := hM (oddCount T x p) (sw x p) (by omega) est few
  have pm : p ≤ 2*M := by omega
  exact v.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) pm)
    (b.le.trans (Nat.pow_le_pow_left pm _)))

theorem slope_291 : 291/100*log (141/100) < 1 := by
  have t : log (141/100) < 3436/10000 := by
    apply (log_lt_iff_lt_exp (by norm_num)).mpr
    refine lt_of_lt_of_le ?_ (sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 3436/10000) 7)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  linarith only [t]

end Collatz.P.S0221Aux

theorem Collatz.P.S0221 : Collatz.S.S0221 :=
  fun _ _ hx hp cy => (Collatz.P.S0221Aux.period hx hp cy).1.le
