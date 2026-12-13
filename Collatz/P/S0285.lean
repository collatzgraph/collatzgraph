import Collatz.S.S0285
import Collatz.Known.Sol.T015
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Counting a basin through an off-cycle root

Choose an off-cycle ternary unit x ≤ 16p in the component of p. A weighted
inverse tree stopped on (X/2,X] gives the exponent 19/25 there. The tree
does not count repeated laps around p. In particular the result also holds
for the basin of the cycle through 1.
-/

namespace Collatz.P.S0285Aux

-- Two distinct predecessors cannot both lie on cycles.
private theorem side_root_branch {a b : ℕ} (hne : a ≠ b) (heq : T a = T b) :
    (∀ p : ℕ, 0 < p → T^[p] a ≠ a) ∨ (∀ p : ℕ, 0 < p → T^[p] b ≠ b) := by
  by_contra! h
  obtain ⟨⟨p, hp, ha⟩, ⟨q, hq, hb⟩⟩ := h
  have ha' : T^[p * q] a = a := by
    rw [Function.iterate_mul]
    exact Function.iterate_fixed ha q
  have hb' : T^[p * q] b = b := by
    rw [Nat.mul_comm p q, Function.iterate_mul]
    exact Function.iterate_fixed hb p
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos hp hq).ne'
  rw [hk, Function.iterate_succ_apply, heq] at ha'
  rw [hk, Function.iterate_succ_apply] at hb'
  exact hne (ha'.symm.trans hb')

private theorem side_root_pair {m : ℕ} (ho : m % 2 = 1) : T (3 * m + 1) = T m := by
  unfold T
  rw [ite_eq_left (by omega), ite_eq_right (by omega)]

-- Remove factors of two. For an odd multiple of three, use 4n+1 instead:
-- its first image is 2(3n+1), which reaches T n in two more steps.
private theorem side_root_odd (n : ℕ) (hn : 0 < n) :
    ∃ m : ℕ, m % 2 = 1 ∧ m % 3 ≠ 0 ∧ m ≤ 4 * n + 1 ∧
      ∃ i j : ℕ, 2^j ≤ 2*n ∧ T^[i] (T m) = T^[j] n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases he : n % 2 = 0
    · have ht : T n = n / 2 := ite_eq_left he
      obtain ⟨m, ho, h3, hle, i, j, hj, hij⟩ := ih (T n) (by omega) (by omega)
      exact ⟨m, ho, h3, by omega, i, j + 1, by rw [pow_succ]; omega, by rw [Function.iterate_succ_apply, hij]⟩
    by_cases h3 : n % 3 = 0
    · refine ⟨4 * n + 1, by omega, by omega, le_rfl, 2, 1, by norm_num; omega, ?_⟩
      have ht : T (4 * n + 1) = 2 * (3 * n + 1) := by
        unfold T
        rw [ite_eq_right (by omega)]
        omega
      have ht' : T (2 * (3 * n + 1)) = 3 * n + 1 := by
        unfold T
        rw [ite_eq_left (by omega)]
        omega
      change T (T (T (4 * n + 1))) = T n
      rw [ht, ht', side_root_pair (show n % 2 = 1 by omega)]
    · exact ⟨n, by omega, h3, by omega, 0, 1, by norm_num; omega, rfl⟩

theorem side_root (n : ℕ) (hn : 0 < n) :
    ∃ x : ℕ, 0 < x ∧ x ≤ 16 * n ∧ x % 3 ≠ 0 ∧ (∀ p : ℕ, 0 < p → T^[p] x ≠ x) ∧
      ∃ i j : ℕ, 2^j ≤ 2*n ∧ T^[i] x = T^[j] n := by
  obtain ⟨m, ho, h3, hle, i, j, hj, hij⟩ := side_root_odd n hn
  have heq := side_root_pair ho
  rcases side_root_branch (show 3 * m + 1 ≠ m by omega) heq with hp | hp
  · exact ⟨3 * m + 1, by omega, by omega, by omega, hp, i + 1, j, hj,
      by rw [Function.iterate_succ_apply, heq, hij]⟩
  · exact ⟨m, by omega, by omega, h3, hp, i + 1, j, hj,
      by rw [Function.iterate_succ_apply, hij]⟩

end Collatz.P.S0285Aux

namespace Collatz.P.S0285Aux
namespace Canopy

open Collatz.Loop

/-! Positive weights on the units mod 729. Each 17-bit digit is the
weight of one residue, from the least significant digit upwards. The certificate
is checked over the lifts mod 2187 since the inverse odd step divides by 3.
The constants underpay the two ratios 2^(-19/25) and (3/2)^(19/25).
Only the inequalities matter, not how the weights were found. -/
private def digits : ℕ :=
  0x11fe509b18000041aeadef0000336e46f420000935109c640000246122f300000bc7871a5000012b1431f00000211d0a63c000094bb1ed000000ecd0128e000009af4a486000060418f0b00000d6bc195b000005498b1a2000017624e05e0000233305278000039da1ad100000d0c86ba000004c014388200000fb71f21c000121d920cf8000116b21dfd00000bf95cca4000032f71f35c0000578b178000000abce329a00002b9788f4c000096730576400001f6e39d7800017c103d5f00005842454a6000011768f8a8000059b930ff80000b5b223e000000cf2c4e0600005b280e8ec000079cf0a0d000005fba574c000022cec6a7c000069790c0c000002e1e3bfa00000de509d21000010de828f4000019660ba040000709e2891000030c4c1a8d000008d38fd88000069bc8f794000084650f27800009f3c7df60000186d5230800002adb8809c0000433717aa00000f2bc557c00002d17423e8000012812b8dc00008d0d1a9e8000187ec1dde00000ab8cbcda000033fb170d0000057740ef6800008f64280000002fd287654000034a7053e000002099296f800014c023ce2000025198570400001e6219adc000095d82bde00000842a144b00000c2185cd2000031521764c0000c06f0ac900000441a572500003a8eca228000049f088088000042aa3b9d80000b460a81d00001b1704138000028d0940c8000096ed270f0000196621619000008e111602000085158fda40000ccc2161b80000455e53b60000197a8ac180000276385b40000038dd18a90000112de37d100001e7bc26240000167d151a800009b191de680001ad763ba2000009381cd340000346c9fb8000004cad0b958000066b040dc000018e190dbc00006aaf87b50000023b6315a00001ecfe388b00002cc983fd200001b3b292f400007a7738ee00000a05628e3000016f5c8ec600004867105d4000110b60c66000003cd2805e000028cac7d620000938e8aa30000021bd1bb000000b45e56b8000016d9c39fa0000194c095d80000c6bb2453000013fe815c300000abc89f4a00004e180dae00000c53b14ed000006564a9f5000020438f2e4000021e1855e800004317161200000c87257cd0000486242dbc000011c31fb100000c7f71b9c0000118c4222700000fe2566f2000033912ac7000005f110e2300000936633ae00001a740cde0000056ff84a380000243b683480001293c34f7000036df43d260000113011fa0000078882918800009d3e1b390000173084faa00004f41109ec00006f750a6b8000049144e28000024d50735c000049cf89eb800003277353d0000112ae534400000f19432a200001b370ce800000648b38768000193f0133e000008fc4af3600008e63161d4000095ce0e52800006e7a719a0000199e9148e000043ec09d6c0000633e1ffc0000108a8591900006005429f0000012b79e3800000cecf1e1500001d6ee21920000083cc8ff6000035b596e3c0000511a0ae28000095cc2d440000271187580000046e6854540000216134e1000012384484c0000440b86c6e00001352a83f800006721302980000a71813ea00000ccc86bea00002f469d5440000f0530cad00000409a746f000041e2098600000477f09e6c000033d5557600000ca9a760c0000165184b04000032818e07c00008ce51f3b800030d401563000007d15032600006b7591ca00001167c1b61000004e7e41cc000015d08adf2000036ef077280000312811d380001c8ea3b5b00001ffec2a7000001a1c161bc000083741e3f800014e643a9600000d265c57a00002fe41e8580000451c09ba000006c1a2fe1000018338b88200008b8784ed400002aae50568000181c03ce20000264cc3c72000022a12377c000069c64dc900000f1d81e990000116c069660000377114cb400008c3f093a800005402a4660000244b8670600006cb9874140000230a25c680000d4624d9a0000195903e1a000024098a33000008d8e1c9300000bb9a1932000008fc4b4e2000049730f9c400009845149200000623452cb00001ecf0ab6a00001fba852bc00002dd01ded80000f62053900000319b82a700000126e967900000cb6f2460000010dd41b0b00000c554ea4800002e581e0600000706c0e8f800008dcc425e0000245dcabbe0000

def weight (x : ℕ) : ℕ := (digits >>> (17 * (x % 729))) % 131072

def split (x : ℕ) : Prop := x % 9 = 2 ∨ x % 9 = 8
instance (x : ℕ) : Decidable (split x) := by unfold split; infer_instance

def left (x : ℕ) : ℕ := (2*x - 1) / 3

private def entry (x : ℕ) : Bool :=
  decide (x % 3 ≠ 0 → 4500 ≤ weight x ∧ weight x ≤ 100000 ∧
    1000000 * weight x ≤ 590496 * weight (2*x) + if split x then 1360909 * weight (left x) else 0)

private def through : ℕ → Bool
  | 0 => true
  | n+1 => entry n && through n

private theorem valid : through 2187 = true := by decide +kernel

private theorem lookup {N x : ℕ} (h : through N = true) (hx : x < N) : entry x = true := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [through, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hx) with e|l
    · exact e.symm ▸ h.1
    · exact ih h.2 l

theorem local_bound {x : ℕ} (u : x % 3 ≠ 0) :
    4500 ≤ weight x ∧ weight x ≤ 100000 ∧
    1000000 * weight x ≤ 590496 * weight (2*x) + if split x then 1360909 * weight (left x) else 0 := by
  have h := lookup valid (Nat.mod_lt x (by decide : 0 < 2187))
  unfold entry at h
  have w : weight (x%2187) = weight x := by unfold weight; congr 3; omega
  have d : weight (2*(x%2187)) = weight (2*x) := by unfold weight; congr 3; omega
  have s : split (x%2187) ↔ split x := by unfold split; omega
  have e : weight (left (x%2187)) = weight (left x) := by
    have a : left x = left (x%2187) + 729 * (2 * (x/2187)) := by unfold left; omega
    unfold weight
    rw [a, Nat.add_mul_mod_self_left]
  have ha := of_decide_eq_true h (show x % 2187 % 3 ≠ 0 by omega)
  simpa only [w,d,e,s] using ha

end Canopy
end Collatz.P.S0285Aux

namespace Collatz.P.S0285Aux
namespace Canopy

open Collatz.Loop

structure Tree (x : ℕ) : Prop where
  pos : 0 < x
  unit : x % 3 ≠ 0
  free : ∀ p : ℕ, 0 < p → T^[p] x ≠ x

variable {X x y z : ℕ}

theorem Tree.child (h : Tree x) (ty : T y = x) (uy : y % 3 ≠ 0) : Tree y := by
  refine ⟨by omega, uy, ?_⟩
  intro p hp back
  apply h.free p hp
  rw [← ty, ← Function.iterate_succ_apply, Function.iterate_succ_apply', back]

theorem Tree.apart (h : Tree x) (ty : T y = x) : ¬Reaches T x y := by
  rintro ⟨p, e⟩
  exact h.free (p+1) (by omega) (by rw [Function.iterate_succ_apply', e, ty])

theorem Tree.shrink (h : Tree x) (hx : x ≤ X) (ty : T y = x) :
    (Anc X y).card < (Anc X x).card := by
  apply Finset.card_lt_card
  constructor
  · intro a ha
    obtain ⟨hX,r⟩ := mem_Anc.mp ha
    exact mem_Anc.mpr ⟨hX, reaches_trans r ⟨1,ty⟩⟩
  · intro inc
    exact h.apart ty (mem_Anc.mp (inc (mem_Anc.mpr ⟨hx,0,rfl⟩))).2

noncomputable def band (X x : ℕ) : Finset ℕ :=
  (Anc X x).filter fun v => X < 2*v ∧ v%3 ≠ 0

theorem mem_band {v : ℕ} :
    v ∈ band X x ↔ (v ≤ X ∧ Reaches T v x) ∧ X < 2*v ∧ v%3 ≠ 0 := by
  simp only [band, Finset.mem_filter, mem_Anc]

theorem below (ty : T y = x) (X : ℕ) : band X y ⊆ band X x := by
  intro v hv
  obtain ⟨⟨a,b⟩,c⟩ := mem_band.mp hv
  exact mem_band.mpr ⟨⟨a,reaches_trans b ⟨1,ty⟩⟩,c⟩

private theorem one_side (h : Tree x) (ty : T y = x) (tz : T z = x)
    (ne : y ≠ z) : ¬ Reaches T y z := by
  rintro ⟨i,r⟩
  cases i with
  | zero => exact ne r
  | succ i =>
    rw [Function.iterate_succ_apply, ty] at r
    exact h.apart tz ⟨i,r⟩

theorem Tree.fork (h : Tree x) (ty : T y = x) (tz : T z = x)
    (ne : y ≠ z) (X : ℕ) :
    (band X y).card + (band X z).card ≤ (band X x).card := by
  have d : Disjoint (band X y) (band X z) := by
    rw [Finset.disjoint_left]
    intro v hy hz
    obtain ⟨i,a⟩ := (mem_band.mp hy).1.2
    obtain ⟨j,b⟩ := (mem_band.mp hz).1.2
    exact (comparable a b).elim (one_side h ty tz ne) (one_side h tz ty ne.symm)
  rw [← Finset.card_union_of_disjoint d]
  exact Finset.card_le_card (Finset.union_subset (below ty X) (below tz X))

theorem even_edge (x : ℕ) : T (2*x) = x := by
  unfold T
  rw [ite_eq_left (by omega)]
  omega

theorem odd_edge (a : split x) :
    T (left x) = x ∧ left x % 3 ≠ 0 ∧ 3 * left x < 2*x ∧ 2*x ≠ left x := by
  unfold split at a
  unfold T left
  rw [ite_eq_right (by omega)]
  omega

private theorem even_cost {u : ℝ} (a : u^25 * (x:ℝ)^19 ≤ (X:ℝ)^19) :
    (590496 / 1000000 * u)^25 * ((↑(2*x):ℝ))^19 ≤ (X:ℝ)^19 := by
  push_cast
  linarith only [a, show (0:ℝ) ≤ (X:ℝ)^19 by positivity]

private theorem odd_cost {u : ℝ} (hu : 0 ≤ u) (a : u^25 * (x:ℝ)^19 ≤ (X:ℝ)^19) (hy : 3*y < 2*x) :
    (1360909 / 1000000 * u)^25 * (y:ℝ)^19 ≤ (X:ℝ)^19 := by
  have e : 3 * (y:ℝ) ≤ 2*x := by exact_mod_cast hy.le
  have c := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) e 19) (show 0 ≤ u^25 by positivity)
  linarith only [a, c, show (0:ℝ) ≤ (X:ℝ)^19 by positivity]

/-- Stop the inverse construction on first entering (X/2,X]. The induction
parameter is the number of ancestors up to X, so steps towards smaller
integers do not require any assumption on the length of an inverse path. -/
theorem grow (X : ℕ) : ∀ k x, (Anc X x).card = k → Tree x → x ≤ X →
    ∀ u : ℝ, 0 ≤ u → u^25 * (x:ℝ)^19 ≤ (X:ℝ)^19 →
      u * weight x ≤ 200000 * ((band X x).card:ℝ) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro x eq h hx u hu budget
    have ⟨_,hi,rate⟩ := local_bound h.unit
    by_cases leaf : X < 2*x
    · have c : 1 ≤ (band X x).card :=
        Finset.card_pos.mpr ⟨x,mem_band.mpr ⟨⟨hx,0,rfl⟩,leaf,h.unit⟩⟩
      have cx : (X:ℝ) ≤ 2*x := by exact_mod_cast leaf.le
      have small : u ≤ 2 := by
        have x0 := h.pos
        apply le_of_pow_le_pow_left₀ (n:=25) (by decide) (by norm_num)
        apply le_of_mul_le_mul_right _ (show 0 < (x:ℝ)^19 by positivity)
        linarith only [budget,pow_le_pow_left₀ (by positivity) cx 19,
          show (0:ℝ) ≤ (x:ℝ)^19 by positivity]
      have hi' : (weight x:ℝ) ≤ 100000 := by exact_mod_cast hi
      have c' : (1:ℝ) ≤ (band X x).card := by exact_mod_cast c
      linarith only [mul_le_mul small hi' (by positivity) (by norm_num),c']
    have go (y : ℕ) (ty : T y = x) (ey : y ≤ X) (uy : y % 3 ≠ 0) :=
      ih _ ((h.shrink hx ty).trans_eq eq) y rfl (h.child ty uy) ey
    have even := go (2*x) (even_edge x) (by omega) (by have := h.unit; omega)
      _ (by positivity) (even_cost budget)
    by_cases b : split x
    · rw [ite_eq_left b] at rate
      obtain ⟨ty,uy,ly,ne⟩ := odd_edge b
      have odd := go (left x) ty (by omega) uy _ (by positivity) (odd_cost hu budget ly)
      have sum : ((band X (2*x)).card:ℝ) + (band X (left x)).card ≤ (band X x).card := by
        exact_mod_cast h.fork (even_edge x) ty ne X
      have rate' : 1000000 * (weight x:ℝ) ≤ 590496 * weight (2*x) + 1360909 * weight (left x) := by
        exact_mod_cast rate
      linarith only [even,odd,sum,mul_le_mul_of_nonneg_left rate' hu]
    · rw [ite_eq_right b, add_zero] at rate
      have sum : ((band X (2*x)).card:ℝ) ≤ (band X x).card := by
        exact_mod_cast Finset.card_le_card (below (even_edge x) X)
      have rate' : 1000000 * (weight x:ℝ) ≤ 590496 * weight (2*x) := by exact_mod_cast rate
      linarith only [even,sum,mul_le_mul_of_nonneg_left rate' hu]

/-- A full scale of distinct, ternary-unit ancestors, with a uniform constant. -/
theorem scale (h : Tree x) (hx : x ≤ X) :
    X^19 ≤ (45 * (band X x).card)^25 * x^19 := by
  have x0 := h.pos
  let u := (((X:ℝ)^19 / (x:ℝ)^19) ^ ((↑(25:ℕ):ℝ)⁻¹))
  have hu : 0 ≤ u := by unfold u; positivity
  have eq : u^25 * (x:ℝ)^19 = (X:ℝ)^19 := by
    unfold u
    rw [Real.rpow_inv_natCast_pow (by positivity) (by decide : 25 ≠ 0), div_mul_cancel₀ _ (by positivity)]
  have g := grow X _ x rfl h hx u hu eq.le
  have lo : (4500:ℝ) ≤ weight x := by exact_mod_cast (local_bound h.unit).1
  have g' : u ≤ 45 * ((band X x).card:ℝ) := by
    linarith only [g,mul_le_mul_of_nonneg_left lo hu, Nat.cast_nonneg (α:=ℝ) (band X x).card]
  have out := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu g' 25) (show 0 ≤ (x:ℝ)^19 by positivity)
  rw [eq] at out
  exact_mod_cast out

end Canopy
end Collatz.P.S0285Aux

namespace Collatz.P.S0285Aux

open Collatz.Loop Canopy

/-- A uniform bound for any property inherited backwards, provided the
whole forward orbit from p has the property. -/
theorem basin (P : ℕ → Prop) (back : ∀ n m, Reaches T n m → P m → P n)
    {p : ℕ} (hp : 0 < p) (head : ∀ j, P (T^[j] p)) {X : ℕ} (px : p ≤ X) :
    X^19 ≤ (45 * (Set.ncard {n : ℕ | 0 < n ∧ n ≤ X ∧ P n}))^25 * (16*p)^19 := by
  obtain ⟨x,hx,size,unit,free,i,j,_,hit⟩ := side_root p hp
  have tree : Tree x := ⟨hx,unit,free⟩
  have good : P x := back x _ ⟨i,hit⟩ (head j)
  let D := {n : ℕ | 0 < n ∧ n ≤ X ∧ P n}
  have fin : D.Finite := (Set.finite_Iic X).subset (fun _ hn => hn.2.1)
  have pos : 0 < D.ncard := (Set.ncard_pos fin).mpr ⟨p,hp,px,head 0⟩
  by_cases small : x ≤ X
  · have sub : (band X x).card ≤ D.ncard := by
      rw [← Set.ncard_coe_finset]
      apply Set.ncard_le_ncard _ fin
      intro v hv
      obtain ⟨⟨le,re⟩,lo,_⟩ := mem_band.mp (Finset.mem_coe.mp hv)
      exact ⟨by omega,le,back v x re good⟩
    exact (scale tree small).trans (Nat.mul_le_mul
      (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ sub) _) (Nat.pow_le_pow_left size _))
  · exact (Nat.pow_le_pow_left (by omega : X ≤ 16*p) 19).trans
      (Nat.le_mul_of_pos_left _ (show 0 < (45*D.ncard)^25 by positivity))

theorem cube (P : ℕ → Prop) (back : ∀ n m, Reaches T n m → P m → P n)
    {p : ℕ} (hp : 0 < p) (head : ∀ j, P (T^[j] p)) {X : ℕ} (px : p ≤ X) :
    X ≤ 32400*p * (Set.ncard {n : ℕ | 0 < n ∧ n ≤ X ∧ P n})^3 := by
  let D := {n : ℕ | 0 < n ∧ n ≤ X ∧ P n}
  have fin : D.Finite := (Set.finite_Iic X).subset (fun _ hn => hn.2.1)
  have pos : 0 < D.ncard := (Set.ncard_pos fin).mpr ⟨p,hp,px,head 0⟩
  apply (Nat.pow_le_pow_iff_left (by decide : 19 ≠ 0)).mp
  calc
    _ ≤ (45 * D.ncard)^25 * (16*p)^19 := basin P back hp head px
    _ ≤ (45 * D.ncard)^(2*19) * (16*p)^19 :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by positivity) (by decide))
    _ = (32400*p*D.ncard^2)^19 := by
      rw [pow_mul,←mul_pow]; congr 1; ring
    _ ≤ (32400*p*D.ncard^3)^19 := Nat.pow_le_pow_left
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (by decide))) _

theorem periodic {p k : ℕ} (hp : 0 < p) (hk : 0 < k) (per : T^[k] p = p)
    {X : ℕ} (hx : p ≤ X) :
    X ≤ 32400*p * (Set.ncard {n : ℕ | 0 < n ∧ n ≤ X ∧ Reaches T n p})^3 := by
  refine cube (fun n => Reaches T n p) (fun _ _ r s => reaches_trans r s) hp ?_ hx
  intro j
  have b := Nat.le_mul_of_pos_left j hk
  refine ⟨k*j-j,?_⟩
  rw [← Function.iterate_add_apply,Nat.sub_add_cancel b,Function.iterate_mul]
  exact Function.iterate_fixed per j

end Collatz.P.S0285Aux

theorem Collatz.P.S0285 : Collatz.S.S0285 := by
  intro p k hp hk per _
  exact ⟨32400*p,by positivity,fun _ hx => Collatz.P.S0285Aux.periodic hp hk per hx⟩
