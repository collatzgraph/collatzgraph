import Collatz.S.S0171
import Collatz.Known.Sol.T015

namespace Collatz.P.S0171Aux

open Collatz.Loop

def Diverges (n : ℕ) : Prop := ∀ B : ℕ, ∃ j, B < T^[j] n

theorem of_reaches {n m : ℕ} (hr : Reaches T n m) (hm : Diverges m) : Diverges n := by
  obtain ⟨i, hi⟩ := hr
  intro B
  obtain ⟨j, hj⟩ := hm B
  exact ⟨j + i, by rw [Function.iterate_add_apply, hi]; exact hj⟩

theorem step {n : ℕ} (hn : Diverges n) : Diverges (T n) := by
  intro B
  obtain ⟨j, hj⟩ := hn (B + n)
  cases j with
  | zero => simp at hj
  | succ j =>
    rw [Function.iterate_succ_apply] at hj
    exact ⟨j, by omega⟩

theorem no_period {n p : ℕ} (hn : Diverges n) (hp : 0 < p) (he : T^[p] n = n) : False := by
  obtain ⟨j, hj⟩ := hn ((Finset.range p).sup fun i => T^[i] n)
  rw [← Nat.mod_add_div j p, Function.iterate_add_apply, iter_period he] at hj
  exact (not_le_of_gt hj) (Finset.le_sup (f := fun i => T^[i] n)
    (Finset.mem_range.mpr (Nat.mod_lt j hp)))

theorem positive {n : ℕ} (hn : Diverges n) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · exact (no_period hn (p := 1) (by decide) (by decide)).elim
  · exact h

/-- Removing factors of two preserves divergence and nondivisibility by three. -/
theorem odd_tail (n : ℕ) (hn : Diverges n) :
    ∃ a, Diverges a ∧ a % 2 = 1 ∧ (n % 3 ≠ 0 → a % 3 ≠ 0) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.mod_two_eq_zero_or_one n with he | ho
    · have hd := two_T_even' he
      have hp := positive hn
      obtain ⟨a, ha, hodd, h3⟩ := ih (T n) (by omega) (step hn)
      exact ⟨a, ha, hodd, fun h => h3 (by omega)⟩
    · exact ⟨n, hn, ho, id⟩

def Good (m : ℕ) : Prop := m % 2 = 1 ∧ m % 3 ≠ 0 ∧ 5 ≤ m ∧ Diverges m

theorem root {n : ℕ} (hn : Diverges n) : ∃ a, Good a := by
  obtain ⟨b, hb, hbo, _⟩ := odd_tail n hn
  have he := two_T_odd' hbo
  obtain ⟨a, ha, hao, h3⟩ := odd_tail (T b) (step hb)
  have ha3 := h3 (by omega)
  have hne : a ≠ 1 := by
    rintro rfl
    exact no_period ha (p := 2) (by decide) (by decide)
  exact ⟨a, hao, ha3, by omega, ha⟩

theorem good_child {m t : ℕ} (hm : Good m) (ht : t ∈ live m) : Good (cn m t) := by
  obtain ⟨_, h3, h5, hd⟩ := hm
  have ho := cn_odd h3 t
  have hc : cn m t % 3 ≠ 0 := by
    rw [cn_mod3]
    exact (Finset.mem_filter.mp ht).2
  have hge := cn_ge h3 h5 t
  exact ⟨ho, hc, by omega, of_reaches (cn_reaches h3 t) hd⟩

theorem no_return {m t : ℕ} (hm : Good m) (hr : Reaches T m (cn m t)) : False := by
  obtain ⟨i, hi⟩ := hr
  have h3 := hm.2.1
  apply no_period hm.2.2.2 (p := j0 m + 2 * t + 1 + i) (by omega)
  rw [Function.iterate_add_apply, hi, Function.iterate_succ_apply, cn_T h3, iterate_T_two_pow]

theorem disjoint_children {X m t u : ℕ} (hm : Good m) (hne : t ≠ u) :
    Disjoint (Anc X (cn m t)) (Anc X (cn m u)) := by
  rw [Finset.disjoint_left]
  intro n ht hu
  obtain ⟨i, hi⟩ := (mem_Anc.mp ht).2
  obtain ⟨j, hj⟩ := (mem_Anc.mp hu).2
  have key : ∀ a b, a ≠ b → Reaches T (cn m a) (cn m b) → False := by
    intro a b hab hr
    have h3 := hm.2.1
    exact no_return hm (pass_through h3 hr (cn_odd h3 b)
      ((cn_strictMono m).injective.ne hab.symm) (cn_ne h3 hm.2.2.1 b))
  exact (comparable hi hj).elim (key t u hne) (key u t hne.symm)

theorem count_children {X m : ℕ} (hm : Good m) (hmX : m ≤ X) :
    ∑ t ∈ live m, (Anc X (cn m t)).card < (Anc X m).card := by
  have hd : (live m : Set ℕ).PairwiseDisjoint (fun t => Anc X (cn m t)) := by
    intro t _ u _ hne
    exact disjoint_children hm hne
  rw [← Finset.card_biUnion hd]
  apply Finset.card_lt_card
  constructor
  · intro n hn
    obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp hn
    obtain ⟨hnX, hr⟩ := mem_Anc.mp ht
    exact mem_Anc.mpr ⟨hnX, reaches_trans hr (cn_reaches hm.2.1 t)⟩
  · intro h
    obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp (h (mem_Anc.mpr ⟨hmX, 0, rfl⟩))
    exact no_return hm (mem_Anc.mp ht).2

/-- T015's weighted induction, with disjointness supplied by nonperiodicity. -/
theorem lower (X : ℕ) : ∀ k m, (Anc X m).card = k → Good m → m ≤ X →
    ∀ y : ℝ, 0 ≤ y → y ^ 3 * (4096 / 3 * m) ≤ X → y ≤ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro m hk hm hmX y hy hyX
  have hcount := count_children hm hmX
  rw [hk] at hcount
  rcases le_or_gt y 1 with hy1 | hy1
  · have hk1 : 1 ≤ k := by omega
    exact hy1.trans (by exact_mod_cast hk1)
  have hmpos : (0 : ℝ) < m := by have := hm.2.2.1; positivity
  have hy3 : 1 < y ^ 3 := one_lt_pow₀ hy1 (by norm_num)
  have hchild : ∀ t ∈ live m, y * q t ≤ (Anc X (cn m t)).card := by
    intro t ht
    have ht6 : t < 6 := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
    have hc : (3 : ℝ) * cn m t < 4 ^ (t + 1) * m := by exact_mod_cast cn_le hm.2.1 t
    have hcX : cn m t ≤ X := by
      have h46 : (4 : ℝ) ^ (t + 1) ≤ 4096 := by
        calc (4 : ℝ) ^ (t + 1) ≤ 4 ^ 6 := pow_le_pow_right₀ (by norm_num) (by omega)
          _ = 4096 := by norm_num
      have hle : (cn m t : ℝ) ≤ X := by
        have h1 := mul_le_mul_of_nonneg_right h46 hmpos.le
        have h2 := mul_le_mul_of_nonneg_right hy3.le (show 0 ≤ 4096 / 3 * (m : ℝ) by positivity)
        linarith
      exact_mod_cast hle
    have hlt : (Anc X (cn m t)).card < k := by
      refine lt_of_le_of_lt ?_ hcount
      exact Finset.single_le_sum (f := fun u => (Anc X (cn m u)).card)
        (fun _ _ => Nat.zero_le _) ht
    refine ih _ hlt (cn m t) rfl (good_child hm ht) hcX (y * q t)
      (mul_nonneg hy (q_nonneg t)) ?_
    have hqc : q t ^ 3 * cn m t ≤ m := by
      have h1 := mul_le_mul_of_nonneg_left hc.le (pow_nonneg (q_nonneg t) 3)
      have h2 := mul_le_mul_of_nonneg_right (q_cube t ht6) hmpos.le
      linarith
    calc (y * q t) ^ 3 * (4096 / 3 * (cn m t : ℝ)) =
          y ^ 3 * (4096 / 3) * (q t ^ 3 * cn m t) := by ring
      _ ≤ y ^ 3 * (4096 / 3) * m := mul_le_mul_of_nonneg_left hqc (by positivity)
      _ = y ^ 3 * (4096 / 3 * m) := by ring
      _ ≤ X := hyX
  calc y = y * 1 := by ring
    _ ≤ y * ∑ t ∈ live m, q t := mul_le_mul_of_nonneg_left (q_sum m) hy
    _ = ∑ t ∈ live m, y * q t := by rw [Finset.mul_sum]
    _ ≤ ∑ t ∈ live m, ((Anc X (cn m t)).card : ℝ) := Finset.sum_le_sum hchild
    _ ≤ k := by exact_mod_cast hcount.le

end Collatz.P.S0171Aux

open Collatz Collatz.Loop Collatz.P.S0171Aux in
theorem Collatz.P.S0171 : Collatz.S.S0171 := by
  intro n0 hn0 hd
  obtain ⟨a, ha⟩ := root hd
  have hap := positive ha.2.2.2
  refine ⟨11000 * a, by positivity, ?_⟩
  intro x hx
  let D := {n : ℕ | 0 < n ∧ n ≤ x ∧ Diverges n}
  let N := D.ncard
  change x ≤ 11000 * a * N ^ 3
  have hfin : D.Finite := (Set.finite_Iic x).subset (fun _ hn => hn.2.1)
  have hpos : 0 < N := (Set.ncard_pos hfin).mpr ⟨n0, hn0, hx, hd⟩
  rcases Nat.lt_or_ge x a with hxa | hax
  · exact le_trans (by omega : x ≤ 11000 * a) (Nat.le_mul_of_pos_right _ (by positivity))
  have hAN : (Anc x a).card ≤ N := by
    rw [← Set.ncard_coe_finset]
    apply Set.ncard_le_ncard _ hfin
    intro n hn
    obtain ⟨hnx, hr⟩ := mem_Anc.mp (Finset.mem_coe.mp hn)
    have hdn := of_reaches hr ha.2.2.2
    exact ⟨positive hdn, hnx, hdn⟩
  by_contra! hcon
  have hc : (11000 : ℝ) * a * N ^ 3 < x := by exact_mod_cast hcon
  have hy : (2 * (N : ℝ)) ^ 3 * (4096 / 3 * a) ≤ x := by
    calc (2 * (N : ℝ)) ^ 3 * (4096 / 3 * a) = (32768 / 3) * a * (N : ℝ) ^ 3 := by ring
      _ ≤ 11000 * a * (N : ℝ) ^ 3 := by gcongr; norm_num
      _ ≤ x := hc.le
  have hlow := lower x _ a rfl ha hax (2 * N) (by positivity) hy
  have hle : ((Anc x a).card : ℝ) ≤ N := by exact_mod_cast hAN
  have hn : (0 : ℝ) < N := by exact_mod_cast hpos
  linarith
