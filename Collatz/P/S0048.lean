import Collatz.S.S0048
import Collatz.Known.Sol1
import Collatz.Known.Sol.T004
import Collatz.Known.Sol.T014

/- The sparsity and minimum-coefficient argument is due to Hagazzusa in the
S0048 notes. Blocks of five steps give integer bases 27, 31 and 32. -/
namespace Collatz.P.S0048Aux

open Collatz Collatz.Loop Finset

private abbrev orbit (n i : ℕ) := T^[i] n

/-- At most 31^j starts below 32^j have more than 3j odd steps in 5j steps. -/
private theorem high_count (j : ℕ) :
    ((range (32^j)).filter (fun x => 3*j < oddCount T x (5*j))).card ≤ 31^j := by
  let h := (range (32^j)).filter (fun x => 3*j < oddCount T x (5*j))
  have hw : ∑ x ∈ range (32^j), (2 : ℕ)^(oddCount T x (5*j)) = 243^j := by
    have he := weighted_sum 2 (5*j)
    rw [pow_mul, pow_mul] at he
    norm_num at he
    exact_mod_cast he
  have hscale : h.card * 8^j ≤ (31^j) * 8^j := calc
    _ = ∑ _x ∈ h, 8^j := by simp
    _ ≤ ∑ x ∈ h, (2 : ℕ)^(oddCount T x (5*j)) := by
      apply sum_le_sum
      intro x hx
      have ha := (mem_filter.mp hx).2
      calc 8^j = (2 : ℕ)^(3*j) := by rw [pow_mul]; norm_num
           _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.le_of_lt ha)
    _ ≤ ∑ x ∈ range (32^j), (2 : ℕ)^(oddCount T x (5*j)) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => Nat.zero_le _)
    _ = 243^j := hw
    _ ≤ _ := by rw [← mul_pow]; exact Nat.pow_le_pow_left (by decide) _
  exact Nat.le_of_mul_le_mul_right hscale (by positivity)

private theorem low_endpoint {j x : ℕ} (hx : x < 32^j)
    (ha : oddCount T x (5*j) ≤ 3*j) : T^[5*j] x < 2 * 27^j := by
  let a := oddCount T x (5*j)
  have hpow : 2^(5*j) = 32^j := by rw [pow_mul]; norm_num
  have hc := corr_add_le x (5*j)
  have hf := T003_affine x (5*j)
  rw [hpow] at hc hf
  have hap : 3^a ≤ 27^j := calc
    _ ≤ (3 : ℕ)^(3*j) := Nat.pow_le_pow_right (by decide) ha
    _ = _ := by rw [pow_mul]; norm_num
  have hb : 32^j * T^[5*j] x < 32^j * (2 * 27^j) := calc
    _ = 3^a * x + corr x (5*j) := hf
    _ < 3^a * 32^j + 32^j * 3^a := by
      have hz : 0 < 3^a := by positivity
      have hm := Nat.mul_lt_mul_of_pos_left hx hz
      dsimp [a] at *
      omega
    _ = 32^j * (2 * 3^a) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hap)
  exact Nat.lt_of_mul_lt_mul_left hb

/-- Distinct times have distinct endpoints even after a common forward shift. -/
private theorem occupancy (n : ℕ) (hi : Function.Injective (orbit n)) (j : ℕ)
    (s : Finset ℕ) (hs : ∀ i ∈ s, orbit n i < 32^j) : s.card ≤ 3 * 31^j := by
  let low := fun i => oddCount T (orbit n i) (5*j) ≤ 3*j
  have hl : (s.filter low).card ≤ 2 * 27^j := by
    rw [← card_range (2 * 27^j)]
    apply card_le_card_of_injOn (fun i => orbit n (5*j + i))
    · intro i h
      obtain ⟨his, hai⟩ := mem_filter.mp h
      apply mem_range.mpr
      change T^[5*j + i] n < _
      rw [Function.iterate_add_apply]
      exact low_endpoint (hs i his) hai
    · intro i _ m _ he
      have := hi he
      omega
  have hh : (s.filter (fun i => ¬ low i)).card ≤ 31^j := by
    apply le_trans _ (high_count j)
    apply card_le_card_of_injOn (orbit n) _ hi.injOn
    intro i h
    obtain ⟨his, hai⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_range.mpr (hs i his), Nat.lt_of_not_ge hai⟩
  have hpart := card_filter_add_card_filter_not (s := s) (p := low)
  have hb : (27 : ℕ)^j ≤ 31^j := Nat.pow_le_pow_left (by decide) _
  omega

private noncomputable def recip (n i : ℕ) : ℝ := 1 / (orbit n i : ℝ)

/-- The shell from 32^j to 32^(j+1) costs at most 93 (31/32)^j.
Induct on the number of shells, uniformly over all finite sets of times. -/
private theorem recip_shells (n : ℕ) (hn : 0 < n) (hi : Function.Injective (orbit n)) (j : ℕ)
    (s : Finset ℕ) (hs : ∀ i ∈ s, orbit n i < 32^j) :
    ∑ i ∈ s, recip n i ≤ 3072 * (1 - (31/32 : ℝ)^j) := by
  induction j generalizing s with
  | zero =>
    have he : s = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i his
      have hp := iter_pos hn i
      exact (Nat.not_lt_of_ge hp) (by simpa [orbit] using hs i his)
    simp [he]
  | succ j ih =>
    let p := fun i => orbit n i < 32^j
    let shell := s.filter (fun i => ¬ p i)
    have hl := ih (s.filter p) (fun i his => (mem_filter.mp his).2)
    have hc := occupancy n hi (j+1) shell (fun i his => hs i (mem_filter.mp his).1)
    have hcr : (shell.card : ℝ) ≤ 3 * (31 : ℝ)^(j+1) := by exact_mod_cast hc
    have hcost : ∑ i ∈ shell, recip n i ≤ 93 * (31/32 : ℝ)^j := calc
      _ ≤ ∑ _i ∈ shell, (1 : ℝ)/32^j := by
        apply sum_le_sum
        intro i his
        have hx : 32^j ≤ orbit n i := Nat.le_of_not_gt (mem_filter.mp his).2
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast hx)
      _ = (shell.card : ℝ) * (1 / 32^j) := by simp
      _ ≤ 3 * (31 : ℝ)^(j+1) * (1 / 32^j) := by gcongr
      _ = _ := by rw [div_pow, pow_succ]; ring
    rw [← sum_filter_add_sum_filter_not s p (recip n)]
    rw [pow_succ]
    have hq : 0 ≤ (31/32 : ℝ)^j := by positivity
    change (∑ i ∈ s.filter p, recip n i) + (∑ i ∈ shell, recip n i) ≤ _
    linarith

private theorem recip_prefix (n : ℕ) (hn : 0 < n) (hi : Function.Injective (orbit n)) (k : ℕ) :
    ∑ i ∈ range k, recip n i ≤ 3072 := by
  let M := (range k).sup (orbit n)
  have hs : ∀ i ∈ range k, orbit n i < 32^M := fun i his =>
    lt_of_le_of_lt (le_sup his) (Nat.lt_pow_self (by decide : 1 < 32))
  have h := recip_shells n hn hi M (range k) hs
  have hq : 0 ≤ (31/32 : ℝ)^M := by positivity
  linarith

private noncomputable def coeff (n k : ℕ) : ℝ := (3:ℝ)^(oddCount T n k) / 2^k

private theorem coeff_pos (n k : ℕ) : 0 < coeff n k := by unfold coeff; positivity

/-- Each odd step contributes a multiplicative error at most exp(1/x).
Bounding the positive error this way also works at each even step. -/
private theorem orbit_bound (n : ℕ) (hn : 0 < n) (k : ℕ) :
    (orbit n k : ℝ) ≤ (n * Real.exp (∑ i ∈ range k, recip n i)) * coeff n k := by
  induction k with
  | zero => simp [orbit, coeff, oddCount]
  | succ k ih =>
    let x := orbit n k
    have hx : (0:ℝ) < x := by exact_mod_cast iter_pos hn k
    let g := (3:ℝ)^(x%2)/2
    have hg : 0 ≤ g := by dsimp [g]; positivity
    have hstep : (orbit n (k+1) : ℝ) ≤ ((x:ℝ)+1)*g := by
      have hnat : 2 * T x ≤ (x+1)*3^(x%2) := by
        rcases Nat.mod_two_eq_zero_or_one x with he|ho
        · rw [two_T_even' he, he]; simp
        · rw [two_T_odd' ho, ho]; simp; omega
      have hr : 2 * (T x : ℝ) ≤ ((x:ℝ)+1)*3^(x%2) := by exact_mod_cast hnat
      change ((T^[k+1] n : ℕ) : ℝ) ≤ _
      rw [Function.iterate_succ_apply']
      change (T x : ℝ) ≤ ((x:ℝ)+1)*g
      dsimp only [g]
      linarith
    have hident : (x:ℝ)+1 = x * (recip n k + 1) := by
      change (x:ℝ)+1 = x * (1/(x:ℝ)+1)
      field_simp
      ring
    have hcf : coeff n (k+1) = coeff n k * g := by
      unfold coeff
      rw [oddCount, pow_add, pow_succ]
      dsimp only [g, x, orbit]
      ring
    calc
      _ ≤ ((x:ℝ)+1)*g := hstep
      _ = (x * (recip n k + 1)) * g := by rw [hident]
      _ ≤ (n * Real.exp (∑ i ∈ range k, recip n i) * coeff n k) *
          Real.exp (recip n k) * g := by
        apply mul_le_mul_of_nonneg_right _ hg
        apply mul_le_mul ih (Real.add_one_le_exp _)
        · dsimp [recip]; positivity
        · exact mul_nonneg (by positivity) (coeff_pos n k).le
      _ = _ := by rw [sum_range_succ, Real.exp_add, hcf]; ring

private theorem minimum (n : ℕ) (hn : 0 < n) (hu : ¬ BoundedOrbit n)
    (hi : Function.Injective (orbit n)) : ∃ t, ∀ j, coeff n t ≤ coeff n j := by
  let B : ℝ := n * Real.exp 3072
  have hB : 0 < B := by dsimp [B]; positivity
  obtain ⟨M, hM⟩ := exists_nat_ge B
  obtain ⟨K, hK⟩ := eventually_ge n hu M
  have hevent (j : ℕ) (hj : K ≤ j) : 1 ≤ coeff n j := by
    have he : B ≤ (orbit n j : ℝ) := hM.trans (by exact_mod_cast hK j hj)
    have hs : (orbit n j : ℝ) ≤ B * coeff n j := calc
      _ ≤ _ := orbit_bound n hn j
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (coeff_pos n j).le
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (recip_prefix n hn hi j)) (by positivity)
    exact (le_mul_iff_one_le_right hB).mp (he.trans hs)
  obtain ⟨t, _, ht⟩ := (range (K+1)).exists_min_image (coeff n) ⟨0, by simp⟩
  refine ⟨t, fun j => ?_⟩
  by_cases hj : j < K+1
  · exact ht j (mem_range.mpr hj)
  · have h0 := ht 0 (by simp)
    simp [coeff, oddCount] at h0
    exact h0.trans (hevent j (by omega))

end Collatz.P.S0048Aux

open Collatz Collatz.Loop Collatz.P.S0048Aux in
theorem Collatz.P.S0048 : Collatz.S.S0048 := by
  intro n hn hdiv
  have hu : ¬ BoundedOrbit n := by
    rintro ⟨B, hB⟩
    obtain ⟨j, hj⟩ := hdiv B
    exact hj.not_ge (hB j)
  have hi : Function.Injective (orbit n) := by
    intro i j hij
    rcases lt_trichotomy i j with h|h|h
    · exact (hu (bounded_of_repeat n i j h hij)).elim
    · exact h
    · exact (hu (bounded_of_repeat n j i h hij.symm)).elim
  obtain ⟨t, ht⟩ := minimum n hn hu hi
  refine ⟨t, ?_, fun k => ?_⟩
  · have hp := iter_pos hn t
    by_contra! h
    have he : T^[t] n = 1 := by omega
    have hr : orbit n (2+t) = orbit n t := by
      simp only [orbit, Function.iterate_add_apply, he]
      decide
    have := hi hr
    omega
  · have he : coeff n (t+k) = coeff n t * coeff (T^[t] n) k := by
      unfold coeff
      rw [oddCount_add, pow_add, pow_add]
      ring
    have hmin := ht (t+k)
    rw [he] at hmin
    have h := (le_mul_iff_one_le_right (coeff_pos n t)).mp hmin
    change 1 ≤ (3:ℝ)^(oddCount T (T^[t] n) k) / 2^k at h
    have hs := (le_div_iff₀ (by positivity : (0:ℝ) < 2^k)).mp h
    simp only [one_mul] at hs
    exact_mod_cast hs
