import Collatz.S.S0159
import Collatz.P.S0076

namespace Collatz.P.S0159Aux

open Collatz Collatz.P.S0076Aux
open Classical

private theorem orbit_nonempty (n : ℕ) : ∃ m : ℕ, Reaches T n m :=
  ⟨n, 0, rfl⟩

private noncomputable def minimum (n : ℕ) : ℕ := by
  classical
  exact Nat.find (orbit_nonempty n)

private theorem reaches_minimum (n : ℕ) : Reaches T n (minimum n) := by
  classical
  exact Nat.find_spec (orbit_nonempty n)

private theorem minimum_le (n k : ℕ) : minimum n ≤ T^[k] n := by
  classical
  exact Nat.find_min' (orbit_nonempty n) ⟨k, rfl⟩

private theorem minimum_ge_two (n : ℕ) (hn : 0 < n) (h : ¬ Reaches T n 1) :
    2 ≤ minimum n := by
  obtain ⟨k, hk⟩ := reaches_minimum n
  have hp : 0 < minimum n := hk ▸ iterate_T_pos hn k
  have hne : minimum n ≠ 1 := fun he => h ⟨k, hk.trans he⟩
  omega

private noncomputable def total (x : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 x, (1 : ℝ) / n

private noncomputable def mass (A : ℕ → Prop) (x : ℕ) [DecidablePred A] : ℝ :=
  ∑ n ∈ Finset.Icc 1 x, if A n then (1 : ℝ) / n else 0

private theorem total_nonneg (x : ℕ) : 0 ≤ total x := by
  unfold total
  positivity

private theorem small_minima (hfib : Collatz.S.S0157) (r : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ X : ℕ, ∀ x, X ≤ x →
      mass (fun n => 2 ≤ minimum n ∧ minimum n ≤ r) x ≤ δ * total x := by
  classical
  let w := δ / (r + 1 : ℝ)
  have hw : 0 < w := by dsimp [w]; positivity
  have hc (m : ℕ) : ∃ X : ℕ, 2 ≤ m → ∀ x, X ≤ x →
      mass (fun n => Reaches T n m ∧ ∀ k, m ≤ T^[k] n) x ≤ w * total x := by
    by_cases hm : 2 ≤ m
    · obtain ⟨X, hX⟩ := hfib m hm w hw
      exact ⟨X, fun _ => hX⟩
    · exact ⟨0, fun h => (hm h).elim⟩
  choose cut hcut using hc
  refine ⟨(Finset.Icc 2 r).sup cut, fun x hx => ?_⟩
  have hsplit (n : ℕ) :
      (if 2 ≤ minimum n ∧ minimum n ≤ r then (1 : ℝ) / n else 0) =
        ∑ m ∈ Finset.Icc 2 r, if minimum n = m then (1 : ℝ) / n else 0 := by
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_Icc]
  have hcard : ((Finset.Icc 2 r).card : ℝ) ≤ r + 1 := by
    have hsub : Finset.Icc 2 r ⊆ Finset.range (r + 1) := by
      intro m hm
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hm).2)
    have h := Finset.card_le_card hsub
    rw [Finset.card_range] at h
    exact_mod_cast h
  calc
    mass (fun n => 2 ≤ minimum n ∧ minimum n ≤ r) x =
        ∑ m ∈ Finset.Icc 2 r, mass (fun n => minimum n = m) x := by
      unfold mass
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun n _ => hsplit n)
    _ ≤ ∑ m ∈ Finset.Icc 2 r, w * total x := by
      apply Finset.sum_le_sum
      intro m hm
      have hmx : cut m ≤ x := (Finset.le_sup hm).trans hx
      refine le_trans (Finset.sum_le_sum ?_) (hcut m (Finset.mem_Icc.mp hm).1 x hmx)
      intro n _
      by_cases he : minimum n = m
      · have hf : Reaches T n m ∧ ∀ k, m ≤ T^[k] n :=
          ⟨he ▸ reaches_minimum n, fun k => he ▸ minimum_le n k⟩
        rw [ite_eq_left he, ite_eq_left hf]
      · rw [ite_eq_right he]
        split <;> positivity
    _ = ((Finset.Icc 2 r).card : ℝ) * (w * total x) := by simp
    _ ≤ (r + 1 : ℝ) * (w * total x) :=
      mul_le_mul_of_nonneg_right hcard (mul_nonneg hw.le (total_nonneg x))
    _ = δ * total x := by
      dsimp [w]
      field_simp

end Collatz.P.S0159Aux

open Collatz Collatz.P.S0159Aux in
theorem Collatz.P.S0159 : Collatz.S.S0159 := by
  classical
  intro htao hfib ε hε
  change ∃ X : ℕ, ∀ x, X ≤ x →
    mass (fun n => ¬ Reaches T n 1) x ≤ ε * total x
  by_contra! hbad
  have hhalf : 0 < ε / 2 := by positivity
  choose cut hcut using (fun r => small_minima hfib r (ε / 2) hhalf)
  choose xs hx using (fun r => hbad (max r (cut r)))
  have hex (n : ℕ) : ∃ r, n ≤ xs r :=
    ⟨n, (le_max_left _ _).trans (hx n).1⟩
  let f : ℕ → ℝ := fun n => (Nat.find (hex n) : ℝ)
  have hf (M : ℝ) : ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → M ≤ f N := by
    obtain ⟨r, hr⟩ := exists_nat_ge M
    refine ⟨(Finset.range r).sup xs + 1, fun N hN => hr.trans ?_⟩
    have hle : r ≤ Nat.find (hex N) := by
      by_contra! hh
      have hs : xs (Nat.find (hex N)) ≤ (Finset.range r).sup xs :=
        Finset.le_sup (Finset.mem_range.mpr hh)
      have hv := Nat.find_spec (hex N)
      omega
    dsimp [f]
    exact_mod_cast hle
  obtain ⟨X, htao'⟩ := htao f hf (ε / 2) hhalf
  let x := xs X
  have hX : X ≤ x := (le_max_left _ _).trans (hx X).1
  have hs := hcut X x ((le_max_right _ _).trans (hx X).1)
  have ht : mass (fun n => ∀ k, f n ≤ (T^[k] n : ℝ)) x ≤ (ε / 2) * total x :=
    htao' x hX
  have hcover : mass (fun n => ¬ Reaches T n 1) x ≤
      mass (fun n => 2 ≤ minimum n ∧ minimum n ≤ X) x +
        mass (fun n => ∀ k, f n ≤ (T^[k] n : ℝ)) x := by
    unfold mass
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro n hn
    have hpos := (Finset.mem_Icc.mp hn).1
    have hnx := (Finset.mem_Icc.mp hn).2
    by_cases hreach : Reaches T n 1
    · rw [ite_eq_right (not_not_intro hreach)]
      apply add_nonneg <;> split <;> positivity
    · rw [ite_eq_left hreach]
      by_cases hsmall : minimum n ≤ X
      · rw [ite_eq_left ⟨minimum_ge_two n (by omega) hreach, hsmall⟩]
        apply le_add_of_nonneg_right
        split <;> positivity
      · have hlarge : ∀ k, f n ≤ (T^[k] n : ℝ) := by
          intro k
          have hfind : Nat.find (hex n) ≤ X := Nat.find_min' (hex n) hnx
          have hmin := minimum_le n k
          have hnle : Nat.find (hex n) ≤ T^[k] n := by omega
          dsimp [f]
          exact_mod_cast hnle
        rw [ite_eq_left hlarge]
        apply le_add_of_nonneg_left
        split <;> positivity
  have hle : mass (fun n => ¬ Reaches T n 1) x ≤ ε * total x :=
    hcover.trans (by linarith only [add_le_add hs ht])
  exact (hx X).2.not_ge hle
