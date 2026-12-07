import Collatz.S.S0064
import Collatz.Known.Sol.T004

namespace Collatz.P.S0064Aux

/-- Choose the time at which the least value of a tail occurs. -/
private theorem tail_min (f : ℕ → ℕ) (b : ℕ) :
    ∃ t, b ≤ t ∧ ∀ u, b ≤ u → f t ≤ f u := by
  classical
  have hex : ∃ v : ℕ, ∃ t, b ≤ t ∧ f t = v := ⟨f b, b, le_rfl, rfl⟩
  obtain ⟨t, ht, he⟩ := Nat.find_spec hex
  exact ⟨t, ht, fun u hu => he ▸ Nat.find_min' hex ⟨u, hu, rfl⟩⟩

end Collatz.P.S0064Aux

open Collatz Collatz.Loop Collatz.P.S0064Aux in
theorem Collatz.P.S0064 : Collatz.S.S0064 := by
  classical
  intro n _ hdiv
  let f := fun i : ℕ => T^[i] n
  have hu : ¬ BoundedOrbit n := by
    rintro ⟨B, hB⟩
    obtain ⟨j, hj⟩ := hdiv B
    exact hj.not_ge (hB j)
  have hinj : Function.Injective f := by
    intro i j he
    rcases lt_trichotomy i j with h|h|h
    · exact (hu (bounded_of_repeat n i j h he)).elim
    · exact h
    · exact (hu (bounded_of_repeat n j i h he.symm)).elim
  choose m hm hmin using tail_min f
  let t : ℕ → ℕ := Nat.rec (m 0) (fun _ prev => m (prev+1))
  have hsucc (i : ℕ) : t (i+1) = m (t i + 1) := rfl
  have hmono : StrictMono t := strictMono_nat_of_lt_succ (fun i => hm (t i+1))
  have hfuture (i u : ℕ) (hu' : t i < u) : f (t i) < f u := by
    apply lt_of_le_of_ne _ (fun he => hu'.ne (hinj he))
    cases i with
    | zero => exact hmin 0 u (Nat.zero_le _)
    | succ i => exact hmin (t i+1) u ((hm (t i+1)).trans hu'.le)
  have hstep (j : ℕ) : f (j+1) = T (f j) := Function.iterate_succ_apply' T j n
  refine ⟨t, hmono, fun i => ?_⟩
  have hg := hfuture i (t i+1) (by omega)
  rw [hstep] at hg
  have ho : f (t i) % 2 = 1 := by
    by_contra! h
    have he : f (t i) % 2 = 0 := by omega
    simp [T, he] at hg
    omega
  refine ⟨ho, fun k hk => hfuture i (t i+k) (by omega), ?_, ?_⟩
  · intro u hl hr
    exact lt_of_le_of_ne (hmin (t i+1) u hl) (fun he => hr.ne (hinj he).symm)
  · have h := hmin (t i+1) (t i+1) le_rfl
    rw [hstep, T, if_neg (by omega : ¬ f (t i) % 2 = 0)] at h
    change 2 * f (t (i+1)) ≤ 3 * f (t i) + 1
    rw [hsucc]
    omega
