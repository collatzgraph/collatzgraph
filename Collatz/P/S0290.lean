import Collatz.S.S0290
import Collatz.Known.Sol.T004

/-!
We keep the same C (increased to at least two). A start equal to X
need never be strictly below X. In this case the entire orbit can be
the final tail, and its minimum is still in the required interval.
-/

namespace Collatz.P.S0290Aux

open Loop

/-- The witness is on the given orbit. The upper bound retains the
integer saving in the last crossing of the threshold. -/
theorem record {n X : ℕ} (lo : 2 ≤ X) (nx : n ≤ X) (div : ¬ BoundedOrbit n) :
    ∃ i, X ≤ T^[i] n ∧ 2*T^[i] n + 2 ≤ 3*X ∧
      (∀ B, ∃ k, B < T^[k] (T^[i] n)) ∧
      (∀ k, T^[i] n ≤ T^[k] (T^[i] n)) := by
  classical
  have h := eventually_ge n div X
  let b := Nat.find h
  have rest : ∀ j, b ≤ j → X ≤ T^[j] n := Nat.find_spec h
  have cap : 2*T^[b] n + 2 ≤ 3*X := by
    cases hb : b with
    | zero => simp only [Function.iterate_zero_apply]; omega
    | succ j =>
      have pre : T^[j] n < X := by
        by_contra! high
        apply Nat.find_min h (show j < b by omega)
        intro i hi
        rcases hi.eq_or_lt with rfl|l
        · exact high
        · exact rest i (by omega)
      rw [Function.iterate_succ_apply']
      have step (v : ℕ) : 2 * T v ≤ 3 * v + 1 := by unfold T; split <;> omega
      have := step (T^[j] n)
      omega
  have values : ∃ m, ∃ i, b ≤ i ∧ T^[i] n = m := ⟨_,b,le_rfl,rfl⟩
  obtain ⟨i,hi,e⟩ := Nat.find_spec values
  have min (j) (hj : b ≤ j) : T^[i] n ≤ T^[j] n :=
    by rw [e]; exact Nat.find_min' values ⟨j,hj,rfl⟩
  refine ⟨i,rest i hi,by have := min b le_rfl; omega,?_,?_⟩
  · intro B
    obtain ⟨j,t⟩ := eventually_ge n div (B+1)
    exact ⟨j,by rw [← Function.iterate_add_apply]; exact t _ (by omega)⟩
  · intro k
    rw [← Function.iterate_add_apply]
    exact min _ (by omega)

/-- No loss in the scale apart from the one-step crossing and the
assumed approximation factor. -/
theorem witness {n r X L : ℕ} (lo : 2 ≤ X) (nx : n ≤ X)
    (div : ¬ BoundedOrbit n) (large : L ≤ X)
    (near : ∀ x, 2 ≤ x → L ≤ x → (∀ B, ∃ k, B < T^[k] x) →
      (∀ k, x ≤ T^[k] x) →
      ∃ s, r * T^[s] x ≤ (r+1) * x ∧ ∀ k, 2^k ≤ 3^oddCount T (T^[s] x) k) :
    ∃ t, X ≤ T^[t] n ∧ 2*r*T^[t] n + 2*(r+1) ≤ 3*(r+1)*X ∧
      ∀ k, 2^k ≤ 3^oddCount T (T^[t] n) k := by
  obtain ⟨i,b,a,unb,min⟩ := record lo nx div
  obtain ⟨s,c,h⟩ := near _ (lo.trans b) (large.trans b) unb min
  refine ⟨s+i,?_⟩
  rw [Function.iterate_add_apply]
  exact ⟨b.trans (min s),by linarith only [c, Nat.mul_le_mul_left (r+1) a],h⟩

end Collatz.P.S0290Aux

theorem Collatz.P.S0290 : Collatz.S.S0290 := by
  rintro ⟨C,near⟩
  refine ⟨max C 2,?_⟩
  intro r hr X hx clean n _ nx
  have a : 2 ≤ X := (le_max_right C 2).trans
    ((Nat.le_mul_of_pos_right _ (by positivity)).trans hx)
  have b : C*r^60 ≤ X := (Nat.mul_le_mul_right _ (le_max_left C 2)).trans hx
  by_contra div
  obtain ⟨t,l,u,h⟩ := Collatz.P.S0290Aux.witness a nx div b (near r hr)
  obtain ⟨k,c⟩ := clean _ l (by omega)
  exact c.not_ge (h k)
