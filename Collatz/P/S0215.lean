import Collatz.S.S0215

/-!
# Splitting a paradoxical segment without counting a switch twice

Apply the given prefix bound to the two pieces separated by the first
small odd input. If this is an interior cut, the step into that input
is even. Dropping that step from the first piece saves a power of two.
This gives a bound for every switch count m, and even six switches suffice
for the finite-length reduction. Only the statement modules are imported.
-/

namespace Collatz.P.S0215Aux

def switches (x k : ℕ) : ℕ :=
  ((Finset.range k).filter (fun i => T^[i] x % 2 = 0 ∧ T^[i+1] x % 2 = 1)).card

private lemma step (x k : ℕ) :
    switches x (k+1) = switches x k +
      if T^[k] x%2=0 ∧ T^[k+1] x%2=1 then 1 else 0 := by
  unfold switches
  rw [Finset.range_add_one,Finset.filter_insert]
  split
  · rw [Finset.card_insert_of_notMem]
    intro h
    exact Nat.lt_irrefl _ (Finset.mem_range.mp (Finset.mem_filter.mp h).1)
  · simp

private lemma shift (x k l : ℕ) : T^[k+l] x = T^[l] (T^[k] x) := by
  rw [add_comm,Function.iterate_add_apply]

private lemma counts (x k l : ℕ) :
    oddCount T x (k+l) = oddCount T x k + oddCount T (T^[k] x) l ∧
    switches x (k+l) = switches x k + switches (T^[k] x) l := by
  induction l with
  | zero => exact ⟨rfl,rfl⟩
  | succ l ih =>
    rw [← add_assoc]
    constructor
    · rw [oddCount,ih.1,shift x k l,oddCount,add_assoc]
    · rw [step,ih.2,step (T^[k] x),shift x k l,
        add_assoc k l 1,shift x k (l+1),add_assoc]

private lemma growth (x k : ℕ) :
    T^[k] x+1 ≤ (x+1)*2^oddCount T x k ∧
    2^k*T^[k] x ≤ 4^oddCount T x k*x := by
  induction k with
  | zero => simp [oddCount]
  | succ k ih =>
    rw [oddCount,Function.iterate_succ_apply',pow_succ 2 k,mul_assoc]
    generalize T^[k] x = y at *
    rcases Nat.mod_two_eq_zero_or_one y with he|ho
    · rw [he,add_zero,show 2*T y = y by simp [T,he];omega]
      exact ⟨(show T y+1 ≤ y+1 by simp [T,he];omega).trans ih.1,ih.2⟩
    · rw [ho,pow_succ,pow_succ 4,← mul_assoc (x+1)]
      constructor
      · exact (show T y+1 ≤ (y+1)*2 by simp [T,ho];omega).trans (Nat.mul_le_mul_right 2 ih.1)
      · calc
          _ ≤ 2^k*(4*y) := Nat.mul_le_mul_left _ (by simp [T,ho];omega)
          _ = (2^k*y)*4 := by ac_rfl
          _ ≤ (4^oddCount T x k*x)*4 := Nat.mul_le_mul_right 4 ih.2
          _ = _ := by ac_rfl

private lemma cut_cost (u v : ℕ) :
    (1 + 2^(v+1))*2^(u+1)+2^(v+1) ≤ 3*2^(u+1+v)+2 := by
  have a : 1 ≤ 2^u := Nat.two_pow_pos _
  have b : 1 ≤ 2^v := Nat.two_pow_pos _
  rw [pow_add 2 (u+1),pow_succ 2 v,pow_succ 2 u]
  obtain ⟨A,hA⟩ := Nat.exists_eq_add_of_le a
  obtain ⟨B,hB⟩ := Nat.exists_eq_add_of_le b
  rw [hA,hB]
  nlinarith only [Nat.zero_le (A*B)]

/-- The exponent in the height bound grows as 3*2^m+2 even when the
small input occurs deep inside the segment. -/
theorem estimate (tel : Collatz.S.S0114) (n i l : ℕ)
    (rise : n ≤ T^[i+l] n) (oi : T^[i] n%2=1)
    (prev : ∀ t, i=t+1 → T^[t] n%2=0) :
    2^oddCount T n (i+l) ≤ (T^[i] n+1)^(3*2^switches n (i+l)+2) := by
  cases i with
  | zero =>
    rw [zero_add,Function.iterate_zero_apply]
    exact (tel n l).trans (Nat.pow_le_pow_right (by omega)
      (by change 2^(switches n l+1) ≤ _;rw [pow_succ];omega))
  | succ t =>
    let y := T^[t+1] n
    let u := switches n t
    let v := switches y l
    have ev := prev t rfl
    have su : switches n (t+1+l) = u+1+v := by
      rw [(counts _ _ _).2,step n t,ite_eq_left ⟨ev,oi⟩]
    have hb : 2^oddCount T y l ≤ (y+1)^(2^(v+1)) := tel y l
    have hg : n+1 ≤ (y+1)^(1+2^(v+1)) := by
      rw [shift] at rise
      calc
        _ ≤ T^[l] y + 1 := Nat.add_le_add_right rise 1
        _ ≤ (y+1)*2^oddCount T y l := (growth y l).1
        _ ≤ (y+1)*(y+1)^2^(v+1) := Nat.mul_le_mul_left _ hb
        _ = _ := by rw [pow_add (y+1) 1,pow_one]
    rw [(counts _ _ _).1,oddCount,ev,add_zero,pow_add 2,su]
    calc
      _ ≤ ((n+1)^2^(u+1)) * (y+1)^2^(v+1) := Nat.mul_le_mul (tel n t) hb
      _ ≤ ((y+1)^(1+2^(v+1)))^(2^(u+1)) * (y+1)^2^(v+1) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hg _)
      _ = (y+1)^((1+2^(v+1))*2^(u+1)+2^(v+1)) := by rw [← pow_mul,← pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (cut_cost u v)

/-- The all-length dip and prefix bound give an estimate for every switch count. -/
theorem length_bound (dip : Collatz.S.S0070) (tel : Collatz.S.S0114)
    (n k : ℕ) (hn : 0 < n) (hg : 3^oddCount T n k < 2^k)
    (rise : n ≤ T^[k] n) :
    k ≤ 30*(3*2^switches n k+2)*(Nat.log 2 k+1) := by
  classical
  have ex := dip n k hn hg rise
  let i := Nat.find ex
  obtain ⟨hi,ho,small⟩ : i < k ∧ T^[i] n%2=1 ∧ T^[i] n < k^15 := Nat.find_spec ex
  have prev (t : ℕ) (h : i=t+1) : T^[t] n%2=0 := by
    by_contra e
    have lt : T^[t] n < T^[i] n := by
      rw [h,Function.iterate_succ_apply']
      generalize T^[t] n = y at e ⊢
      simp [T,e]
      omega
    exact Nat.find_min ex (show t < i by omega) ⟨by omega,by omega,lt.trans small⟩
  have hbound := estimate tel n i (k-i) (by rwa [Nat.add_sub_of_le hi.le]) ho prev
  rw [Nat.add_sub_of_le hi.le] at hbound
  let C := 3*2^switches n k+2
  have hpower : 2^oddCount T n k ≤ 2^((Nat.log 2 k+1)*15*C) := by
    calc
      _ ≤ (T^[i] n+1)^C := hbound
      _ ≤ (k^15)^C := Nat.pow_le_pow_left small _
      _ ≤ ((2^(Nat.log 2 k+1))^15)^C :=
        Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide) k).le _) _
      _ = _ := by rw [← pow_mul,← pow_mul,← mul_assoc]
  have ha := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpower
  have hprod : 2^k*n ≤ 4^oddCount T n k*n :=
    (Nat.mul_le_mul_left _ rise).trans (growth n k).2
  have le := Nat.le_of_mul_le_mul_right hprod hn
  have hk : k ≤ 2*oddCount T n k := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [pow_mul];exact le
  calc
    _ ≤ 2*((Nat.log 2 k+1)*15*C) := hk.trans (Nat.mul_le_mul_left 2 ha)
    _ = 30*C*(Nat.log 2 k+1) := by ring

private lemma cutoff (k : ℕ) (h : k ≤ 5820*(Nat.log 2 k+1)) : k ≤ 100000 := by
  by_contra! big
  have lower : 2^Nat.log 2 k ≤ k := Nat.pow_log_le_self 2 (by omega)
  have gap (l : ℕ) (hl : 17 ≤ l) : 5820*(l+1) < 2^l := by
    induction l,hl using Nat.le_induction with
    | base => decide
    | succ l _ ih => rw [pow_succ]; omega
  exact (gap _ (by omega : 17 ≤ Nat.log 2 k)).not_ge (lower.trans h)

/-- Six even-to-odd switches still give a bound below the cutoff. -/
theorem six (short : Collatz.S.S0052) (dip : Collatz.S.S0070)
    (tel : Collatz.S.S0114) (n k : ℕ) (hn : 0 < n)
    (hg : 3^oddCount T n k < 2^k) (rise : n ≤ T^[k] n) (hs : switches n k ≤ 6) :
    ∃ i, i < k ∧ T^[i] n%2=1 ∧ T^[i] n ≤ 1500000000 := by
  have h : 2^switches n k ≤ 64 := Nat.pow_le_pow_right (by decide) hs
  refine short n k hn (cutoff k ?_) hg rise
  exact (length_bound dip tel n k hn hg rise).trans (Nat.mul_le_mul_right _ (by omega))

end Collatz.P.S0215Aux

theorem Collatz.P.S0215 : Collatz.S.S0215 := by
  intro short dip tel n k hn hg rise hs
  exact Collatz.P.S0215Aux.six short dip tel n k hn hg rise (hs.trans (by decide))
