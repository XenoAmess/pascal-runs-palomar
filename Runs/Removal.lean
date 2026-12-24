module

public import Runs.Blocks

@[expose] public section

namespace Runs
open Finset

/-- A borrow may start at a nonmaximal digit and end at a positive digit. -/
def BorrowOK (p : ℕ) (D : ℕ → ℕ) (S : Finset ℕ) : Prop :=
  0 ∉ S ∧ ∀ i, (i ∉ S → i+1 ∈ S → D i < p-1) ∧ (i ∈ S → i+1 ∉ S → 0 < D i)

variable {p n M k d : ℕ} {D : ℕ → ℕ} {S T : Finset ℕ}

/-- Remove one borrow without disturbing the prescribed feasible subset. -/
theorem borrow_remove (hS : BorrowOK p D S) (hp : 1 < p) (hT : BorrowOK p D T)
    (hne : ¬ S ⊆ T) :
    ∃ j ∈ S, j ∉ T ∧ BorrowOK p D (S.erase j) := by
  classical
  let U := S \ T
  have hu : U.Nonempty := sdiff_nonempty.mpr hne
  let C := U.filter fun j => ∀ i, i+1 = j → i ∈ S → 0 < D i
  have hc : C.Nonempty := by
    refine ⟨_, mem_filter.mpr ⟨U.min'_mem hu, ?_⟩⟩
    intro i hi his
    have hit : i ∈ T := by
      by_contra ht
      have := U.min'_le i (mem_sdiff.mpr ⟨his, ht⟩)
      omega
    exact (hT.2 i).2 hit (hi.symm ▸ (mem_sdiff.mp (U.min'_mem hu)).2)
  let j := C.max' hc
  obtain ⟨hj, hj'⟩ := mem_filter.mp (C.max'_mem hc)
  obtain ⟨hjs, hjt⟩ := mem_sdiff.mp hj
  refine ⟨j, hjs, hjt, fun hz => hS.1 (mem_of_mem_erase hz), fun i => ⟨?_, ?_⟩⟩
  · intro hi hn
    have hs := mem_of_mem_erase hn
    by_cases hij : i = j
    · by_cases ht : i+1 ∈ T
      · exact (hT.2 i).1 (hij.symm ▸ hjt) ht
      by_contra! hbad
      have hnext : i+1 ∈ C := mem_filter.mpr ⟨mem_sdiff.mpr ⟨hs, ht⟩,
        fun r hr _ => by rw [Nat.succ.inj hr]; omega⟩
      have hmax : i+1 ≤ j := C.le_max' _ hnext
      omega
    exact (hS.2 i).1 (fun h => hi (mem_erase.mpr ⟨hij,h⟩)) hs
  · intro hi hn
    by_cases hij : i+1 = j
    · exact hj' i hij (mem_of_mem_erase hi)
    exact (hS.2 i).2 (mem_of_mem_erase hi) (fun h => hn (mem_erase.mpr ⟨hij,h⟩))

/-- The cardinalities of feasible borrow sets between two nested feasible sets form an interval. -/
theorem borrow_interpolate {S : Finset ℕ} (hS : BorrowOK p D S) (hp : 1 < p) (hT : BorrowOK p D T)
    (h : T ⊆ S) (hlo : T.card ≤ d) (hhi : d ≤ S.card) :
    ∃ U, T ⊆ U ∧ U ⊆ S ∧ BorrowOK p D U ∧ U.card = d := by
  rcases hhi.eq_or_lt with he | hl
  · exact ⟨S,h,Subset.rfl,hS,he.symm⟩
  obtain ⟨j,hj,hjt,hj'⟩ := borrow_remove hS hp hT
    (fun hs => hl.not_ge ((card_le_card hs).trans hlo))
  have he := card_erase_of_mem hj
  obtain ⟨U,hu,hu',hv,hc⟩ := borrow_interpolate hj' hp hT (subset_erase.mpr ⟨h,hjt⟩) hlo (by omega)
  exact ⟨U,hu,hu'.trans (erase_subset _ _),hv,hc⟩
termination_by S.card
decreasing_by omega

/-- Set digit i of the column to p−1 if level i+1 is prescribed, and to zero otherwise. -/
theorem borrowPrefix (hp : 1 < p) (hS : BorrowOK p (fun i => n / p^i % p) S)
    (hk : ∀ j ∈ S, k < j) (m : ℕ) :
    ∃ x < p^m, p^k ∣ x ∧ ∀ j ≤ m, n % p^j < x % p^j ↔ j ∈ S := by
  have hp' : 0 < p := by omega
  induction m with
  | zero => exact ⟨0, by simp, dvd_zero _, by simp [hS.1]⟩
  | succ m ih =>
    obtain ⟨x,hx,hdiv,hxS⟩ := ih
    let a := if m+1 ∈ S then p-1 else 0
    have ha : a < p := by unfold a; split <;> omega
    have hb : x + p^m * a < p^(m+1) := by
      have := Nat.mul_le_mul_left (p^m) ha
      rw [Nat.mul_succ] at this
      rw [pow_succ]
      omega
    refine ⟨_,hb,dvd_add hdiv ?_,fun j hj => ?_⟩
    · by_cases hm : m+1 ∈ S
      · exact dvd_mul_of_dvd_left (pow_dvd_pow p (Nat.le_of_lt_succ (hk _ hm))) _
      · simp [a, hm]
    rcases hj.eq_or_lt with rfl | lt
    · have hprev := hxS m le_rfl
      rw [Nat.mod_eq_of_lt hx] at hprev
      rw [Nat.mod_eq_of_lt hb, pow_succ, Nat.mod_mul]
      have hlow := Nat.mod_lt n (pow_pos hp' m)
      have hd := Nat.mod_lt (n / p^m) hp'
      by_cases hm : m+1 ∈ S
      · refine iff_of_true ?_ hm
        have hle : n / p^m % p ≤ a := by simp [a, hm]; omega
        rcases hle.eq_or_lt with eq | lt
        · have hs : m ∈ S := by
            by_contra hn
            have : n / p^m % p < p-1 := (hS.2 m).1 hn hm
            simp [a, hm] at eq
            omega
          rw [eq]
          exact Nat.add_lt_add_right (hprev.mpr hs) _
        · have := Nat.mul_le_mul_left (p^m) lt
          rw [Nat.mul_succ] at this
          omega
      · refine iff_of_false ?_ hm
        simp only [a, ite_eq_right hm, mul_zero, add_zero]
        by_cases hs : m ∈ S
        · have hpos : 0 < n / p^m % p := (hS.2 m).2 hs hm
          have := Nat.mul_le_mul_left (p^m) hpos
          rw [Nat.mul_one] at this
          exact not_lt_of_ge (hx.le.trans (this.trans (Nat.le_add_left _ _)))
        · have := mt hprev.mp hs
          omega
    · have hd := pow_dvd_pow p (Nat.le_of_lt_succ lt)
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hd _), Nat.add_zero,
        Nat.mod_mod]
      exact hxS j (Nat.le_of_lt_succ lt)

/-- Every feasible set above level k is realized on the grid of multiples of p^k. -/
theorem borrow_realize (hS : BorrowOK p (fun i => n / p^i % p) S) (hp : 1 < p)
    (hb : S ⊆ Ioc k M) : ∃ x ≤ n, p^k ∣ x ∧ B p n x M = S := by
  obtain ⟨x,hx,hdiv,hxS⟩ := borrowPrefix hp hS (fun j hj => (mem_Ioc.mp (hb hj)).1) (M+1)
  have he := hxS (M+1) le_rfl
  rw [Nat.mod_eq_of_lt hx] at he
  have hnot : M+1 ∉ S := fun h => (Nat.lt_irrefl M) (mem_Ioc.mp (hb h)).2
  refine ⟨x,le_trans (le_of_not_gt (mt he.mp hnot)) (Nat.mod_le _ _),hdiv,?_⟩
  ext j
  rw [B, mem_filter, mem_Icc]
  constructor
  · exact fun h => (hxS j (by omega)).mp h.2
  · intro h
    have := mem_Ioc.mp (hb h)
    exact ⟨by omega, (hxS j (by omega)).mpr h⟩

/-- Thin the full interval of borrows above k to any prescribed size. -/
theorem borrow_support (hp : 1 < p) (hn : n < p^M)
    (hgap : n / p^k % p < p-1) (hbound : p^(k+d) ≤ n) :
    ∃ x ≤ n, p^k ∣ x ∧ (B p n x M).card = d := by
  let r := Nat.log p n
  have hn' := lt_of_lt_of_le (pow_pos (show 0 < p by omega) _) hbound
  have hr : r < M := Nat.log_lt_of_lt_pow hn'.ne' hn
  have hd : k+d ≤ r := Nat.le_log_of_pow_le hp hbound
  have htop : 0 < n / p^r % p := by
    have hu : n < p * p^r := by rw [← pow_succ']; exact Nat.lt_pow_succ_log_self hp _
    have hq : 0 < p^r := pow_pos (by omega) _
    rw [Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul hq).mpr hu)]
    exact Nat.div_pos (Nat.pow_log_le_self _ hn'.ne') hq
  have hS : BorrowOK p (fun i => n / p^i % p) (Ioc k r) := by
    simp only [BorrowOK, mem_Ioc]
    exact ⟨by omega, fun i => ⟨fun h h' => (show i = k by omega).symm ▸ hgap,
      fun h h' => (show i = r by omega).symm ▸ htop⟩⟩
  have hT : BorrowOK p (fun i => n / p^i % p) ∅ := by simp [BorrowOK]
  obtain ⟨U,_,hs,hU,hc⟩ := borrow_interpolate hS hp hT (empty_subset _) (d := d) (by simp)
    (by rw [Nat.card_Ioc]; omega)
  obtain ⟨x,hx,hdiv,hB⟩ := borrow_realize hU hp (hs.trans (Ioc_subset_Ioc le_rfl hr.le))
  exact ⟨x,hx,hdiv,by rw [hB,hc]⟩

end Runs
