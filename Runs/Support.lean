module

public import Runs.Removal

@[expose] public section

namespace Runs

/-- Exact support of the number of strict residue inequalities on a power-of-p grid. -/
theorem support_iff {p n M b d : ℕ} (hp : 1 < p) (hd : 0 < d) (hn : n < p^M) :
    (∃ x ≤ n, p^b ∣ x ∧ ((Finset.Icc 1 M).filter fun j => n % p^j < x % p^j).card = d) ↔
    ∃ k, b ≤ k ∧ n / p^k % p < p-1 ∧ p^(k+d) ≤ n := by
  have hp' : 0 < p := by omega
  constructor
  · rintro ⟨x, hx, hb, hcount⟩
    let S := (Finset.Icc 1 M).filter fun j => n % p^j < x % p^j
    have hS : S.Nonempty := Finset.card_pos.mp (hcount.symm ▸ hd)
    obtain ⟨k, hk⟩ : ∃ k, S.min' hS = k + 1 := by
      have h := (Finset.mem_Icc.mp (Finset.mem_filter.mp (S.min'_mem hS)).1).1
      exact ⟨S.min' hS - 1, by omega⟩
    have hmin := S.min'_mem hS
    rw [hk] at hmin
    obtain ⟨hrange, hgt⟩ := Finset.mem_filter.mp hmin
    refine ⟨k, ?_, ?_, ?_⟩
    · by_contra! hl
      rw [Nat.mod_eq_zero_of_dvd (dvd_trans (pow_dvd_pow p hl) hb)] at hgt
      exact Nat.not_lt_zero _ hgt
    · have hbase : x % p^k ≤ n % p^k := by
        by_cases hz : k = 0
        · simp [hz, Nat.mod_one]
        by_contra! hg
        have hle := (Finset.mem_Icc.mp hrange).2
        have hmem : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by omega), hg⟩
        have h := S.min'_le _ hmem
        omega
      rw [pow_succ, Nat.mod_mul, Nat.mod_mul] at hgt
      have hstrict : n / p^k % p < x / p^k % p := by
        by_contra! h
        have hmul := Nat.mul_le_mul_left (p^k) h
        omega
      have hu := Nat.mod_lt (x / p^k) hp'
      omega
    · have hsub : S ⊆ Finset.Icc (k+1) (S.max' hS) := by
        intro j hj
        exact Finset.mem_Icc.mpr ⟨hk ▸ S.min'_le j hj, S.le_max' j hj⟩
      have hc := Finset.card_le_card hsub
      rw [Nat.card_Icc] at hc
      change S.card = d at hcount
      have hmax : p^(S.max' hS) ≤ n := by
        by_contra! h
        have hg := (Finset.mem_filter.mp (S.max'_mem hS)).2
        rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (lt_of_le_of_lt hx h)] at hg
        omega
      exact le_trans (Nat.pow_le_pow_right hp' (by omega)) hmax
  · rintro ⟨k, hbk, hgap, hbound⟩
    obtain ⟨x, hx, hxdiv, hcard⟩ := borrow_support hp hn hgap hbound
    exact ⟨x, hx, dvd_trans (pow_dvd_pow p hbk) hxdiv, hcard⟩

end Runs
