module

public import Runs.Base

@[expose] public section

namespace Runs

/-- A column divisible by `p^b` incurs no borrows up to level `b`.
The remaining levels correspond to subtraction in the truncated row. -/
theorem borrow_scale {p : ℕ} (hp : 2 ≤ p) (z n M b : ℕ) :
    ((Finset.Icc 1 (b + M)).filter fun j => n % p^j < (p^b*z) % p^j).card =
    ((Finset.Icc 1 M).filter fun j => (n / p^b) % p^j < z % p^j).card := by
  have hpow : 0 < p^b := pow_pos (by omega) _
  have shift (j : ℕ) :
      n % p^(b+j) < (p^b*z) % p^(b+j) ↔ (n / p^b) % p^j < z % p^j := by
    rw [pow_add, Nat.mul_mod_mul_left, ← Nat.mod_mul_right_div_self,
      Nat.div_lt_iff_lt_mul hpow, Nat.mul_comm (z % p^j)]
  symm
  apply Finset.card_bij (fun j _ => b + j)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
    exact ⟨by omega, (shift j).mpr hj.2⟩
  · intro j _ k _ h
    exact Nat.add_left_cancel h
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk
    have hbk : b < k := by
      by_contra! h
      have hdiv : p^k ∣ p^b * z := dvd_mul_of_dvd_left (pow_dvd_pow p h) z
      exact (Nat.not_lt_zero _) ((Nat.mod_eq_zero_of_dvd hdiv) ▸ hk.2)
    refine ⟨k-b, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨by omega, (shift _).mp ?_⟩
    rw [Nat.add_sub_of_le hbk.le]
    exact hk.2

/-- The candidate length increases strictly exactly at a nonzero digit. -/
theorem length_step {p : ℕ} (hp : 2 ≤ p) (e n i : ℕ) :
    (n % p^(e+i) + 1 < n % p^(e+(i+1)) + 1) ↔ 0 < n / p^(e+i) % p := by
  rw [← Nat.add_assoc e i 1, pow_succ, Nat.mod_mul, Nat.add_lt_add_iff_right,
    Nat.lt_add_right_iff_pos, Nat.mul_pos_iff_of_pos_left (pow_pos (by omega : 0 < p) _)]

end Runs
