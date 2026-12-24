module

public import Runs.Count

@[expose] public section

namespace Runs

/-- A test index separating the pairs of thresholds below `(r,b)` from all others. -/
def pivot (p r b : ℕ) := p^r + p^(r-b) - 1

theorem pass_mono {p r b R B m : ℕ} (hR : R ≤ r) (hB : B ≤ b) (h : Pass p r b m) :
    Pass p R B m := by
  obtain ⟨pos, hr, hb⟩ := h
  refine ⟨pos, hR.trans hr, ?_⟩
  rcases hb with hb | hb
  · exact Or.inl (by omega)
  · exact Or.inr fun hd => hb ((Nat.pow_dvd_pow p (Nat.sub_le_sub_left hB _)).trans hd)

theorem pivot_iff {p r b R B : ℕ} (hp : p.Prime) (hb : b ≤ r) (hB : B ≤ R) :
    Pass p R B (pivot p r b) ↔ R ≤ r ∧ B ≤ b := by
  have pos : 0 < p^r := Nat.pow_pos hp.pos
  have tail : 0 < p^(r-b) := Nat.pow_pos hp.pos
  have eq : pivot p r b + 1 = p^r + p^(r-b) := by
    exact Nat.sub_add_cancel (by omega)
  have lo : p^r ≤ pivot p r b := by omega
  have hi : pivot p r b < p^(r+1) := by
    have h₁ := Nat.pow_le_pow_right hp.pos (Nat.sub_le r b)
    have h₂ := Nat.mul_le_mul_left (p^r) hp.two_le
    rw [pow_succ]
    omega
  rw [Pass, and_iff_right (lt_of_lt_of_le pos lo), Nat.log_eq_of_pow_le_of_lt_pow lo hi, eq]
  by_cases hR : R ≤ r
  · rw [and_iff_right hR, and_iff_right hR]
    by_cases h : B = 0
    · simp [h]
    have d : p^(r+1-B) ∣ p^r := Nat.pow_dvd_pow p (by omega)
    rw [or_iff_right h, ← Nat.dvd_add_iff_right d, Nat.pow_dvd_pow_iff_le_right hp.one_lt,
      Nat.succ_sub (hB.trans hR), Nat.le_sub_iff_add_le hb]
    omega
  · simp [hR]

end Runs
