module

public import Runs.Extremal

@[expose] public section

namespace Runs

open Finset
open scoped Classical

/-- The leading exponent reaches the threshold, and the low digits do
not consist entirely of maximal digits when the second test is active. -/
def Pass (p r b m : ℕ) : Prop :=
  0 < m ∧ r ≤ Nat.log p m ∧ (b = 0 ∨ ¬ p^(Nat.log p m + 1 - b) ∣ m+1)

theorem pass_first {p r b : ℕ} (hp : p.Prime) (hb : b ≤ r) :
    IsLeast {m | Pass p r b m} (p^r) := by
  constructor
  · rw [Set.mem_ofPred, Pass, Nat.log_pow hp.one_lt]
    refine ⟨Nat.pow_pos hp.pos, le_rfl, ?_⟩
    by_cases h : b = 0
    · exact Or.inl h
    right
    intro hd
    have d : p ∣ p^(r+1-b) := dvd_pow_self p (by omega)
    have e : p ∣ p^r := dvd_pow_self p (by omega)
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right e).mpr (d.trans hd))
  · intro m hm
    exact Nat.pow_le_of_le_log hm.1.ne' hm.2.1

/-- Shifting by one turns the half-open interval into the opposite
half-open interval of possible multiples. -/
theorem count_shifted {q : ℕ} (hq : 0 < q) (L U : ℕ) :
    ((Ico (q*L) U).filter fun m => q ∣ m+1).card = U/q-L := by
  rw [← Nat.card_Ioc]
  symm
  apply card_bij (fun i _ => q*i-1)
  · intro i hi
    obtain ⟨lo, hi⟩ := mem_Ioc.mp hi
    have h₁ := (Nat.mul_lt_mul_left hq).mpr lo
    have h₂ : q*i ≤ U := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hq).mp hi
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, ⟨i, by omega⟩⟩
  · intro i hi j hj eq
    have h₁ := (Nat.mul_lt_mul_left hq).mpr (mem_Ioc.mp hi).1
    have h₂ := (Nat.mul_lt_mul_left hq).mpr (mem_Ioc.mp hj).1
    exact Nat.mul_left_cancel hq (by omega)
  · intro m hm
    obtain ⟨hm, i, hi⟩ := mem_filter.mp hm
    obtain ⟨lo, up⟩ := mem_Ico.mp hm
    exact ⟨i, mem_Ioc.mpr ⟨(Nat.mul_lt_mul_left hq).mp (by omega),
      (Nat.le_div_iff_mul_le hq).mpr (by rw [mul_comm]; omega)⟩, by omega⟩

theorem count_partial {p r b M D : ℕ} (hp : p.Prime) (hb : b ≤ r) (hr : r ≤ D)
    (hhi : M ≤ p^(D+1)) :
    ((Ico (p^D) M).filter fun m => ¬ Pass p r b m).card =
      (if b = 0 then 0 else M / p^(D+1-b) - p^(b-1)) := by
  have level (m) (hm : m ∈ Ico (p^D) M) : 0 < m ∧ Nat.log p m = D := by
    obtain ⟨lo, hi⟩ := mem_Ico.mp hm
    exact ⟨lt_of_lt_of_le (Nat.pow_pos hp.pos) lo,
      Nat.log_eq_of_pow_le_of_lt_pow lo (lt_of_lt_of_le hi hhi)⟩
  cases b with
  | zero =>
    rw [filter_false_of_mem]
    · simp
    intro m hm
    obtain ⟨pos, eq⟩ := level m hm
    exact not_not.mpr ⟨pos, eq.symm ▸ hr, Or.inl rfl⟩
  | succ b =>
    have hf : ((Ico (p^D) M).filter fun m => ¬ Pass p r (b+1) m) =
        ((Ico (p^D) M).filter fun m => p^(D-b) ∣ m+1) := by
      apply filter_congr
      intro m hm
      obtain ⟨pos, eq⟩ := level m hm
      simp [Pass, pos, eq, hr]
    have lo : p^(D-b)*p^b = p^D := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    have count := count_shifted (Nat.pow_pos hp.pos (n := D-b)) (p^b) M
    rw [lo] at count
    rw [hf, count]
    simp

/-- Each complete level above the threshold has the same number of
exceptions, including zero exceptions when the second test is inactive. -/
theorem count_shell {p r b D : ℕ} (hp : p.Prime) (hb : b ≤ r) (hr : r ≤ D) :
    ((Ico (p^D) (p^(D+1))).filter fun m => ¬ Pass p r b m).card = (p-1)*(p^b/p) := by
  rw [count_partial hp hb hr le_rfl]
  cases b with
  | zero => simp [Nat.div_eq_of_lt hp.one_lt]
  | succ b =>
    rw [ite_eq_right (Nat.succ_ne_zero b), Nat.pow_div (Nat.sub_le _ _) hp.pos,
      show D+1-(D+1-b.succ) = b.succ by omega, Nat.succ_sub_one,
      pow_succ, Nat.mul_div_cancel _ hp.pos, Nat.sub_one_mul, mul_comm]

/-- Sum over all complete levels below a power of the base. -/
theorem count_exception {p r b D : ℕ} (hp : p.Prime) (hb : b ≤ r) (hr : r ≤ D) :
    ((range (p^D)).filter (fun m => ¬ Pass p r b m)).card =
      p^r + (D-r)*((p-1)*(p^b/p)) := by
  induction D, hr using Nat.le_induction with
  | base =>
    rw [filter_eq_self.mpr, card_range, Nat.sub_self, zero_mul, add_zero]
    intro m hm pass
    exact (mem_range.mp hm).not_ge ((pass_first hp hb).2 pass)
  | succ D hr ih =>
    have h := Nat.pow_le_pow_right hp.pos (Nat.le_succ D)
    rw [range_eq_Ico, ← Ico_union_Ico_eq_Ico (Nat.zero_le _) h, filter_union,
      card_union_of_disjoint (disjoint_filter_filter (Ico_disjoint_Ico_consecutive _ _ _)),
      ← range_eq_Ico, ih, count_shell hp hb hr, Nat.succ_sub hr, Nat.succ_mul, add_assoc]

/-- Count all exceptions below an arbitrary cutoff in the current level. -/
theorem count_through {p r b M D : ℕ} (hp : p.Prime) (hb : b ≤ r) (hr : r ≤ D)
    (hlo : p^D ≤ M) (hhi : M < p^(D+1)) :
    ((range M).filter (fun m => ¬ Pass p r b m)).card =
      p^r + (D-r)*((p-1)*(p^b/p)) + (if b = 0 then 0 else M / p^(D+1-b) - p^(b-1)) := by
  rw [range_eq_Ico, ← Ico_union_Ico_eq_Ico (Nat.zero_le _) hlo, filter_union,
    card_union_of_disjoint (disjoint_filter_filter (Ico_disjoint_Ico_consecutive _ _ _)),
    ← range_eq_Ico, count_exception hp hb hr, count_partial hp hb hr hhi.le]

end Runs
