module

public import Runs.Base

@[expose] public section

namespace Runs

/-- Conditions for obtaining all the lengths, stated in base-p digits. -/
def Rich (p a n e : ℕ) : Prop :=
  (∀ i, 1 ≤ i → i < a → 0 < n / p^(e+i) % p) ∧
  (∀ i, 1 ≤ i → i < a → ∃ k, i ≤ k ∧ n / p^(e+k) % p < p-1 ∧ p^(e+k+(a-i)) ≤ n)

/-- The first extremal row for exponents at least two. -/
def firstRow (p a : ℕ) : ℕ :=
  p^(if p = 2 then 2*a - 1 else a) + ∑ j ∈ Finset.range (a-1), p^(j+1)

variable {p a n e : ℕ}

def stairs (p b : ℕ) : ℕ := ∑ j ∈ Finset.range b, p^(j+1)

theorem stairs_succ (p b : ℕ) : stairs p (b+1) = stairs p b + p^(b+1) :=
  Finset.sum_range_succ _ _

theorem stairs_lt (hp : 2 ≤ p) (b : ℕ) : stairs p b < p^(b+1) := by
  induction b with
  | zero => simpa [stairs] using (show 0 < p by omega)
  | succ b ih =>
    rw [stairs_succ, pow_succ p (b+1)]
    have h := Nat.mul_le_mul_left (p^(b+1)) hp
    omega

theorem stairs_mod {i b : ℕ} (hp : 2 ≤ p) (hi : i ≤ b) :
    stairs p b % p^(i+1) = stairs p i := by
  induction b, hi using Nat.le_induction with
  | base => exact Nat.mod_eq_of_lt (stairs_lt hp _)
  | succ b hb ih =>
    have h := Nat.pow_dvd_pow p (Nat.succ_le_succ hb)
    rw [stairs_succ, Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp h, Nat.add_zero, Nat.mod_mod, ih]

theorem stairs_floor {b : ℕ} (hp : 2 ≤ p)
    (hd : ∀ i, 1 ≤ i → i ≤ b → 0 < n / p^(e+i) % p) :
    stairs p b ≤ n % p^(e+b+1) := by
  induction b with
  | zero => simp [stairs]
  | succ b ih =>
    have h := hd (b+1) (by omega) (by omega)
    have hl := ih fun i hi hib => hd i hi (by omega)
    rw [stairs_succ, pow_succ p (e + (b+1)), Nat.mod_mul]
    rw [Nat.add_assoc] at hl
    exact Nat.add_le_add hl (le_trans (Nat.pow_le_pow_right (by omega) (by omega))
      (Nat.le_mul_of_pos_right _ h))

/-- The lowest possible leading exponent. In base two a whole string of
mandatory ones precedes the first possible witness for the second condition. -/
theorem first_cap (hp : p.Prime) (ha : 2 ≤ a) (h : Rich p a n e) :
    p^(e+(if p = 2 then 2*a - 1 else a)) ≤ n := by
  obtain ⟨k,hk,hk',H⟩ := h.2 1 le_rfl ha
  refine le_trans (Nat.pow_le_pow_right hp.pos ?_) H
  split
  · next he =>
      subst p
      have hka : a ≤ k := by
        by_contra! he'
        have := h.1 k hk he'
        omega
      omega
  · omega

theorem firstRow_le (hp : p.Prime) (ha : 2 ≤ a) (h : Rich p a n e) :
    firstRow p a ≤ n := by
  let t := if p = 2 then 2*a - 1 else a
  have ht : a ≤ t := by unfold t; split <;> omega
  have hc : p^(e+t) ≤ n := first_cap hp ha h
  have hl : stairs p (a-1) ≤ n % p^(e+t) := by
    have H := stairs_floor (n:=n) (e:=e) (b:=a-1) hp.two_le
      (fun i hi hia => h.1 i hi (by omega))
    have hd : p^(e+(a-1)+1) ∣ p^(e+t) := Nat.pow_dvd_pow _ (by omega)
    rw [← Nat.mod_mod_of_dvd n hd] at H
    exact le_trans H (Nat.mod_le _ _)
  have hu : p^t ≤ p^(e+t) * (n / p^(e+t)) :=
    le_trans (Nat.pow_le_pow_right hp.pos (by omega))
      (Nat.le_mul_of_pos_right _ (Nat.div_pos hc (Nat.pow_pos hp.pos)))
  exact le_trans (Nat.add_le_add hu hl) (Nat.div_add_mod _ _).le

theorem firstRow_two (ha : 2 ≤ a) : firstRow 2 a = 2^(2*a-1) + 2^a - 2 := by
  have ht (b : ℕ) : stairs 2 b + 2 = 2^(b+1) := by
    induction b with
    | zero => simp [stairs]
    | succ b ih =>
      rw [stairs_succ, pow_succ 2 (b+1)]
      omega
  have ht' := ht (a-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ a)] at ht'
  change 2^(2*a-1) + stairs 2 (a-1) = _
  rw [← ht', ← Nat.add_assoc, Nat.add_sub_cancel]

theorem firstRow_odd (hp : 2 < p) (ha : 2 ≤ a) :
    firstRow p a = ∑ j ∈ Finset.range a, p^(j+1) := by
  have H := stairs_succ p (a-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ a)] at H
  unfold firstRow
  rw [ite_eq_right (by omega : p ≠ 2), add_comm]
  exact H.symm

theorem firstRow_mod (hp : p.Prime) (ha : 2 ≤ a) {i : ℕ} (hi : i < a) :
    firstRow p a % p^(i+1) = stairs p i := by
  have hd : p^(i+1) ∣ p^(if p = 2 then 2*a - 1 else a) := by
    apply Nat.pow_dvd_pow
    split <;> omega
  unfold firstRow
  rw [Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp hd, Nat.zero_add, Nat.mod_mod]
  exact stairs_mod hp.two_le (by omega)

theorem firstRow_digit (hp : p.Prime) (ha : 2 ≤ a) {i : ℕ} (hi : 1 ≤ i)
    (hia : i < a) : firstRow p a / p^i % p = 1 := by
  have H := firstRow_mod hp ha hia
  have K := stairs_succ p (i-1)
  have L := stairs_lt hp.two_le (i-1)
  rw [Nat.sub_add_cancel hi] at K L
  rw [← Nat.mod_mul_right_div_self, ← pow_succ, H, K]
  exact Nat.div_eq_of_lt_le (by omega) (by omega)

theorem firstRow_unit (hp : p.Prime) (ha : 2 ≤ a) : ¬ p ∣ firstRow p a + 1 := by
  have H := firstRow_mod hp ha (i:=0) (by omega)
  simp [stairs] at H
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, H, Nat.zero_add, Nat.mod_mod,
      Nat.mod_eq_of_lt hp.one_lt]
  exact one_ne_zero

theorem firstRow_gap (ha : 2 ≤ a) : firstRow 2 a / 2^a % 2 = 0 := by
  have hd : 2^(a+1) ∣ (2 : ℕ)^(2*a - 1) := Nat.pow_dvd_pow _ (by omega)
  have hl := stairs_lt (p:=2) le_rfl (a-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ a)] at hl
  have hhi : stairs 2 (a-1) < 2^(a+1) := lt_of_lt_of_le hl
    (Nat.pow_le_pow_right (by omega) (by omega))
  rw [← Nat.mod_mul_right_div_self, ← pow_succ]
  change (2^(2*a - 1) + stairs 2 (a-1)) % 2^(a+1) / 2^a = 0
  rw [Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp hd, Nat.zero_add, Nat.mod_mod,
    Nat.mod_eq_of_lt hhi, Nat.div_eq_of_lt hl]

theorem firstRow_rich (hp : p.Prime) (ha : 2 ≤ a) : Rich p a (firstRow p a) 0 := by
  constructor
  · intro i hi hia
    rw [Nat.zero_add, firstRow_digit hp ha hi hia]
    exact Nat.zero_lt_one
  · intro i hi hia
    by_cases h : p = 2
    · subst p
      refine ⟨a, le_of_lt hia, ?_, ?_⟩
      · rw [Nat.zero_add, firstRow_gap ha]
        omega
      · change 2^(0+a+(a-i)) ≤ 2^(2*a-1) + stairs 2 (a-1)
        exact le_trans (Nat.pow_le_pow_right (by omega) (by omega)) (Nat.le_add_right _ _)
    · refine ⟨i, le_rfl, ?_, ?_⟩
      · rw [Nat.zero_add, firstRow_digit hp ha hi hia]
        have := hp.two_le
        omega
      · rw [Nat.zero_add, Nat.add_sub_of_le (le_of_lt hia), firstRow, ite_eq_right h]
        exact Nat.le_add_right _ _

end Runs
