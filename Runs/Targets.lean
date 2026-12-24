module

public import Runs.Windows
public import Runs.Count
public import Runs.Cuts

@[expose] public section

namespace Runs
open Finset
open scoped Classical

variable {p a n m u i r b D : ℕ} {S : Finset ℕ}

/-- The start of a block of equal candidates corresponding to a request. -/
def requested (p u : ℕ) (S : Finset ℕ) (i : ℕ) : Prop :=
  Need p (u-1) (u.factorization p) i ∧ u % p^(u.factorization p+i) ∈ S

def saturated (p n e i : ℕ) : Prop := n / p^(e+i) % p = p-1

/-- Both parameters are read from the low part alone. -/
def stats (p a u : ℕ) (S : Finset ℕ) (r b : ℕ) : Prop :=
  Streak a (requested p u S) (saturated p (u-1) (u.factorization p)) r b

theorem stats_exist (p a u : ℕ) (S : Finset ℕ) :
    ∃ r b, stats p a u S r b ∧ b ≤ r ∧ r < a+1 :=
  streak_exists _ _ _

theorem missing_digit (hp : p.Prime) (m d : ℕ) :
    (∃ j, j < d ∧ m / p^j % p ≠ p-1) ↔ ¬ p^d ∣ m+1 := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h : p^(d+1) ∣ m+1 ↔ p^d ∣ m+1 ∧ m / p^d % p = p-1 := by
      have hq : 0 < p^d := pow_pos hp.pos _
      have lo := Nat.mod_lt m hq
      have hi := Nat.mod_lt (m / p^d) hp.pos
      have h₂ := hp.one_lt
      rw [pow_succ, full (Nat.mul_pos hq hp.pos), Nat.mod_mul, full hq]
      constructor
      · intro heq
        have hl : p^d ∣ m+1 := dvd_trans (dvd_mul_right _ p)
          ((full (Nat.mul_pos hq hp.pos)).mpr (by rwa [Nat.mod_mul]))
        have hh := (full hq).mp hl
        refine ⟨hh,?_⟩
        have eq : p^d * (m / p^d % p + 1) = p^d * p := by rw [Nat.mul_succ]; omega
        have := Nat.mul_left_cancel hq eq
        omega
      · rintro ⟨hl,hh⟩
        have eq : p^d * p = p^d * (m / p^d % p + 1) :=
          congrArg (p^d * ·) (by omega)
        rw [Nat.mul_succ] at eq
        omega
    rw [h]
    constructor
    · rintro ⟨j,hj,hm⟩ ⟨hd,hf⟩
      rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl | lt
      · exact hm hf
      exact ih.mp ⟨j,lt,hm⟩ hd
    · intro hbad
      by_cases hf : m / p^d % p = p-1
      · obtain ⟨j,hj,hm⟩ := ih.mpr (fun hd => hbad ⟨hd,hf⟩)
        exact ⟨j,by omega,hm⟩
      exact ⟨d,by omega,hf⟩

theorem layer_window (hp : p.Prime) (hi : i < a) (hm : 0 < m)
    (hq : n / p^(E p n+a) = m) :
    (layer p a n i).Nonempty ↔
    ∃ k, i ≤ k ∧ k ≤ i + Nat.log p m ∧ ¬ saturated p n (E p n) k := by
  rw [layer_iff hp hi]
  apply exists_congr
  intro k
  apply and_congr_right
  intro hik
  have cut : p^(E p n+k+(a-i)) ≤ n ↔ k ≤ i + Nat.log p m := by
    rw [show E p n+k+(a-i) = k-i+(E p n+a) by omega, pow_add,
      ← Nat.le_div_iff_mul_le (pow_pos hp.pos _), hq]
    constructor
    · intro h
      have := Nat.le_log_of_pow_le hp.one_lt h
      omega
    · intro h
      exact Nat.pow_le_of_le_log hm.ne' (by omega)
  have := Nat.mod_lt (n / p^(E p n+k)) hp.pos
  unfold saturated
  rw [cut]
  omega

theorem low_digit {e : ℕ} (hl : n % p^(e+a) = u-1) (hi : i < a) :
    (u-1) / p^(e+i) % p = n / p^(e+i) % p := by
  rw [← hl, ← Nat.mod_mul_right_div_self, ← pow_succ,
    Nat.mod_mod_of_dvd _ (pow_dvd_pow p (by omega)), pow_succ, Nat.mod_mul_right_div_self]

theorem candidate_at (hp : p.Prime) (ha : 0 < a) (hl : L p n a = u)
    (hi : 1 ≤ i) (hia : i ≤ a) : L p n i = u % p^(u.factorization p+i) := by
  rw [← hl, (L_digits hp ha).2, L, L, ← Nat.mod_add_mod,
    Nat.mod_mod_of_dvd _ (pow_dvd_pow p (by omega)), Nat.mod_eq_of_lt (a:=n % p^(E p n+i)+1)]
  exact (active hp _).mpr (by omega)

theorem transport (hp : p.Prime) (ha : 0 < a) (hl : L p n a = u)
    (st : stats p a u S r b) :
    Streak a (fun i => Need p n (E p n) i ∧ L p n i ∈ S)
      (saturated p n (E p n)) r b := by
  have he : u.factorization p = E p n := by rw [← hl, (L_digits hp ha).2]
  have low : n % p^(E p n+a) = u-1 := by rw [← hl, L, Nat.add_sub_cancel]
  apply streak_congr st
  · intro i hi hia
    rw [requested, ← candidate_at hp ha hl hi hia.le, Need, Need, he, low_digit low (by omega : i-1 < a)]
  · intro i _ hia
    rw [saturated,saturated,he,low_digit low hia]

theorem suffix_test {s : ℕ} (hp : p.Prime) (h : b ≤ s)
    (hq : n / p^(E p n+a) = m) :
    (∃ j, j ≤ s-b ∧ ¬ saturated p n (E p n) (a+j)) ↔ ¬ p^(s+1-b) ∣ m+1 := by
  rw [← missing_digit hp]
  apply exists_congr
  intro j
  rw [saturated, ← Nat.add_assoc, pow_add, ← Nat.div_div_eq_div_mul, hq]
  omega

/-- Exactly which high parts realize every requested candidate length. -/
theorem targets_iff (hp : p.Prime) (ha : 0 < a) (hu : 0 < u)
    (hb : u < p^(u.factorization p+a)) (hs : S ⊆ envelope p a u)
    (hx : ∃ l ∈ S, l ≠ u) (st : stats p a u S r b) (m : ℕ) :
    S ⊆ spectrum p a (rowAt p a u m) ↔ Pass p r b m := by
  have hbr : b ≤ r := suffix_le st
  let n := rowAt p a u m
  obtain ⟨he,hl,hq⟩ : E p n = u.factorization p ∧ L p n a = u ∧
    n / p^(u.factorization p+a) = m := row_data hp ha hu hb m
  rw [← he] at hq
  change S ⊆ spectrum p a n ↔ _
  by_cases hm : 0 < m
  · have hn : p^(E p n+a) ≤ n := by
      have t : 1 ≤ n / p^(E p n+a) := hq.symm ▸ hm
      simpa only [one_mul] using (Nat.le_div_iff_mul_le (pow_pos hp.pos _)).mp t
    have hf : S ⊆ spectrum p a n ↔
        Fit a (Nat.log p m) (fun i => Need p n (E p n) i ∧ L p n i ∈ S)
          (saturated p n (E p n)) := by
      rw [subset_iff hp ha hn (by rwa [hl])]
      constructor
      · rintro H i hi hia ⟨w,mem⟩
        exact (layer_window hp hia hm hq).mp (H i hi hia w mem)
      · intro H i hi hia w mem
        exact (layer_window hp hia hm hq).mpr (H i hi hia ⟨w,mem⟩)
    rw [hf, fit_iff (transport hp ha hl st), Pass, and_iff_right hm]
    apply and_congr_right
    intro hr
    rw [suffix_test hp (hbr.trans hr) hq]
  · have hn : n < p^(E p n+a) := by
      have t : n / p^(E p n+a) < 1 := by omega
      simpa only [one_mul] using (Nat.div_lt_iff_lt_mul (pow_pos hp.pos _)).mp t
    obtain ⟨l,hm',hl'⟩ := hx
    rw [small_spectrum hp ha hn, hl]
    exact iff_of_false (fun H => hl' (mem_singleton.mp (H hm'))) (fun H => hm H.1)

/-- First high part and exact count of failures before any cutoff. -/
theorem census (hp : p.Prime) (ha : 0 < a) (hu : 0 < u)
    (hb : u < p^(u.factorization p+a)) (hs : S ⊆ envelope p a u)
    (hx : ∃ l ∈ S, l ≠ u) (st : stats p a u S r b) :
    IsLeast {m | S ⊆ spectrum p a (rowAt p a u m)} (p^r) ∧
    (∀ D, r ≤ D →
      ((Ico (p^D) (p^(D+1))).filter fun m => ¬ S ⊆ spectrum p a (rowAt p a u m)).card =
        (p-1)*(p^b/p)) ∧
    (∀ M D : ℕ, r ≤ D → p^D ≤ M → M < p^(D+1) →
      ((range M).filter fun m => ¬ S ⊆ spectrum p a (rowAt p a u m)).card =
        p^r + (D-r)*((p-1)*(p^b/p)) +
          (if b = 0 then 0 else M / p^(D+1-b) - p^(b-1))) := by
  have hbr : b ≤ r := suffix_le st
  simp only [targets_iff hp ha hu hb hs hx st]
  exact ⟨pass_first hp hbr,fun _ => count_shell hp hbr,fun _ _ => count_through hp hbr⟩

end Runs
