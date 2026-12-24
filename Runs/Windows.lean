module

public import Runs.Extremal

@[expose] public section

namespace Runs

/-- Each required start in [1,a) sees a good digit within distance s. -/
def Fit (a s : ℕ) (need bad : ℕ → Prop) : Prop :=
  ∀ i, 1 ≤ i → i < a → need i → ∃ k, i ≤ k ∧ k ≤ i+s ∧ ¬ bad k

/-- Longest bad block starting at a required index, and longest such block
ending just before a. Adjoining zero handles empty sets of starts. -/
def Streak (a : ℕ) (need bad : ℕ → Prop) (r b : ℕ) : Prop :=
  let block := fun i t : ℕ => 1 ≤ i ∧ i < a ∧ need i ∧ i+t ≤ a ∧
    ∀ k, i ≤ k → k < i+t → bad k
  IsGreatest {t | t = 0 ∨ ∃ i, block i t} r ∧
  IsGreatest {t | t = 0 ∨ ∃ i, block i t ∧ i+t = a} b

theorem greatest_length {a : ℕ} (S : Set ℕ) (h₀ : 0 ∈ S)
    (ha : ∀ t ∈ S, t ≤ a) : ∃ t, IsGreatest S t := by
  classical
  exact ⟨Nat.findGreatest (· ∈ S) a,
    Nat.findGreatest_spec (Nat.zero_le a) h₀, fun t ht => Nat.le_findGreatest (ha t ht) ht⟩

theorem suffix_le {a r b : ℕ} {need bad : ℕ → Prop} (h : Streak a need bad r b) :
    b ≤ r := by
  apply h.1.2
  rcases h.2.1 with h₀ | ⟨i,hi,_⟩
  · exact Or.inl h₀
  · exact Or.inr ⟨i,hi⟩

theorem streak_exists (a : ℕ) (need bad : ℕ → Prop) :
    ∃ r b, Streak a need bad r b ∧ b ≤ r ∧ r < a+1 := by
  let block := fun i t : ℕ => 1 ≤ i ∧ i < a ∧ need i ∧ i+t ≤ a ∧
    ∀ k, i ≤ k → k < i+t → bad k
  let S : Set ℕ := {t | t = 0 ∨ ∃ i, block i t}
  let T : Set ℕ := {t | t = 0 ∨ ∃ i, block i t ∧ i+t = a}
  have bound : ∀ t ∈ S, t ≤ a := by
    rintro t (rfl | ⟨i,_,_,_,hi,_⟩) <;> omega
  obtain ⟨r,hr⟩ := greatest_length S (Or.inl rfl) bound
  obtain ⟨b,hb⟩ := greatest_length (a:=a) T (Or.inl rfl) (by
    rintro t (rfl | ⟨i,_,hi⟩) <;> omega)
  have h : Streak a need bad r b := ⟨hr,hb⟩
  exact ⟨r,b,h,suffix_le h, Nat.lt_succ_of_le (bound r hr.1)⟩

theorem fit_iff {a r b s : ℕ} {need bad : ℕ → Prop} (h : Streak a need bad r b) :
    Fit a s need bad ↔ r ≤ s ∧ (b = 0 ∨ ∃ j, j ≤ s-b ∧ ¬ bad (a+j)) := by
  constructor
  · intro fit
    constructor
    · rcases h.1.1 with rfl | ⟨i,hi,hia,hn,_,hb⟩
      · exact Nat.zero_le _
      obtain ⟨k,hik,hk,hg⟩ := fit i hi hia hn
      have : i+r ≤ k := le_of_not_gt fun hlt => hg (hb k hik hlt)
      omega
    · rcases h.2.1 with h₀ | ⟨i,⟨hi,hia,hn,_,hb⟩,he⟩
      · exact Or.inl h₀
      obtain ⟨k,hik,hk,hg⟩ := fit i hi hia hn
      have hak : a ≤ k := by
        rw [← he]
        exact le_of_not_gt fun hlt => hg (hb k hik hlt)
      exact Or.inr ⟨k-a,by omega,by rwa [Nat.add_sub_of_le hak]⟩
  · rintro ⟨hrs,tail⟩ i hi hia hn
    by_contra fail
    have allBad : ∀ k, i ≤ k → k ≤ i+s → bad k := by
      intro k hik hk
      by_contra hg
      exact fail ⟨k,hik,hk,hg⟩
    by_cases inside : i+s < a
    · have : s+1 ≤ r := h.1.2 (Or.inr ⟨i,hi,hia,hn,by omega,
        fun k hik hk => allBad k hik (by omega)⟩)
      omega
    · have htail : a-i ≤ b := h.2.2 (Or.inr ⟨i,⟨hi,hia,hn,by omega,
        fun k hik hk => allBad k hik (by omega)⟩,by omega⟩)
      have := suffix_le h
      rcases tail with h₀ | ⟨j,hj,hg⟩
      · omega
      exact hg (allBad (a+j) (by omega) (by omega))

theorem streak_congr {a r b : ℕ} {need bad need' bad' : ℕ → Prop}
    (h : Streak a need bad r b)
    (hn : ∀ i, 1 ≤ i → i < a → (need i ↔ need' i))
    (hd : ∀ i, 1 ≤ i → i < a → (bad i ↔ bad' i)) :
    Streak a need' bad' r b := by
  have eq : (fun i t : ℕ => 1 ≤ i ∧ i < a ∧ need i ∧ i+t ≤ a ∧
      ∀ k, i ≤ k → k < i+t → bad k) =
      (fun i t : ℕ => 1 ≤ i ∧ i < a ∧ need' i ∧ i+t ≤ a ∧
      ∀ k, i ≤ k → k < i+t → bad' k) := by
    funext i t
    apply propext
    constructor
    · rintro ⟨hi,hia,hni,ht,hb⟩
      exact ⟨hi,hia,(hn i hi hia).mp hni,ht,fun k hik hk =>
        (hd k (by omega) (by omega)).mp (hb k hik hk)⟩
    · rintro ⟨hi,hia,hni,ht,hb⟩
      exact ⟨hi,hia,(hn i hi hia).mpr hni,ht,fun k hik hk =>
        (hd k (by omega) (by omega)).mpr (hb k hik hk)⟩
  unfold Streak at h ⊢
  rwa [eq] at h

end Runs
