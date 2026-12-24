module

public import Runs.Order

@[expose] public section

namespace Runs
open Finset

/-- The repeated candidate is removed before assigning the four tags. -/
theorem illustration_data :
    [1,2,3,4,5,6].map (L 2 54) = [1,3,7,7,23,55] ∧
    shorter 2 6 55 = {1,3,7,23} ∧ rowAt 2 6 55 3 = 246 := by
  decide +kernel

def digits (l i t : ℕ) : Prop :=
  1 ≤ i ∧ i < 6 ∧ i+t ≤ 6 ∧
  (∀ j : Fin 6, 1 ≤ j.val → (requested 2 55 {l} j.val ↔ j.val = i)) ∧
  (∀ k : Fin 6, i ≤ k.val → k.val < i+t → saturated 2 54 (Nat.factorization 55 2) k.val) ∧
  (i+t < 6 → ¬ saturated 2 54 (Nat.factorization 55 2) (i+t))

theorem read_tag {l i t : ℕ} (hd : digits l i t) :
    tag 2 6 55 l = (t, if i+t = 6 then t else 0) := by
  obtain ⟨hi,hia,hb,need,run,stop⟩ := hd
  have h := tag_spec 2 6 55 l
  have mem := (need ⟨i,hia⟩ hi).mpr rfl
  have bad : ∀ k, i ≤ k → k < i+t → saturated 2 54 (Nat.factorization 55 2) k :=
    fun k h₁ h₂ => run ⟨k,by omega⟩ h₁ h₂
  have lo : t ≤ (tag 2 6 55 l).1 := h.1.2 (Or.inr ⟨i,hi,hia,mem,hb,bad⟩)
  have up : (tag 2 6 55 l).1 ≤ t := by
    rcases h.1.1 with h₀ | ⟨j,hj,hja,hm,hl,allBad⟩
    · omega
    have eq : j = i := (need ⟨j,hja⟩ hj).mp hm
    by_contra! ht
    exact stop (by omega) (allBad (i+t) (by omega) (by omega))
  refine Prod.ext (le_antisymm up lo) ?_
  have ht := (suffix_le h).trans up
  dsimp only
  split
  · rename_i he
    exact le_antisymm ht (h.2.2 (Or.inr ⟨i,⟨hi,hia,mem,hb,bad⟩,he⟩))
  · rcases h.2.1 with h₀ | ⟨j,⟨hj,hja,hm,_,_⟩,he⟩
    · exact h₀
    have eq : j = i := (need ⟨j,hja⟩ hj).mp hm
    omega

/-- The four lengths give two incomparable tags and two common lower bounds. -/
theorem illustration_tags :
    tag 2 6 55 1 = (2,0) ∧ tag 2 6 55 3 = (1,0) ∧
    tag 2 6 55 7 = (0,0) ∧ tag 2 6 55 23 = (1,1) := by
  have data : digits 1 1 2 ∧ digits 3 2 1 ∧ digits 7 3 0 ∧ digits 23 5 1 := by
    refine ⟨?_,?_,?_,?_⟩ <;> unfold digits requested Need saturated <;> decide +kernel
  obtain ⟨h₁,h₃,h₇,h₂₃⟩ := data
  exact ⟨read_tag h₁,read_tag h₃,read_tag h₇,read_tag h₂₃⟩

/-- In the progression of rows with maximum 55, only row 246 has this spectrum. -/
theorem illustration_exact (m : ℕ) :
    spectrum 2 6 (54+64*m) = {3,7,55} ↔ m = 3 := by
  have hb : 55 < 2^(Nat.factorization 55 2+6) := by decide +kernel
  have row : rowAt 2 6 55 m = 54+64*m := by
    rw [rowAt,show Nat.factorization 55 2 = 0 by decide +kernel]
    rfl
  have test (x : ℕ) (hx : x ∈ ({1,3,7,23} : Finset ℕ)) :=
    tagged Nat.prime_two (by decide) (by decide) hb
      (show x ∈ shorter 2 6 55 by rwa [illustration_data.2.1]) m
  obtain ⟨t₁,t₃,t₇,t₂₃⟩ := illustration_tags
  have h₁ := test 1 (by decide)
  have h₃ := test 3 (by decide)
  have h₇ := test 7 (by decide)
  have h₂₃ := test 23 (by decide)
  rw [t₁] at h₁
  rw [t₃] at h₃
  rw [t₇] at h₇
  rw [t₂₃] at h₂₃
  constructor
  · intro he
    have hs : present 2 6 55 m = {3,7} := by rw [present,row,he]; decide
    have yes : Pass 2 1 0 m := h₃.mp (by rw [hs]; decide)
    have no : ¬ Pass 2 2 0 m := mt h₁.mpr (by rw [hs]; decide)
    have lo : 2 ≤ m := Nat.pow_le_of_le_log yes.1.ne' yes.2.1
    have hi : m < 4 := by
      by_contra! hm
      exact no ⟨yes.1,Nat.le_log_of_pow_le (by decide) hm,Or.inl rfl⟩
    rcases (show m = 2 ∨ m = 3 by omega) with rfl | h
    · have fail : ¬ Pass 2 1 1 2 := mt h₂₃.mpr (by rw [hs]; decide)
      exact (fail (by unfold Pass; decide +kernel)).elim
    exact h
  · rintro rfl
    have hs : present 2 6 55 3 = {3,7} := by
      apply Subset.antisymm
      · intro x hx
        have sub := present_subset Nat.prime_two (by decide) (by decide) hb 3 hx
        simp only [illustration_data.2.1,mem_insert,mem_singleton] at sub
        rcases sub with rfl | rfl | rfl | rfl
        · have h : ¬ Pass 2 2 0 3 := by unfold Pass; decide +kernel
          exact (h (h₁.mp hx)).elim
        · decide
        · decide
        · have h : ¬ Pass 2 1 1 3 := by unfold Pass; decide +kernel
          exact (h (h₂₃.mp hx)).elim
      · rw [insert_subset_iff,singleton_subset_iff,h₃,h₇]
        unfold Pass
        decide +kernel
    rw [← row,← present_full Nat.prime_two (by decide) (by decide) hb,hs]
    decide

end Runs
