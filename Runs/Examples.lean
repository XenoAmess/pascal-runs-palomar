module

public import Runs.Tags

@[expose] public section

namespace Runs
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem first_examples :
    firstRow 2 3 = 38 ∧ firstRow 2 4 = 142 ∧ firstRow 3 4 = 120 ∧ firstRow 5 4 = 780 := by
  decide +kernel

theorem sample :
    E 2 18 = 0 ∧
    (L 2 18 1, layer 2 3 18 1) = (1,{4,6,12,14}) ∧
    (L 2 18 2, layer 2 3 18 2) = (3,{8}) ∧
    (L 2 18 3, layer 2 3 18 3) = (3,{0,16}) := by
  decide +kernel

theorem sample_runs :
    starts 2 3 18 1 = {4,6,12,14} ∧ starts 2 3 18 3 = {0,8,16} ∧
    spectrum 2 3 18 = {1,3} ∧ (starts 2 3 18 1).card = 4 ∧
    (starts 2 3 18 3).card = 3 := by
  rw [decompose Nat.prime_two, decompose Nat.prime_two]
  decide +kernel

/-- The example with two equal candidates and a bounded exceptional set. -/
theorem request_three :
    stats 2 3 3 {1} 1 0 ∧ ∀ m, 1 ∈ spectrum 2 3 (2+8*m) ↔ 2 ≤ m := by
  have hr : requested 2 3 {1} 1 := by
    exact ⟨Or.inl rfl,by decide +kernel⟩
  have h : saturated 2 (3-1) (Nat.factorization 3 2) 1 := by
    unfold saturated
    decide +kernel
  have h' : ¬ saturated 2 (3-1) (Nat.factorization 3 2) 2 := by
    unfold saturated
    decide +kernel
  have st : stats 2 3 3 {1} 1 0 := by
    constructor
    · constructor
      · exact Or.inr ⟨1,le_rfl,by decide,hr,by decide,fun k h₁ h₂ =>
          (show 1 = k by omega) ▸ h⟩
      · rintro t (rfl | ⟨i,hi,_,_,hl,_⟩)
        · exact Nat.zero_le _
        by_contra! ht
        rename_i H
        exact h' (H 2 (by omega) (by omega))
    · constructor
      · exact Or.inl rfl
      · rintro t (rfl | ⟨i,⟨_,hi,_,_,H⟩,ht⟩)
        · exact le_rfl
        exact (h' (H 2 (by omega) (by omega))).elim
  refine ⟨st,?_⟩
  intro m
  have hm := targets_iff Nat.prime_two (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) ⟨1,by simp,by decide⟩ st m
  rw [Finset.singleton_subset_iff] at hm
  have hrow : rowAt 2 3 3 m = 2+8*m := by rw [rowAt, show Nat.factorization 3 2 = 0 by decide +kernel]; rfl
  rw [hrow] at hm
  rw [hm]
  constructor
  · exact fun H => Nat.pow_le_of_le_log H.1.ne' H.2.1
  · intro H
    exact ⟨by omega,Nat.le_log_of_pow_le (by decide) H,Or.inl rfl⟩

theorem stats_seven {S : Finset ℕ} (hs : 1 ∈ S) : stats 2 3 7 S 2 2 := by
  have h : ∀ k, 1 ≤ k → k < 3 → saturated 2 (7-1) (Nat.factorization 7 2) k := by
    intro k h₁ h₂
    unfold saturated
    rcases (show k = 1 ∨ k = 2 by omega) with rfl|rfl <;> decide +kernel
  have hr : requested 2 7 S 1 := ⟨Or.inl rfl, by rw [show 7 % 2^(Nat.factorization 7 2+1) = 1 by decide +kernel]; exact hs⟩
  constructor
  · exact ⟨Or.inr ⟨1,le_rfl,by decide,hr,le_rfl,h⟩,by
      rintro t (rfl | ⟨i,hi,_,_,ht,_⟩) <;> omega⟩
  · exact ⟨Or.inr ⟨1,⟨le_rfl,by decide,hr,le_rfl,h⟩,rfl⟩,by
      rintro t (rfl | ⟨i,⟨hi,_,_,ht,_⟩,_⟩) <;> omega⟩

/-- A suffix obstruction persists in every higher digit interval. -/
theorem request_seven :
    stats 2 3 7 {1,3} 2 2 ∧
    IsLeast {m | ({1,3} : Finset ℕ) ⊆ spectrum 2 3 (6+8*m)} 4 ∧
    (∀ m : ℕ, 4 ≤ m → m < 8 →
      (¬ ({1,3} : Finset ℕ) ⊆ spectrum 2 3 (6+8*m) ↔ m = 5 ∨ m = 7)) := by
  have st := stats_seven (S:={1,3}) (by simp)
  have hs : ({1,3} : Finset ℕ) ⊆ envelope 2 3 7 := by decide +kernel
  have hx : ∃ l ∈ ({1,3} : Finset ℕ), l ≠ 7 := ⟨1, by simp, by decide⟩
  have hrow (m) : rowAt 2 3 7 m = 6+8*m := by rw [rowAt, show Nat.factorization 7 2 = 0 by decide +kernel]; rfl
  simp only [← hrow]
  refine ⟨st,(census Nat.prime_two (by decide) (by decide) (by decide +kernel) hs hx st).1,?_⟩
  intro m lo hi
  have hm := targets_iff Nat.prime_two (by decide) (by decide) (by decide +kernel) hs hx st m
  rw [hm, Pass, show Nat.log 2 m = 2 from Nat.log_eq_of_pow_le_of_lt_pow lo hi]
  norm_num
  omega

/-- In the family of maximum seven, a singleton forces length three. -/
theorem forced_three :
    (¬ ∃ n, IsGreatest (Lengths 2 3 n) 7 ∧ spectrum 2 3 n = {7,1}) ∧
    spectrum 2 3 22 = {3,7} := by
  have st := stats_seven (S:={1}) (by simp)
  have hs : ({1} : Finset ℕ) ⊆ envelope 2 3 7 := by decide +kernel
  have hx : ∃ l ∈ ({1} : Finset ℕ), l ≠ 7 := ⟨1, by simp, by decide⟩
  rw [exact_iff Nat.prime_two (by decide) (by decide) (by decide +kernel) hs hx st]
  decide +kernel

theorem tags_eight :
    tag 2 3 3 1 = (1,0) ∧ tag 2 3 7 1 = (2,2) ∧ tag 2 3 7 3 = (1,1) := by
  refine ⟨tag_of_stats request_three.1,
    tag_of_stats (stats_seven (S:={1}) (by simp)), tag_of_stats ?_⟩
  have hr : requested 2 7 {3} 2 := ⟨Or.inr (by decide +kernel),by decide +kernel⟩
  have bad : ∀ k, 2 ≤ k → k < 2+1 → saturated 2 (7-1) (Nat.factorization 7 2) k := by
    intro k lo hi
    rw [show k = 2 by omega]
    unfold saturated
    decide +kernel
  have start (i) (hi : 1 ≤ i) (h : requested 2 7 {3} i) : 2 ≤ i := by
    by_contra! lt
    rw [show i = 1 by omega] at h
    exact (show 7 % 2^(Nat.factorization 7 2 + 1) ∉ ({3} : Finset ℕ) by decide +kernel) h.2
  constructor
  · refine ⟨Or.inr ⟨2,by decide,by decide,hr,le_rfl,bad⟩,?_⟩
    rintro t (rfl | ⟨i,hi,_,h,ht,_⟩)
    · decide
    have := start _ hi h
    omega
  · refine ⟨Or.inr ⟨2,⟨by decide,by decide,hr,le_rfl,bad⟩,rfl⟩,?_⟩
    rintro t (rfl | ⟨i,⟨hi,_,h,ht,_⟩,_⟩)
    · decide
    have := start _ hi h
    omega

end Runs
