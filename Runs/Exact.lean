module

public import Runs.Minimal
public import Runs.Targets

@[expose] public section

namespace Runs
open Finset
open scoped Classical

variable {p a u m r b l R B : ℕ} {S : Finset ℕ}

/-- An individual shorter length belongs at the pivot precisely when both
of its digit statistics lie below the specified thresholds. -/
theorem pivot_member (hp : p.Prime) (ha : 0 < a) (hu : 0 < u)
    (hb : u < p^(u.factorization p+a)) (hl : l ∈ envelope p a u) (hne : l ≠ u)
    (hbr : b ≤ r) (h : stats p a u {l} R B) :
    l ∈ spectrum p a (rowAt p a u (pivot p r b)) ↔ R ≤ r ∧ B ≤ b := by
  rw [← singleton_subset_iff, targets_iff hp ha hu hb (singleton_subset_iff.mpr hl)
    ⟨l,mem_singleton_self _,hne⟩ h, pivot_iff hp hbr (suffix_le h)]

theorem maximum_mem (hp : p.Prime) (ha : 0 < a) (hu : 0 < u)
    (hb : u < p^(u.factorization p+a)) (m : ℕ) :
    u ∈ spectrum p a (rowAt p a u m) := by
  have h := (max_length (n:=rowAt p a u m) hp ha).1
  rw [(row_data hp ha hu hb m).2.1, ← spectrum_eq hp] at h
  exact h

/-- The pivot realizes the unique least spectrum under inclusion among all
rows of the given maximum meeting a request. -/
theorem least_spectrum (hp : p.Prime) (ha : 0 < a) (hu : 0 < u)
    (hb : u < p^(u.factorization p+a)) (hs : S ⊆ envelope p a u)
    (hx : ∃ l ∈ S, l ≠ u) (st : stats p a u S r b) :
    let T := spectrum p a (rowAt p a u (pivot p r b))
    insert u S ⊆ T ∧
      ∀ m, S ⊆ spectrum p a (rowAt p a u m) → T ⊆ spectrum p a (rowAt p a u m) := by
  have hbr := suffix_le st
  constructor
  · apply insert_subset (maximum_mem hp ha hu hb _)
    rw [targets_iff hp ha hu hb hs hx st, pivot_iff hp hbr hbr]
    exact ⟨le_rfl,le_rfl⟩
  · intro m hm l hl
    by_cases heq : l = u
    · exact heq.symm ▸ maximum_mem hp ha hu hb m
    have he := upper_envelope (n:=rowAt p a u (pivot p r b)) hp ha hl
    rw [(row_data hp ha hu hb _).2.1] at he
    obtain ⟨R,B,h,_,_⟩ := stats_exist p a u {l}
    obtain ⟨hr,hb'⟩ := (pivot_member hp ha hu hb he heq hbr h).mp hl
    rw [← singleton_subset_iff, targets_iff hp ha hu hb (singleton_subset_iff.mpr he)
      ⟨l,mem_singleton_self _,heq⟩ h]
    exact pass_mono hr hb' ((targets_iff hp ha hu hb hs hx st m).mp hm)

/-- A single explicitly specified row decides exact realizability of a spectrum. -/
theorem exact_iff (hp : p.Prime) (ha : 0 < a) (hu : 0 < u)
    (hb : u < p^(u.factorization p+a)) (hs : S ⊆ envelope p a u)
    (hx : ∃ l ∈ S, l ≠ u) (st : stats p a u S r b) :
    (∃ n, IsGreatest (Lengths p a n) u ∧ spectrum p a n = insert u S) ↔
      spectrum p a (rowAt p a u (pivot p r b)) = insert u S := by
  constructor
  · rintro ⟨n,hmax,he⟩
    obtain ⟨m,rfl,_⟩ := (fixed_longest hp ha hu hb).mp hmax
    obtain ⟨hlo,hhi⟩ := least_spectrum hp ha hu hb hs hx st
    exact Subset.antisymm ((hhi m (he.symm ▸ subset_insert _ _)).trans he.subset) hlo
  · intro he
    refine ⟨rowAt p a u (pivot p r b),?_,he⟩
    have h := max_length (n:=rowAt p a u (pivot p r b)) hp ha
    rwa [(row_data hp ha hu hb _).2.1] at h

theorem count_initial (hp : p.Prime) (ha : 0 < a) (hu : 0 < u)
    (hb : u < p^(u.factorization p+a)) (hs : S ⊆ envelope p a u)
    (hx : ∃ l ∈ S, l ≠ u) (st : stats p a u S r b) {M : ℕ} (hM : M ≤ p^r) :
    ((range M).filter fun m => ¬ S ⊆ spectrum p a (rowAt p a u m)).card = M := by
  rw [filter_eq_self.mpr, card_range]
  intro m hm h
  exact (mem_range.mp hm).not_ge (hM.trans ((census hp ha hu hb hs hx st).1.2 h))

end Runs
