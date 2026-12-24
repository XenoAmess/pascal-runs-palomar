module

public import Runs.Exact

@[expose] public section

namespace Runs
open Finset

/-- Number of indices below `M` whose set contains the requested set. -/
def hits (f : ℕ → Finset ℕ) (M : ℕ) (S : Finset ℕ) :=
  ((range M).filter fun m => S ⊆ f m).card

/-- Number of indices below `M` whose set equals the requested set. -/
def exactHits (f : ℕ → Finset ℕ) (M : ℕ) (S : Finset ℕ) :=
  ((range M).filter fun m => f m = S).card

/-- Two forbidden elements suffice for this inclusion-exclusion identity,
even when the elements coincide. -/
theorem four_terms {f : ℕ → Finset ℕ} {S : Finset ℕ} {x y : ℕ}
    (h : ∀ m, f m = S ↔ S ⊆ f m ∧ x ∉ f m ∧ y ∉ f m) (M : ℕ) :
    exactHits f M S + hits f M (insert x S) + hits f M (insert y S) =
      hits f M S + hits f M (insert x (insert y S)) := by
  simp only [exactHits, hits, card_eq_sum_ones, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro m _
  by_cases hs : S ⊆ f m <;> by_cases hx : x ∈ f m <;> by_cases hy : y ∈ f m <;>
    simp [h m, insert_subset_iff, hs, hx, hy]

theorem top_hits {f : ℕ → Finset ℕ} {S : Finset ℕ}
    (h : ∀ m, f m ⊆ S) (M : ℕ) : exactHits f M S = hits f M S := by
  apply congrArg Finset.card
  apply filter_congr
  intro m _
  exact ⟨fun he => he.symm.subset, fun hs => Subset.antisymm (h m) hs⟩

theorem hits_complement (f : ℕ → Finset ℕ) (M : ℕ) (S : Finset ℕ) :
    hits f M S + ((range M).filter fun m => ¬ S ⊆ f m).card = M := by
  rw [hits, card_filter_add_card_filter_not, card_range]

end Runs
