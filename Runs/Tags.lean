module

public import Runs.Exact

@[expose] public section

namespace Runs
open Finset

/-- The two digit statistics of a single candidate length. -/
noncomputable def tag (p a u l : ℕ) : ℕ × ℕ :=
  let h := stats_exist p a u {l}
  ⟨h.choose, h.choose_spec.choose⟩

theorem tag_spec (p a u l : ℕ) :
    stats p a u {l} (tag p a u l).1 (tag p a u l).2 :=
  (stats_exist p a u {l}).choose_spec.choose_spec.1

theorem tag_of_stats {p a u x r b : ℕ} (h : stats p a u {x} r b) :
    tag p a u x = (r,b) := by
  have ht := tag_spec p a u x
  exact Prod.ext (ht.1.unique h.1) (ht.2.unique h.2)

/-- A nonzero terminal streak of a single length is its longest streak.
The first index of this length precludes any earlier start. -/
theorem tag_shape {p a u : ℕ} (hp : p.Prime) (ha : 0 < a) (hu : 0 < u)
    (hb : u < p^(u.factorization p+a)) (l : ℕ) :
    (tag p a u l).2 = 0 ∨ (tag p a u l).2 = (tag p a u l).1 := by
  have h := tag_spec p a u l
  rcases h.2.1 with h₀ | ⟨i,⟨hi,hia,⟨need,mi⟩,_,_⟩,he⟩
  · exact Or.inl h₀
  right
  refine le_antisymm (suffix_le h) ?_
  rcases h.1.1 with h₀ | ⟨j,hj,hja,⟨_,mj⟩,hbound,_⟩
  · exact h₀ ▸ Nat.zero_le _
  suffices i ≤ j by omega
  by_contra! hji
  obtain ⟨hE,hL,_⟩ := row_data hp ha hu hb 0
  simp only [rowAt, mul_zero, add_zero] at hE hL
  have eq : L p (u-1) j = L p (u-1) i := by
    rw [candidate_at hp ha hL hj hja.le, candidate_at hp ha hL hi hia.le,
      mem_singleton.mp mj, mem_singleton.mp mi]
  rcases need with h₁ | hd
  · omega
  rw [← hE] at hd
  have step : L p (u-1) (i-1) < L p (u-1) (i-1+1) :=
    (length_step hp.two_le _ _ _).mpr hd
  rw [Nat.sub_add_cancel hi] at step
  exact (lt_of_le_of_lt (mono_L (by omega : j ≤ i-1)) step).ne eq

/-- Restriction to one requested length cannot increase either statistic. -/
theorem tag_le {p a u r b x : ℕ} {S : Finset ℕ}
    (h : stats p a u S r b) (hx : x ∈ S) :
    (tag p a u x).1 ≤ r ∧ (tag p a u x).2 ≤ b := by
  have ht := tag_spec p a u x
  have sub : ({x} : Finset ℕ) ⊆ S := singleton_subset_iff.mpr hx
  constructor
  · apply h.1.2
    rcases ht.1.1 with h₀ | ⟨i,hi,hia,⟨need,mem⟩,rest⟩
    · exact Or.inl h₀
    exact Or.inr ⟨i,hi,hia,⟨need,sub mem⟩,rest⟩
  · apply h.2.2
    rcases ht.2.1 with h₀ | ⟨i,⟨hi,hia,⟨need,mem⟩,rest⟩,he⟩
    · exact Or.inl h₀
    exact Or.inr ⟨i,⟨hi,hia,⟨need,sub mem⟩,rest⟩,he⟩

/-- Both statistics are attained by individual lengths, possibly different ones. -/
theorem tag_max {p a u r b : ℕ} {S : Finset ℕ}
    (h : stats p a u S r b) (hs : S.Nonempty) :
    (∃ x ∈ S, (tag p a u x).1 = r) ∧ (∃ y ∈ S, (tag p a u y).2 = b) := by
  obtain ⟨z,hz⟩ := hs
  constructor
  · rcases h.1.1 with h₀ | ⟨i,hi,hia,⟨need,mem⟩,rest⟩
    · exact ⟨z,hz,le_antisymm (tag_le h hz).1 (by omega)⟩
    refine ⟨_,mem,le_antisymm (tag_le h mem).1 ?_⟩
    exact (tag_spec _ _ _ _).1.2 (Or.inr ⟨i,hi,hia,⟨need,mem_singleton_self _⟩,rest⟩)
  · rcases h.2.1 with h₀ | ⟨i,⟨hi,hia,⟨need,mem⟩,rest⟩,he⟩
    · exact ⟨z,hz,le_antisymm (tag_le h hz).2 (by omega)⟩
    refine ⟨_,mem,le_antisymm (tag_le h mem).2 ?_⟩
    exact (tag_spec _ _ _ _).2.2 (Or.inr ⟨i,⟨hi,hia,⟨need,mem_singleton_self _⟩,rest⟩,he⟩)

end Runs
