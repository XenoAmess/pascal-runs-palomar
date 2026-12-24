module

public import Runs.Envelope

@[expose] public section

namespace Runs
open Finset

/-- Among the indices from 1 to a, the first occurrence of each candidate length. -/
def Need (p n e i : ℕ) : Prop :=
  i = 1 ∨ 0 < n / p^(e+(i-1)) % p

theorem absent_step {p a n i : ℕ} (hp : p.Prime) (hn : p^(E p n+a) ≤ n)
    (hi : i < a) (h : ¬ (layer p a n i).Nonempty) : L p n i < L p n (i+1) := by
  apply (length_step hp.two_le _ _ _).mpr
  by_contra hd
  apply h
  apply (layer_iff hp hi).mpr
  refine ⟨i, le_rfl, ?_, ?_⟩
  · have := hp.one_lt
    omega
  · rwa [show E p n+i+(a-i) = E p n+a by omega]

/-- At or above the last cut, test the first layer for each requested length. -/
theorem subset_iff {p a n : ℕ} {S : Finset ℕ} (hp : p.Prime) (ha : 0 < a)
    (hn : p^(E p n+a) ≤ n) (hs : S ⊆ envelope p a (L p n a)) :
    S ⊆ spectrum p a n ↔
      ∀ i, 1 ≤ i → i < a → Need p n (E p n) i → L p n i ∈ S → (layer p a n i).Nonempty := by
  constructor
  · intro h i hi hia need mem
    obtain ⟨j,hj,eq⟩ := mem_image.mp (h mem)
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    rcases lt_trichotomy j i with lt | rfl | gt
    · have h₁ := (mem_Icc.mp hj).1
      rcases need with rfl | hd
      · omega
      have step : L p n (i-1) < L p n (i-1+1) := (length_step hp.two_le _ _ _).mpr hd
      rw [Nat.sub_add_cancel hi] at step
      exact False.elim ((lt_of_le_of_lt (mono_L (by omega : j ≤ i-1)) step).ne eq)
    · exact hj'
    · by_contra hempty
      exact (lt_of_lt_of_le (absent_step hp hn hia hempty) (mono_L gt)).ne eq.symm
  · intro h l hl
    rw [← candidates hp ha] at hs
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (hs hl)
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hi
    apply mem_image.mpr
    rcases h₂.eq_or_lt with rfl | lt
    · exact ⟨i, mem_filter.mpr ⟨hi, 0, last_layer _ _ _⟩, rfl⟩
    by_cases need : Need p n (E p n) i
    · exact ⟨i, mem_filter.mpr ⟨hi, h i h₁ lt need hl⟩, rfl⟩
    have hne : i ≠ 1 := fun e => need (.inl e)
    have hstep : ¬ L p n (i-1) < L p n (i-1+1) :=
      fun step => need (.inr ((length_step hp.two_le _ _ _).mp step))
    have prev : (layer p a n (i-1)).Nonempty := by
      by_contra hempty
      exact hstep (absent_step hp hn (by omega) hempty)
    rw [Nat.sub_add_cancel h₁] at hstep
    exact ⟨i-1, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, prev⟩,
      le_antisymm (mono_L (Nat.sub_le _ _)) (le_of_not_gt hstep)⟩

/-- Below the last cut only the final layer can occur. -/
theorem small_spectrum {p a n : ℕ} (hp : p.Prime) (ha : 0 < a) (hn : n < p^(E p n+a)) :
    spectrum p a n = {L p n a} := by
  have only : layers p a n = {a} := by
    ext i
    rw [layers, mem_filter, mem_Icc, mem_singleton]
    constructor
    · rintro ⟨⟨_,hi⟩,hm⟩
      rcases hi.eq_or_lt with eq | lt
      · exact eq
      obtain ⟨k,hk,_,hle⟩ := (layer_iff hp lt).mp hm
      exact False.elim (hn.not_ge (le_trans (Nat.pow_le_pow_right hp.pos (by omega)) hle))
    · rintro rfl
      exact ⟨⟨ha,le_rfl⟩,0,last_layer _ _ _⟩
  rw [spectrum, only, image_singleton]

end Runs
