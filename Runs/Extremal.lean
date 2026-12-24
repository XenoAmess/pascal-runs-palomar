module

public import Runs.Frequency
public import Runs.Support
public import Runs.First

@[expose] public section

namespace Runs
open Finset
variable {p a n i : ℕ}

theorem last_layer (p a n : ℕ) : 0 ∈ layer p a n a := by
  simp [mem_layer, v]

theorem layer_iff (hp : p.Prime) (hi : i < a) :
    (layer p a n i).Nonempty ↔
      ∃ k, i ≤ k ∧ n / p^(E p n+k) % p < p-1 ∧ p^(E p n+k+(a-i)) ≤ n := by
  have hm : n < p^n := Nat.lt_pow_self hp.one_lt
  have s := support_iff (n:=n) (b:=E p n+i) hp.one_lt (show 0 < a-i by omega) hm
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨h,hd,hv⟩ := mem_layer.mp hx
    rw [count hp h hm] at hv
    obtain ⟨k,hk,h₁,h₂⟩ := s.mp ⟨x,h,hd,show (B p n x n).card = a-i by omega⟩
    refine ⟨k-E p n, by omega, ?_⟩
    rwa [Nat.add_sub_of_le (show E p n ≤ k by omega), and_iff_right h₁]
  · rintro ⟨k,hk,h₁,h₂⟩
    obtain ⟨x,h,hd,hv⟩ := s.mpr ⟨E p n+k,by omega,h₁,h₂⟩
    refine ⟨x,mem_layer.mpr ⟨h,hd,?_⟩⟩
    rw [count hp h hm]
    change (B p n x n).card = a-i at hv
    omega

theorem mono_L {j : ℕ} (h : i ≤ j) : L p n i ≤ L p n j := by
  have d := pow_dvd_pow p (Nat.add_le_add_left h (E p n))
  unfold L
  exact Nat.add_le_add_right (le_trans (Nat.mod_mod_of_dvd n d).symm.le (Nat.mod_le _ _)) _

theorem sharp_iff (hp : p.Prime) :
    (spectrum p a n).card = a ↔ Rich p a n (E p n) := by
  have hsize : (Icc 1 a).card = a := by rw [Nat.card_Icc]; omega
  have sub : layers p a n ⊆ Icc 1 a := filter_subset _ _
  constructor
  · intro eq
    have h : (layers p a n).card = a := by
      have h₁ := card_le_card sub
      have h₂ : (spectrum p a n).card ≤ (layers p a n).card := card_image_le
      omega
    have all := eq_of_subset_of_card_le sub (le_of_eq (hsize.trans h.symm))
    have inj : Set.InjOn (L p n) ↑(layers p a n) := card_image_iff.mp (eq.trans h.symm)
    rw [all] at inj
    constructor
    · intro i hi hia
      apply (length_step hp.two_le _ _ _).mp
      exact lt_of_le_of_ne (mono_L (Nat.le_succ i)) (fun e =>
        (Nat.ne_of_lt (Nat.lt_succ_self i)) (inj (mem_Icc.mpr ⟨hi, hia.le⟩)
          (mem_Icc.mpr ⟨by omega, hia⟩) e))
    · intro i hi hia
      have m : i ∈ layers p a n := all.symm ▸ (mem_Icc.mpr ⟨hi, hia.le⟩ : i ∈ Icc 1 a)
      exact (layer_iff hp hia).mp (mem_filter.mp m).2
  · intro r
    have all : layers p a n = Icc 1 a := by
      apply filter_eq_self.mpr
      intro i hi
      obtain ⟨hi, hia⟩ := mem_Icc.mp hi
      rcases hia.eq_or_lt with rfl | lt
      · exact ⟨0, last_layer _ _ _⟩
      · exact (layer_iff hp lt).mpr (r.2 i hi lt)
    have strict : ∀ i ∈ Icc 1 a, ∀ j ∈ Icc 1 a, i < j → L p n i < L p n j := by
      intro i hi j hj hij
      have hia := lt_of_lt_of_le hij (mem_Icc.mp hj).2
      exact lt_of_lt_of_le ((length_step hp.two_le _ _ _).mpr
        (r.1 i (mem_Icc.mp hi).1 hia)) (mono_L hij)
    rw [spectrum, all]
    refine Eq.trans ?_ hsize
    apply card_image_iff.mpr
    intro i hi j hj h
    exact le_antisymm (le_of_not_gt (fun lt => (strict _ hj _ hi lt).ne h.symm))
      (le_of_not_gt (fun lt => (strict _ hi _ hj lt).ne h))

theorem prime_case (hp : p.Prime) (n : ℕ) : (spectrum p 1 n).card = 1 := by
  rw [sharp_iff hp]
  constructor <;> intro i h k <;> omega

theorem first (hp : p.Prime) (ha : 2 ≤ a) :
    IsLeast {n | (spectrum p a n).card = a} (firstRow p a) := by
  constructor
  · apply (sharp_iff hp).mpr
    rw [E, Nat.factorization_eq_zero_of_not_dvd (firstRow_unit hp ha)]
    exact firstRow_rich hp ha
  · intro n h
    exact firstRow_le hp ha ((sharp_iff hp).mp h)
end Runs
