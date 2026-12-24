module
public import Runs.Conservation

@[expose] public section
namespace Runs
open Finset
variable {p a n l d i x j : ℕ}

/-- The actual marked columns, partitioned by their exact valuation. -/
theorem partition_valuation (hp : p.Prime) :
    liveSet p a n = (range a).biUnion (hist p n) := by
  ext x
  rw [mem_liveSet, mem_biUnion]
  simp only [hist,mem_filter,mem_range,Nat.lt_succ_iff]
  constructor
  · rintro ⟨h,hv⟩
    exact ⟨v p n x, (live_iff hp h).mp hv,h,rfl⟩
  · rintro ⟨i,hi,h,hv⟩
    exact ⟨h,(live_iff hp h).mpr (hv ▸ hi)⟩

theorem mass (hp : p.Prime) :
    ∑ d ∈ range a, (hist p n d).card =
    ∑ i ∈ Icc 1 a, L p n i * (hist p (n / p^(E p n+i)) (a-i)).card := by
  rw [← conservation hp, partition_valuation hp, card_biUnion]
  apply pairwiseDisjoint_iff.mpr
  rintro i _ j _ ⟨x,h⟩
  simp only [mem_inter,hist,mem_filter] at h
  exact h.1.2.symm.trans h.2.2

/-- Positions of valuation d that belong to a run of length l. -/
noncomputable def joint (p a n l d : ℕ) : Finset ℕ := by
  classical
  exact (range (n+1)).filter fun j => v p n j = d ∧
    ∃ x, Run p a n x l ∧ x ≤ j ∧ j < x+l

def offsets (p a l d i : ℕ) : Finset ℕ :=
  if a-i ≤ d then hist p (l-1) (d-(a-i)) else ∅

theorem mem_offsets (hl : 0 < l) :
    j ∈ offsets p a l d i ↔ j < l ∧ a-i + v p (l-1) j = d := by
  unfold offsets
  split
  · simp only [hist, mem_filter, mem_range]
    omega
  · simp only [notMem_empty, false_iff]
    omega

theorem joint_count (hp : p.Prime) (hl : 0 < l) :
    (joint p a n l d).card =
    ∑ i ∈ Icc 1 a with L p n i = l,
      (hist p (n / p^(E p n+i)) (a-i)).card *
        (if a-i ≤ d then (hist p (l-1) (d-(a-i))).card else 0) := by
  classical
  let levels := (Icc 1 a).filter (fun i => L p n i = l)
  let marks := levels.sigma (α := fun _ => ℕ × ℕ)
    (fun i => layer p a n i ×ˢ offsets p a l d i)
  have info {i x r : ℕ} : (⟨i,x,r⟩ : Σ _ : ℕ, ℕ × ℕ) ∈ marks ↔
      (1 ≤ i ∧ i ≤ a) ∧ x ∈ layer p a n i ∧ L p n i = l ∧ r < l ∧ v p n (x+r) = d := by
    simp only [marks,levels,mem_sigma,mem_filter,mem_Icc,mem_product,mem_offsets hl]
    suffices h : ∀ (_ : i ≤ a), x ∈ layer p a n i → L p n i = l → r < l →
        v p n (x+r) = a-i + v p (l-1) r by
      constructor
      · rintro ⟨⟨H,he⟩,hx,hr,hv⟩
        exact ⟨H,hx,he,hr,(h H.2 hx he hr).trans hv⟩
      · rintro ⟨H,hx,he,hr,hv⟩
        exact ⟨⟨H,he⟩,hx,hr,(h H.2 hx he hr).symm.trans hv⟩
    intro hi hx he hr
    obtain ⟨hn,hd,hv⟩ := mem_layer.mp hx
    unfold L at he
    rw [profile hp hn hd (show r ≤ n % p^(E p n+i) by omega),
      show v p n x = a-i by omega, show l-1 = n%p^(E p n+i) by omega]
  have whole {i x r : ℕ} (h : (⟨i,x,r⟩ : Σ _ : ℕ, ℕ × ℕ) ∈ marks) : Run p a n x l := by
    obtain ⟨⟨hi,hj⟩,hx,he,_⟩ := info.mp h
    exact (run_iff hp).mpr ⟨i,hi,hj,he.symm,mem_layer.mp hx⟩
  have eq : marks.card = (joint p a n l d).card := by
    apply card_bij (fun t _ => t.2.1 + t.2.2)
    · rintro ⟨i,x,r⟩ h
      obtain ⟨_,_,_,hr,hv⟩ := info.mp h
      have hx := whole h
      rw [joint,mem_filter,mem_range]
      dsimp only
      exact ⟨by have := hx.2.1; omega,hv,x,hx,by omega,by omega⟩
    · rintro ⟨i,x,r⟩ h ⟨k,y,s⟩ h' (he : x+r = y+s)
      obtain ⟨_,hx,_,hr,_⟩ := info.mp h
      obtain ⟨_,hy,_,hs,_⟩ := info.mp h'
      have xy := run_start_unique (j:=x+r) (whole h) (whole h')
        (by omega) (by omega) (by omega) (by omega)
      subst y
      have := (mem_layer.mp hx).2.2
      have := (mem_layer.mp hy).2.2
      have ik : i = k := by omega
      have rs : r = s := by omega
      subst k s
      rfl
    · intro j hj
      rw [joint,mem_filter] at hj
      obtain ⟨_,hv,x,h,h₁,h₂⟩ := hj
      obtain ⟨i,hi,hj,he,hx⟩ := (run_iff hp).mp h
      refine ⟨⟨i,x,j-x⟩, info.mpr ⟨⟨hi,hj⟩,mem_layer.mpr hx,he.symm,by omega,?_⟩,
        Nat.add_sub_of_le h₁⟩
      rwa [Nat.add_sub_of_le h₁]
  rw [←eq]
  unfold marks
  rw [card_sigma]
  refine sum_congr rfl fun i hi => ?_
  rw [card_product,layer_size hp (mem_Icc.mp (mem_filter.mp hi).1).2,offsets]
  split <;> simp

theorem sample_total : (liveSet 2 3 18).card = 13 := by
  rw [conservation Nat.prime_two]
  decide +kernel

end Runs
