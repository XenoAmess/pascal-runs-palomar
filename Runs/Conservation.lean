module

public import Runs.Frequency

@[expose] public section

namespace Runs
open Finset

variable {p a n i x y j l m : ℕ}

noncomputable def liveSet (p a n : ℕ) : Finset ℕ := by
  classical
  exact (range (n+1)).filter fun j => Live p a n j

theorem mem_liveSet : j ∈ liveSet p a n ↔ j ≤ n ∧ Live p a n j := by
  classical
  simp [liveSet]

/-- Starting at a live column, extend left as far as possible.
The aligned block from that start must contain the original column. -/
theorem run_cover (hp : p.Prime) (hj : j ∈ liveSet p a n) :
    ∃ x l, Run p a n x l ∧ x ≤ j ∧ j < x+l := by
  classical
  obtain ⟨hjn,hj⟩ := mem_liveSet.mp hj
  have seek : ∃ x, x ≤ j ∧ ∀ t, x ≤ t → t ≤ j → Live p a n t := by
    refine ⟨j, le_rfl, fun t h₁ h₂ => ?_⟩
    rwa [le_antisymm h₂ h₁]
  let x := Nat.find seek
  have h : x ≤ j ∧ ∀ t, x ≤ t → t ≤ j → Live p a n t := Nat.find_spec seek
  have left : x = 0 ∨ ¬ Live p a n (x-1) := by
    by_cases hx : x = 0
    · exact Or.inl hx
    right
    intro prev
    apply Nat.find_min seek (show x-1 < x by omega)
    refine ⟨by omega, fun t ht htj => ?_⟩
    by_cases he : t = x-1
    · rwa [he]
    exact h.2 _ (by omega) htj
  have hx := le_trans h.1 hjn
  have hv := (live_iff hp hx).mp (h.2 x le_rfl h.1)
  let i := a - v p n x
  have hi : 0 < i := Nat.sub_pos_of_lt hv
  have ha : v p n x + i = a := Nat.add_sub_of_le hv.le
  have run := block hp hi hx ((boundary hp hi ha hx).mp left) ha
  exact ⟨x, L p n i, run, h.1, lt_of_not_ge fun le =>
    run.2.2.2.2 (h.2 _ (Nat.le_add_right _ _) le)⟩

/-- Intersecting runs have the same left endpoint. -/
theorem run_start_unique (hx : Run p a n x l) (hy : Run p a n y m)
    (hxj : x ≤ j) (hjx : j < x+l) (hyj : y ≤ j) (hjy : j < y+m) : x = y := by
  rcases lt_trichotomy x y with h|h|h
  · have t := hx.2.2.1 (y-1-x) (by omega)
    rw [Nat.add_sub_of_le (by omega)] at t
    exact ((hy.2.2.2.1.resolve_left (by omega)) t).elim
  · exact h
  · have t := hy.2.2.1 (x-1-y) (by omega)
    rw [Nat.add_sub_of_le (by omega)] at t
    exact ((hx.2.2.2.1.resolve_left (by omega)) t).elim

/-- Marking an offset in each run counts the live columns exactly once. -/
theorem conservation (hp : p.Prime) :
    (liveSet p a n).card =
    ∑ i ∈ Icc 1 a, L p n i * (hist p (n / p^(E p n+i)) (a-i)).card := by
  let marks := (Icc 1 a).sigma (α := fun _ => ℕ × ℕ)
    (fun i => range (L p n i) ×ˢ layer p a n i)
  have parts {i r x : ℕ} : (⟨i,r,x⟩ : Σ _ : ℕ, ℕ × ℕ) ∈ marks ↔
      (1 ≤ i ∧ i ≤ a) ∧ r < L p n i ∧ x ∈ layer p a n i := by
    simp only [marks, mem_sigma, mem_product, mem_range, mem_Icc]
  have whole {x i : ℕ} (hi : 1 ≤ i) (hx : x ∈ layer p a n i) : Run p a n x (L p n i) := by
    obtain ⟨hn,hd,hv⟩ := mem_layer.mp hx
    exact block hp hi hn hd hv
  have total : marks.card = (liveSet p a n).card := by
    apply card_bij (fun t _ => t.2.2 + t.2.1)
    · rintro ⟨i,r,x⟩ h
      obtain ⟨⟨hi,_⟩,hr,hx⟩ := parts.mp h
      have run := whole hi hx
      have := run.2.1
      exact mem_liveSet.mpr ⟨show x+r ≤ n by omega, run.2.2.1 r hr⟩
    · rintro ⟨i,r,x⟩ h ⟨k,s,y⟩ h' (eq : x+r = y+s)
      obtain ⟨⟨hi,_⟩,hr,hx⟩ := parts.mp h
      obtain ⟨⟨hk,_⟩,hs,hy⟩ := parts.mp h'
      have hxy := run_start_unique (j := x+r) (whole hi hx) (whole hk hy)
        (by omega) (by omega) (by omega) (by omega)
      subst y
      have := (mem_layer.mp hx).2.2
      have := (mem_layer.mp hy).2.2
      have hik : i = k := by omega
      have hrs : r = s := by omega
      subst k s
      rfl
    · intro j hj
      obtain ⟨x,l,h,hx,hj'⟩ := run_cover hp hj
      obtain ⟨i,hi,hia,rfl,hx'⟩ := (run_iff hp).mp h
      exact ⟨⟨i,j-x,x⟩, parts.mpr ⟨⟨hi,hia⟩,by omega,mem_layer.mpr hx'⟩, Nat.add_sub_of_le hx⟩
  rw [← total]
  unfold marks
  rw [card_sigma]
  refine sum_congr rfl fun i hi => ?_
  rw [card_product, card_range, layer_size hp (mem_Icc.mp hi).2]

end Runs
