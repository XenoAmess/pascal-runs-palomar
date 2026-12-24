module

public import Runs.Order
public import Runs.Four

@[expose] public section

namespace Runs
open Finset

variable {p a u x y m : ℕ} {S : Finset ℕ}

/-- Two missing lengths such that each undesired candidate forces one of them. -/
def Exclusions (p a u : ℕ) (S : Finset ℕ) (x y : ℕ) : Prop :=
  let U := shorter p a u \ S
  x ∈ U ∧ y ∈ U ∧ ∀ z ∈ U, tag p a u x ≤ tag p a u z ∨ tag p a u y ≤ tag p a u z

theorem pick {U : Finset ℕ} (hu : U.Nonempty) (f : ℕ → ℕ × ℕ)
    (cond : ℕ → Prop) (chain : ∀ x y, cond x → cond y → (f x).1 ≤ (f y).1 → f x ≤ f y) :
    ∃ x ∈ U, ∀ z ∈ U, cond z → f x ≤ f z := by
  classical
  by_cases h : (U.filter cond).Nonempty
  · obtain ⟨x,hx,hm⟩ := exists_min_image _ (fun z => (f z).1) h
    obtain ⟨hu,hc⟩ := mem_filter.mp hx
    exact ⟨x,hu,fun z hz hz' => chain x z hc hz' (hm z (mem_filter.mpr ⟨hz,hz'⟩))⟩
  obtain ⟨x,hx⟩ := hu
  exact ⟨x,hx,fun z hz hz' => (h ⟨z,mem_filter.mpr ⟨hz,hz'⟩⟩).elim⟩

variable (hp : p.Prime) (ha : 0 < a) (hu : 0 < u) (hb : u < p^(u.factorization p+a))
include hp ha hu hb

/-- Translate the count of shorter lengths back to the exact set of run lengths. -/
theorem exact_as_spectrum (hs : S ⊆ shorter p a u) (M : ℕ) :
    exactHits (present p a u) M S =
    ((range M).filter fun m => spectrum p a (rowAt p a u m) = insert u S).card := by
  apply congrArg Finset.card
  apply filter_congr
  intro m _
  constructor
  · intro he
    rw [← present_full hp ha hu hb m, he]
  · intro he
    have hn : u ∉ S := fun h => (mem_erase.mp (hs h)).1 rfl
    rw [present,he,erase_insert hn]

theorem two_exclusions (hne : (shorter p a u \ S).Nonempty) :
    ∃ x y, Exclusions p a u S x y := by
  obtain ⟨x,hx,lo⟩ := pick hne (tag p a u) (fun z => (tag p a u z).2 = 0)
    (fun _ _ hx _ le => Prod.le_def.mpr ⟨le,hx ▸ Nat.zero_le _⟩)
  obtain ⟨y,hy,diag⟩ := pick hne (tag p a u) (fun z => (tag p a u z).2 ≠ 0) (by
    intro v w hv hw hle
    have eq := (tag_shape hp ha hu hb w).resolve_left hw
    exact Prod.le_def.mpr ⟨hle,eq.symm ▸ (suffix_le (tag_spec p a u v)).trans hle⟩)
  refine ⟨x,y,hx,hy,fun z hz => ?_⟩
  by_cases h : (tag p a u z).2 = 0
  · exact Or.inl (lo z hz h)
  · exact Or.inr (diag z hz h)

theorem exact_by_exclusion (h : Exclusions p a u S x y) (m : ℕ) :
    present p a u m = S ↔
      S ⊆ present p a u m ∧ x ∉ present p a u m ∧ y ∉ present p a u m := by
  obtain ⟨hx,hy,cov⟩ := h
  obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
  obtain ⟨hy,hy'⟩ := mem_sdiff.mp hy
  constructor
  · intro he
    rw [he]
    exact ⟨Subset.rfl,hx',hy'⟩
  · rintro ⟨hs,noX,noY⟩
    refine Subset.antisymm (fun z hz => ?_) hs
    by_contra hnot
    have hu' := present_subset hp ha hu hb m hz
    rcases cov z (mem_sdiff.mpr ⟨hu',hnot⟩) with h|h
    · exact noX ((forces_iff hp ha hu hb hx hu').mpr h m hz)
    · exact noY ((forces_iff hp ha hu hb hy hu').mpr h m hz)

/-- Exact frequencies require at most four containment counts at the same cutoff. -/
theorem distribution (h : Exclusions p a u S x y) (M : ℕ) :
    let f := present p a u
    exactHits f M S + hits f M (insert x S) + hits f M (insert y S) =
      hits f M S + hits f M (insert x (insert y S)) :=
  four_terms (exact_by_exclusion hp ha hu hb h) M

theorem distribution_one (h : Exclusions p a u S x x) (M : ℕ) :
    exactHits (present p a u) M S + hits (present p a u) M (insert x S) =
      hits (present p a u) M S := by
  have he := distribution hp ha hu hb h M
  simp only [insert_idem] at he
  exact Nat.add_right_cancel he

theorem distribution_top (M : ℕ) :
    exactHits (present p a u) M (shorter p a u) = hits (present p a u) M (shorter p a u) :=
  top_hits (present_subset hp ha hu hb) M

omit hp ha hu hb in
theorem hits_by_complement (hs : S ⊆ shorter p a u) (M : ℕ) :
    hits (present p a u) M S +
    ((range M).filter fun m => ¬ S ⊆ spectrum p a (rowAt p a u m)).card = M := by
  have h (m : ℕ) : S ⊆ present p a u m ↔ S ⊆ spectrum p a (rowAt p a u m) := by
    constructor
    · exact fun sub => sub.trans (erase_subset _ _)
    · exact fun sub _ hx => mem_erase.mpr ⟨(mem_erase.mp (hs hx)).1, sub hx⟩
  simp only [← h]
  exact hits_complement _ _ _

omit hp ha hu hb in
theorem hits_empty (p a u M : ℕ) : hits (present p a u) M ∅ = M := by
  simp [hits]

end Runs
