module

public import Runs.Tags

@[expose] public section

namespace Runs
open Finset

/-- All shorter candidates, with repetitions removed. -/
def shorter (p a u : ℕ) := (envelope p a u).erase u

/-- The set of lengths strictly below the prescribed maximum in a row of its progression. -/
def present (p a u m : ℕ) := (spectrum p a (rowAt p a u m)).erase u

/-- Downward closure on the shorter candidates, including equal pairs. -/
def ClosedRequest (p a u : ℕ) (S : Finset ℕ) : Prop :=
  ∀ y ∈ S, ∀ x ∈ shorter p a u, tag p a u x ≤ tag p a u y → x ∈ S

variable {p a u x y m : ℕ} {S : Finset ℕ}
variable (hp : p.Prime) (ha : 0 < a) (hu : 0 < u) (hb : u < p^(u.factorization p+a))
include hp ha hu hb

theorem present_subset (m : ℕ) : present p a u m ⊆ shorter p a u := by
  intro l hl
  obtain ⟨hne,hmem⟩ := mem_erase.mp hl
  have he := upper_envelope hp ha hmem
  rw [(row_data hp ha hu hb _).2.1] at he
  exact mem_erase.mpr ⟨hne,he⟩

theorem present_full (m : ℕ) :
    insert u (present p a u m) = spectrum p a (rowAt p a u m) := by
  have h := (max_length (n:=rowAt p a u m) hp ha).1
  rw [(row_data hp ha hu hb _).2.1, ← spectrum_eq hp] at h
  exact insert_erase h

theorem present_zero : present p a u 0 = ∅ := by
  obtain ⟨he,hl,hq⟩ := row_data hp ha hu hb 0
  have small : rowAt p a u 0 < p^(E p (rowAt p a u 0)+a) := by
    rw [he, rowAt, mul_zero, add_zero]
    omega
  rw [present,small_spectrum hp ha small,hl,erase_singleton]

theorem tagged (hx : x ∈ shorter p a u) (m : ℕ) :
    x ∈ present p a u m ↔ Pass p (tag p a u x).1 (tag p a u x).2 m := by
  obtain ⟨hne,he⟩ := mem_erase.mp hx
  rw [present, mem_erase, and_iff_right hne, ← singleton_subset_iff]
  exact targets_iff hp ha hu hb (singleton_subset_iff.mpr he)
    ⟨x,mem_singleton_self _,hne⟩ (tag_spec _ _ _ _) m

/-- Implication between occurrences is exactly the componentwise order. -/
theorem forces_iff (hx : x ∈ shorter p a u) (hy : y ∈ shorter p a u) :
    (∀ m, y ∈ present p a u m → x ∈ present p a u m) ↔ tag p a u x ≤ tag p a u y := by
  have tx := suffix_le (tag_spec p a u x)
  have ty := suffix_le (tag_spec p a u y)
  simp only [tagged hp ha hu hb hx, tagged hp ha hu hb hy, Prod.le_def]
  constructor
  · intro h
    exact (pivot_iff hp ty tx).mp (h _ ((pivot_iff hp ty ty).mpr ⟨le_rfl,le_rfl⟩))
  · intro h m
    exact pass_mono h.1 h.2

/-- Any pair below a nonempty request's coordinate maxima is below one of its members. -/
theorem below_one {r b : ℕ} (hs : S.Nonempty) (st : stats p a u S r b)
    (hx : (tag p a u x).1 ≤ r ∧ (tag p a u x).2 ≤ b) :
    ∃ y ∈ S, tag p a u x ≤ tag p a u y := by
  obtain ⟨⟨y,hy,yr⟩,⟨z,hz,zb⟩⟩ := tag_max st hs
  rcases tag_shape hp ha hu hb x with h|h
  · exact ⟨y,hy,Prod.le_def.mpr ⟨yr.symm ▸ hx.1, by omega⟩⟩
  · have := suffix_le (tag_spec p a u z)
    exact ⟨z,hz,Prod.le_def.mpr ⟨by omega, by omega⟩⟩

/-- Exact sets with prescribed maximum are the downward closed requests. -/
theorem down_iff (hS : S ⊆ shorter p a u) :
    (∃ n, IsGreatest (Lengths p a n) u ∧ spectrum p a n = insert u S) ↔
    ClosedRequest p a u S := by
  have hne : u ∉ S := fun h => (mem_erase.mp (hS h)).1 rfl
  constructor
  · rintro ⟨n,hmax,he⟩
    obtain ⟨m,rfl,_⟩ := (fixed_longest hp ha hu hb).mp hmax
    have eq : present p a u m = S := by rw [present,he,erase_insert hne]
    intro y hy x hx h
    exact eq ▸ (forces_iff hp ha hu hb hx (hS hy)).mpr h m (eq.symm ▸ hy)
  · intro hc
    rcases S.eq_empty_or_nonempty with rfl|hs
    · refine ⟨rowAt p a u 0,?_,?_⟩
      · have h := max_length (n:=rowAt p a u 0) hp ha
        rwa [(row_data hp ha hu hb 0).2.1] at h
      · rw [← present_full hp ha hu hb, present_zero hp ha hu hb]
    have sub := hS.trans (erase_subset u _)
    obtain ⟨l,hl⟩ := hs
    have hx : ∃ l ∈ S, l ≠ u := ⟨l,hl,(mem_erase.mp (hS hl)).1⟩
    obtain ⟨r,b,st,hbr,_⟩ := stats_exist p a u S
    apply (exact_iff hp ha hu hb sub hx st).mpr
    apply Subset.antisymm _ (least_spectrum hp ha hu hb sub hx st).1
    intro x h
    by_cases he : x = u
    · exact mem_insert.mpr (.inl he)
    have hm : x ∈ present p a u (pivot p r b) := mem_erase.mpr ⟨he,h⟩
    have hshort := present_subset hp ha hu hb _ hm
    have le := (pivot_iff hp hbr (suffix_le (tag_spec p a u x))).mp
      ((tagged hp ha hu hb hshort _).mp hm)
    obtain ⟨y,hy,ht⟩ := below_one hp ha hu hb ⟨l,hl⟩ st le
    exact mem_insert.mpr (.inr (hc y hy x hshort ht))

end Runs
