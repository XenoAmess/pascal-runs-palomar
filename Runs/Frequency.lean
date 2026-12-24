module

public import Runs.Blocks
public import Runs.Scale

@[expose] public section

namespace Runs
open Finset

variable {p a n i l x : ℕ}

/-- Starts in a given layer of the decomposition. -/
def layer (p a n i : ℕ) : Finset ℕ :=
  (range (n+1)).filter fun x => p^(E p n+i) ∣ x ∧ v p n x + i = a

def hist (p n d : ℕ) : Finset ℕ :=
  (range (n+1)).filter fun x => v p n x = d

theorem mem_layer : x ∈ layer p a n i ↔
    x ≤ n ∧ p^(E p n+i) ∣ x ∧ v p n x + i = a := by
  simp [layer]

theorem scale (hp : p.Prime) {b z : ℕ} (h : p^b*z ≤ n) :
    v p n (p^b*z) = v p (n/p^b) z := by
  have h' : z ≤ n/p^b :=
    (Nat.le_div_iff_mul_le (pow_pos hp.pos _)).mpr (by rwa [mul_comm])
  have hn : n < p^n := Nat.lt_pow_self hp.one_lt
  rw [count hp h (lt_of_lt_of_le hn (Nat.pow_le_pow_right hp.pos (Nat.le_add_left n b))),
    count hp h' (lt_of_le_of_lt (Nat.div_le_self _ _) hn)]
  exact borrow_scale hp.two_le z n n b

theorem layer_size (hp : p.Prime) (hi : i ≤ a) :
    (layer p a n i).card = (hist p (n / p^(E p n+i)) (a-i)).card := by
  let b := E p n+i
  have hq : 0 < p^b := pow_pos hp.pos _
  symm
  apply card_bij (fun z _ => p^b*z)
  · intro z hz
    simp only [hist, mem_filter, mem_range, Nat.lt_succ_iff] at hz
    have h : p^b*z ≤ n := by
      rw [mul_comm]
      exact Nat.mul_le_of_le_div _ _ _ hz.1
    rw [mem_layer, scale hp h]
    exact ⟨h, dvd_mul_right _ _, by unfold b; omega⟩
  · intro z _ w _ eq
    exact Nat.mul_left_cancel hq eq
  · intro x hx
    obtain ⟨h,⟨z,rfl⟩,hz⟩ := mem_layer.mp hx
    rw [scale hp h] at hz
    refine ⟨z, ?_, rfl⟩
    simp only [hist, mem_filter, mem_range, Nat.lt_succ_iff]
    exact ⟨(Nat.le_div_iff_mul_le hq).mpr (by rwa [mul_comm]), by omega⟩

noncomputable def starts (p a n l : ℕ) : Finset ℕ := by
  classical
  exact (range (n+1)).filter fun x => Run p a n x l

theorem mem_starts : x ∈ starts p a n l ↔ Run p a n x l := by
  classical
  rw [starts, mem_filter, mem_range]
  exact and_iff_right_of_imp fun h => by have := h.2.1; have := h.1; omega

theorem decompose (hp : p.Prime) :
    starts p a n l = ((Icc 1 a).filter (fun i => L p n i = l)).biUnion (layer p a n) := by
  ext x
  simp only [mem_starts, run_iff hp, mem_biUnion, mem_filter, mem_Icc, mem_layer]
  constructor
  · rintro ⟨i,h,k,rfl,t⟩
    exact ⟨i,⟨⟨h,k⟩,rfl⟩,t⟩
  · rintro ⟨i,⟨⟨h,k⟩,rfl⟩,t⟩
    exact ⟨i,h,k,rfl,t⟩

theorem frequency (hp : p.Prime) :
    (starts p a n l).card =
    ∑ i ∈ Icc 1 a with L p n i = l, (hist p (n / p^(E p n+i)) (a-i)).card := by
  rw [decompose hp, card_biUnion]
  · exact sum_congr rfl fun i hi => layer_size hp (mem_Icc.mp (mem_filter.mp hi).1).2
  · apply pairwiseDisjoint_iff.mpr
    rintro i _ j _ ⟨x,h⟩
    have hi := (mem_layer.mp (mem_inter.mp h).1).2.2
    have hj := (mem_layer.mp (mem_inter.mp h).2).2.2
    omega

def layers (p a n : ℕ) : Finset ℕ :=
  (Icc 1 a).filter fun i => (layer p a n i).Nonempty

def spectrum (p a n : ℕ) := (layers p a n).image (L p n)

theorem spectrum_eq (hp : p.Prime) :
    (↑(spectrum p a n) : Set ℕ) = Lengths p a n := by
  ext l
  change l ∈ spectrum p a n ↔ ∃ x, Run p a n x l
  simp only [spectrum, layers, mem_image, mem_filter, mem_Icc, run_iff hp]
  constructor
  · rintro ⟨i,⟨⟨hi,h⟩,x,hx⟩,rfl⟩
    exact ⟨x,i,hi,h,rfl,mem_layer.mp hx⟩
  · rintro ⟨x,i,hi,h,rfl,hx⟩
    exact ⟨i,⟨⟨hi,h⟩,x,mem_layer.mpr hx⟩,rfl⟩

theorem bound (p a n : ℕ) : (spectrum p a n).card ≤ a := by
  have h := card_le_card (show layers p a n ⊆ Icc 1 a from filter_subset _ _)
  rw [Nat.card_Icc] at h
  exact le_trans card_image_le (by omega)

end Runs
