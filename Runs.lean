module

public import Runs.Joint
public import Runs.Distribution
public import Runs.Illustration
public import Runs.Examples

@[expose] public section

namespace Runs
open Finset

/-- Row decomposition and number of distinct lengths, with the run predicate
stated directly in terms of failure of divisibility of Nat.choose. -/
theorem classification {p : ℕ} (hp : p.Prime) (a n : ℕ) (ha : 0 < a) :
    (∀ x l, Run p a n x l ↔ ∃ i ∈ Icc 1 a, ∃ z ≤ n / p^(E p n+i),
      x = p^(E p n+i)*z ∧ l = L p n i ∧ v p (n / p^(E p n+i)) z = a-i) ∧
    (↑(spectrum p a n) : Set ℕ) = Lengths p a n ∧ (spectrum p a n).card ≤ a ∧
    ((spectrum p a n).card = a ↔ Rich p a n (E p n)) ∧
    IsGreatest (Lengths p a n) (L p n a) := by
  refine ⟨?_,spectrum_eq hp,bound p a n,sharp_iff hp,max_length hp ha⟩
  intro x l
  rw [run_iff hp]
  constructor
  · rintro ⟨i,hi,hia,rfl,hx,⟨z,rfl⟩,hv⟩
    rw [scale hp hx] at hv
    exact ⟨i,mem_Icc.mpr ⟨hi,hia⟩,z,
      (Nat.le_div_iff_mul_le (pow_pos hp.pos _)).mpr (by rwa [mul_comm]),rfl,rfl,by omega⟩
  · rintro ⟨i,hi,z,hz,rfl,rfl,hv⟩
    obtain ⟨hi,hia⟩ := mem_Icc.mp hi
    have hx : p^(E p n+i)*z ≤ n := by
      rw [mul_comm]
      exact Nat.mul_le_of_le_div _ _ _ hz
    exact ⟨i,hi,hia,rfl,hx,dvd_mul_right _ _,by rw [scale hp hx]; omega⟩

end Runs
