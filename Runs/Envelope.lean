module

public import Runs.Extremal
@[expose] public section

namespace Runs
open Finset
variable {p n a i u : ℕ}

theorem max_length (hp : p.Prime) (ha : 0 < a) :
    IsGreatest (Lengths p a n) (L p n a) := by
  constructor
  · refine ⟨0, (run_iff hp).mpr ⟨a,ha,le_rfl,rfl,?_⟩⟩
    exact mem_layer.mp (last_layer p a n)
  · rintro l ⟨x,h⟩
    obtain ⟨i,_,hi,rfl,_⟩ := (run_iff hp).mp h
    exact mono_L hi

/-- All candidate lengths when only the longest length u is specified. -/
def envelope (p a u : ℕ) : Finset ℕ :=
  (Icc 1 a).image fun i => u % p^(u.factorization p + i)

theorem L_digits (hp : p.Prime) (hi : 0 < i) :
    L p n i < p^(E p n+i) ∧ (L p n i).factorization p = E p n := by
  let e := E p n
  have h : n % p^(e+i) + 1 < p^(e+i) := (active hp _).mpr (by unfold e; omega)
  have hn : L p n i ≠ 0 := Nat.succ_ne_zero _
  have div (j : ℕ) (hj : j ≤ e+i) : j ≤ (L p n i).factorization p ↔ j ≤ e := by
    rw [← hp.pow_dvd_iff_le_factorization hn]
    change _ ↔ j ≤ (n+1).factorization p
    rw [← hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero n), Nat.dvd_iff_mod_eq_zero,
      Nat.dvd_iff_mod_eq_zero]
    have eq : L p n i = (n+1) % p^(e+i) := by
      rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt h]
      rfl
    rw [eq,Nat.mod_mod_of_dvd _ (pow_dvd_pow p hj)]
  have h₁ := (div e (by omega)).mpr le_rfl
  have h₂ := div (e+1) (by omega)
  exact ⟨h,show (L p n i).factorization p = e by omega⟩

theorem candidates (hp : p.Prime) (ha : 0 < a) :
    (Icc 1 a).image (L p n) = envelope p a (L p n a) := by
  unfold envelope
  apply image_congr
  intro i hi
  obtain ⟨h,k⟩ := mem_Icc.mp hi
  dsimp
  rw [(L_digits (n:=n) hp ha).2]
  have H : L p n a = (n+1) % p^(E p n+a) := by
    rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt ((active hp _).mpr (by omega : E p n < E p n+a))]
    rfl
  rw [H,Nat.mod_mod_of_dvd _ (pow_dvd_pow p (Nat.add_le_add_left k _)), ← Nat.mod_add_mod,
    Nat.mod_eq_of_lt ((active hp _).mpr (by omega : E p n < E p n+i))]
  rfl

theorem upper_envelope (hp : p.Prime) (ha : 0 < a) :
    spectrum p a n ⊆ envelope p a (L p n a) := by
  rw [← candidates hp ha, spectrum]
  exact image_mono _ (filter_subset _ _)

/-- Row with prescribed maximum u and freely varying high part m. -/
def rowAt (p a u m : ℕ) := u-1 + p^(u.factorization p+a)*m

theorem row_data (hp : p.Prime) (ha : 0 < a) (hu : 0 < u)
    (hb : u < p^(u.factorization p+a)) (m : ℕ) :
    E p (rowAt p a u m) = u.factorization p ∧
    L p (rowAt p a u m) a = u ∧
    rowAt p a u m / p^(u.factorization p+a) = m := by
  let e := u.factorization p
  let q := p^(e+a)
  let N := rowAt p a u m
  have h₀ : u-1 < q := by change u < q at hb; omega
  have hr : N % q = u-1 := by
    change (u-1 + q*m) % q = _
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h₀]
  have hE : E p N = e := by
    have eq : (N+1) % q = u := by
      rw [← Nat.mod_add_mod, hr, Nat.sub_add_cancel hu, Nat.mod_eq_of_lt hb]
    have h (j : ℕ) (hj : j ≤ e+a) : j ≤ E p N ↔ j ≤ e := by
      unfold E
      change _ ↔ j ≤ u.factorization p
      rw [← hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero N),
        ← hp.pow_dvd_iff_le_factorization hu.ne',Nat.dvd_iff_mod_eq_zero,Nat.dvd_iff_mod_eq_zero]
      have hh := congrArg (· % p^j) eq
      rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow p hj)] at hh
      rw [hh]
    have := (h e (by omega)).mpr le_rfl
    have := h (e+1) (by omega)
    omega
  have hl : L p N a = u := by
    rw [L,hE,hr,Nat.sub_add_cancel hu]
  have hm : N / q = m := by
    change (u-1 + q*m) / q = _
    rw [Nat.add_mul_div_left _ _ (pow_pos hp.pos _), Nat.div_eq_of_lt h₀, Nat.zero_add]
  exact ⟨hE,hl,hm⟩

theorem fixed_longest (hp : p.Prime) (ha : 0 < a) (hu : 0 < u)
    (hb : u < p^(u.factorization p+a)) :
    IsGreatest (Lengths p a n) u ↔ ∃! m, n = rowAt p a u m := by
  constructor
  · intro h
    have eq := h.unique (max_length hp ha)
    refine ⟨n / p^(u.factorization p+a), ?_, ?_⟩
    · dsimp only
      rw [eq, rowAt, (L_digits hp ha).2, L, Nat.add_sub_cancel, Nat.mod_add_div]
    · intro m he
      rw [he, (row_data hp ha hu hb m).2.2]
  · rintro ⟨m,hm,_⟩
    rw [hm]
    have h := max_length (n:=rowAt p a u m) hp ha
    rwa [(row_data hp ha hu hb m).2.1] at h

def realize (p a u t : ℕ) :=
  u-1 + p^(u.factorization p + a) * (p^a+p^(a+1)*t)

/-- The entire envelope occurs simultaneously along an arithmetic progression. -/
theorem attainable (hp : p.Prime) (ha : 0 < a) (hu : 0 < u)
    (hb : u < p^(u.factorization p + a)) (t : ℕ) :
    L p (realize p a u t) a = u ∧
      layers p a (realize p a u t) = Icc 1 a ∧
      spectrum p a (realize p a u t) = envelope p a u := by
  let e := u.factorization p
  let q := p^(e+a)
  let m := p^a+p^(a+1)*t
  let N := realize p a u t
  obtain ⟨hE,hl,hm⟩ : E p N = e ∧ L p N a = u ∧ N / q = m := row_data hp ha hu hb m
  have dm : p ∣ m := dvd_add (dvd_pow_self _ ha.ne')
    (dvd_mul_of_dvd_left (dvd_pow_self _ (Nat.succ_ne_zero a)) _)
  have hL : layers p a N = Icc 1 a := by
    apply filter_eq_self.mpr
    intro i hi
    obtain ⟨_,hi⟩ := mem_Icc.mp hi
    rcases hi.eq_or_lt with rfl|hi
    · exact ⟨0,last_layer _ _ _⟩
    · apply (layer_iff hp hi).mpr
      refine ⟨a,hi.le,?_,?_⟩
      · rw [hE,hm,Nat.mod_eq_zero_of_dvd dm]
        have := hp.one_lt
        omega
      · rw [hE,pow_add p (e+a)]
        have hma : p^(a-i) ≤ m := le_trans (Nat.pow_le_pow_right hp.pos (by omega : a-i ≤ a))
          (Nat.le_add_right _ _)
        exact le_trans (Nat.mul_le_mul_left q hma) (Nat.le_add_left _ _)
  refine ⟨hl,hL,?_⟩
  change spectrum p a N = _
  rw [spectrum,hL,candidates hp ha,hl]

end Runs

namespace Runs
theorem realizable_iff {p a u : ℕ} (hp : p.Prime) (ha : 0 < a) :
    (∃ n, IsGreatest (Lengths p a n) u) ↔ 0 < u ∧ u < p^(u.factorization p+a) := by
  constructor
  · rintro ⟨n,h⟩
    have heq := h.unique (max_length hp ha)
    rw [heq, (L_digits hp ha).2]
    exact ⟨Nat.succ_pos _,(L_digits hp ha).1⟩
  · rintro ⟨hu,hb⟩
    refine ⟨realize p a u 0,?_⟩
    have h := max_length (n:=realize p a u 0) hp ha
    rwa [(attainable hp ha hu hb 0).1] at h

theorem progression {p : ℕ} (hp : p.Prime) (a u t : ℕ) :
    realize p a u t < realize p a u (t+1) := by
  unfold realize
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left
    (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _)
      (pow_pos hp.pos _)) _) (pow_pos hp.pos _)) _
end Runs
