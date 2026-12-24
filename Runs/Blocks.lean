module

public import Runs.Base

@[expose] public section

namespace Runs
open Finset

def v (p n x : ℕ) := (n.choose x).factorization p
def E (p n : ℕ) := (n+1).factorization p
def L (p n i : ℕ) := n % p^(E p n+i) + 1
def B (p n x M : ℕ) := (Icc 1 M).filter fun j => n % p^j < x % p^j

variable {p n x M a i l : ℕ}

theorem carry {q y : ℕ} (hq : 0 < q) :
    q ≤ x % q + y % q ↔ (x+y) % q < x % q := by
  rw [Nat.add_mod]
  have := Nat.mod_lt x hq
  have := Nat.mod_lt y hq
  by_cases h : q ≤ x % q + y % q
  · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (show x%q + y%q - q < q by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (show x%q + y%q < q by omega)]
    omega

theorem count (hp : p.Prime) (hx : x ≤ n) (hm : n < p^M) :
    v p n x = (B p n x M).card := by
  have hl : Nat.log p n < M+1 := by
    rcases eq_or_ne n 0 with rfl|h
    · simp
    · exact Nat.lt_succ_of_lt (Nat.log_lt_of_lt_pow h hm)
  rw [v, Nat.factorization_choose hp hx hl]
  congr 1
  ext j
  simp only [B, mem_filter, mem_Icc, mem_Ico, carry (pow_pos hp.pos _),
    Nat.add_sub_of_le hx]
  omega

theorem live_iff (hp : p.Prime) (hx : x ≤ n) :
    Live p a n x ↔ v p n x < a := by
  rw [Live, hp.pow_dvd_iff_le_factorization (Nat.choose_ne_zero hx), not_le, v]

theorem full {q : ℕ} (hq : 0 < q) : q ∣ n+1 ↔ n%q+1 = q := by
  rw [Nat.dvd_iff_mod_eq_zero, ← Nat.mod_add_mod]
  have := Nat.mod_lt n hq
  by_cases h : n % q + 1 < q
  · rw [Nat.mod_eq_of_lt h]
    omega
  · rw [show n % q + 1 = q by omega, Nat.mod_self]
    simp

theorem active (hp : p.Prime) (j : ℕ) :
    n % p^j + 1 < p^j ↔ E p n < j := by
  have h := (full (n:=n) (pow_pos hp.pos j)).symm.trans
    (hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero n))
  have := Nat.mod_lt n (pow_pos hp.pos j)
  unfold E
  omega

theorem low (hp : p.Prime) {j : ℕ} (h : n % p^j < x % p^j) :
    E p n < j :=
  (active hp j).mp (lt_of_le_of_lt h (Nat.mod_lt _ (pow_pos hp.pos j)))

/-- A drop by at least i occurs exactly at multiples of p^(e+i). -/
theorem boundary (hp : p.Prime) (hi : 0 < i) (hv : v p n x + i = a) (hx : x ≤ n) :
    (x = 0 ∨ ¬ Live p a n (x-1)) ↔ p^(E p n+i) ∣ x := by
  cases x with
  | zero => simp
  | succ t =>
    let y := n - t
    have hy : y ≠ 0 := by unfold y; omega
    have h := congrArg (fun z : ℕ => z.factorization p) (Nat.choose_succ_right_eq n t)
    rw [Nat.factorization_mul (Nat.choose_ne_zero hx) (Nat.succ_ne_zero _),
      Nat.factorization_mul (Nat.choose_ne_zero (by omega : t ≤ n)) hy,
      add_apply, add_apply] at h
    change v p n (t+1) + (t+1).factorization p = v p n t + y.factorization p at h
    have cmp (j : ℕ) (hj : j ≤ (t+1).factorization p) :
        j ≤ y.factorization p ↔ j ≤ E p n := by
      rw [← hp.pow_dvd_iff_le_factorization hy, E,
        ← hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero n),
        Nat.dvd_add_iff_right ((hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero t)).mpr hj),
        show t+1+y = n+1 by unfold y; omega]
    rw [Nat.succ_sub_one, live_iff hp (by omega : t ≤ n),
      hp.pow_dvd_iff_le_factorization (show t+1 ≠ 0 by omega)]
    constructor
    · intro hleft
      have := cmp (y.factorization p + 1) (by omega)
      omega
    · intro hd
      have := cmp (E p n + 1) (by omega)
      right
      omega

/-- The room after a multiple of q, measured modulo any multiple t of q. -/
theorem room {q t : ℕ} (ht : 0 < t) (hq : q ∣ t) (hxq : q ∣ x) :
    x % t + n % q < t := by
  have z : x % t % q = 0 := by rw [Nat.mod_mod_of_dvd _ hq, Nat.mod_eq_zero_of_dvd hxq]
  have hd : q ∣ (t - x % t) := Nat.dvd_sub hq (Nat.dvd_of_mod_eq_zero z)
  have b := Nat.le_of_dvd (Nat.sub_pos_of_lt (Nat.mod_lt x ht)) hd
  have := Nat.mod_lt n (Nat.pos_of_dvd_of_pos hq ht)
  omega

theorem inside {q t r : ℕ} (ht : 0 < t) (hq : q ∣ t) (hxq : q ∣ x)
    (hr : r ≤ n % q) : n % t < (x+r) % t ↔ n % t < x % t := by
  have h := room (n:=n) ht hq hxq
  have hx' : x % t % q = 0 := by rw [Nat.mod_mod_of_dvd _ hq, Nat.mod_eq_zero_of_dvd hxq]
  have hrem : n % t % q = n % q := Nat.mod_mod_of_dvd _ hq
  rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt (show x % t + r < t by omega)]
  constructor
  · intro lt
    by_contra! le
    have dvd : q ∣ x % t := Nat.dvd_of_mod_eq_zero hx'
    have eq : (n % t - x % t) % q = n % q := by
      have z := congrArg (· % q) (Nat.sub_add_cancel le)
      rw [Nat.add_mod _ (x % t), hx', Nat.add_zero, Nat.mod_mod, hrem] at z
      exact z
    have := Nat.mod_le (n % t - x % t) q
    omega
  · omega

/-- The valuation word on the low part of any aligned block. -/
theorem profile (hp : p.Prime) {b r : ℕ} (hx : x ≤ n) (hd : p^b ∣ x)
    (hr : r ≤ n % p^b) : v p n (x+r) = v p n x + v p (n%p^b) r := by
  have hm : n < p^n := Nat.lt_pow_self hp.one_lt
  have hxr : x+r ≤ n := by
    have h := Nat.mul_le_mul_left (p^b) (Nat.div_le_div_right hx (c:=p^b))
    rw [Nat.mul_div_cancel' hd] at h
    have := Nat.div_add_mod n (p^b)
    omega
  rw [count hp hxr hm, count hp hx hm, count hp hr (lt_of_le_of_lt (Nat.mod_le _ _) hm)]
  have H : B p n (x+r) n = B p n x n ∪ B p (n%p^b) r n := by
    ext j
    simp only [B, mem_union, mem_filter]
    rcases le_total j b with h|h
    · have d := pow_dvd_pow p h
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (d.trans hd), Nat.zero_add, Nat.mod_mod,
        Nat.mod_mod_of_dvd _ d]
      simp
    · have hn := lt_of_lt_of_le (Nat.mod_lt n (pow_pos hp.pos b)) (Nat.pow_le_pow_right hp.pos h)
      rw [inside (pow_pos hp.pos _) (pow_dvd_pow p h) hd hr, Nat.mod_eq_of_lt hn,
        Nat.mod_eq_of_lt (lt_of_le_of_lt hr hn)]
      simp [not_lt_of_ge hr]
  rw [H,card_union_of_disjoint]
  apply disjoint_left.mpr
  intro j h k
  have h₁ := (mem_filter.mp h).2
  have h₂ := (mem_filter.mp k).2
  rcases le_total j b with le|le
  · rw [Nat.mod_eq_zero_of_dvd ((pow_dvd_pow p le).trans hd)] at h₁
    exact Nat.not_lt_zero _ h₁
  · have hn := lt_of_lt_of_le (Nat.mod_lt n (pow_pos hp.pos b)) (Nat.pow_le_pow_right hp.pos le)
    rw [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (lt_of_le_of_lt hr hn)] at h₂
    exact not_lt_of_ge hr h₂

theorem block (hp : p.Prime) (hi : 0 < i) (hx : x ≤ n) (hd : p^(E p n+i) ∣ x)
    (hv : v p n x + i = a) : Run p a n x (L p n i) := by
  let q := p^(E p n+i)
  have hq : 0 < q := pow_pos hp.pos _
  have hl : n%q+1 < q := (active hp _).mpr (by omega)
  have hb : x + n%q ≤ n := by
    have h := Nat.mul_le_mul_left q (Nat.div_le_div_right hx (c:=q))
    rw [Nat.mul_div_cancel' hd] at h
    have := Nat.div_add_mod n q
    omega
  change Run p a n x (n%q+1)
  refine ⟨by omega, by omega, ?_, ?_, ?_⟩
  · intro r hr
    have hm : n < p^n := Nat.lt_pow_self hp.one_lt
    have hsub : B p n (x+r) n ⊆ B p n x n ∪ Ioc (E p n) (E p n+i-1) := by
      intro j hj
      obtain ⟨h,h'⟩ := mem_filter.mp hj
      apply mem_union.mpr
      by_cases small : j < E p n+i
      · exact Or.inr (mem_Ioc.mpr ⟨low hp h', by omega⟩)
      · left
        exact mem_filter.mpr ⟨h, (inside (pow_pos hp.pos j) (pow_dvd_pow p (by omega))
          hd (show r ≤ n%q by omega)).mp h'⟩
    have b := (card_le_card hsub).trans (card_union_le _ _)
    rw [live_iff hp (by omega : x+r ≤ n), count hp (by omega : x+r ≤ n) hm]
    rw [Nat.card_Ioc, ← count hp hx hm] at b
    omega
  · exact (boundary hp hi hv hx).mpr hd
  · let y := n - x - n%q
    have hy : y ≤ n := by unfold y; omega
    have hdy : q ∣ y := by
      rw [show y = n - n%q - x by unfold y; omega]
      exact Nat.dvd_sub (Nat.dvd_sub_mod _) hd
    have eq : v p n y = v p n x := by
      rw [v,v, show y = n - (x + n%q) by unfold y; omega, Nat.choose_symm hb,
        show (n.choose (x+n%q)).factorization p = v p n (x+n%q) from rfl,
        profile hp hx hd le_rfl]
      simp [v]
    have hw := (boundary hp hi (eq.symm ▸ hv : v p n y + i = a) hy).mpr hdy
    rcases hw with hz|h
    · simp [Live, Nat.choose_eq_zero_of_lt (show n < x + (n%q + 1) by unfold y at hz; omega)]
    · by_cases hle : x+(n%q+1) ≤ n
      · rw [Live] at h ⊢
        rwa [show y-1 = n - (x+(n%q+1)) by unfold y; omega, Nat.choose_symm hle] at h
      · simp [Live, Nat.choose_eq_zero_of_lt (lt_of_not_ge hle)]

theorem run_iff (hp : p.Prime) :
    Run p a n x l ↔ ∃ i, 1 ≤ i ∧ i ≤ a ∧ l = L p n i ∧ x ≤ n ∧
      p^(E p n+i) ∣ x ∧ v p n x + i = a := by
  constructor
  · intro h
    have hx : x ≤ n := by have := h.1; have := h.2.1; omega
    have start := h.2.2.1 0 h.1
    rw [Nat.add_zero, live_iff hp hx] at start
    let i := a - v p n x
    have hi : 0 < i := by unfold i; omega
    have hv : v p n x + i = a := by unfold i; omega
    have hd := (boundary hp hi hv hx).mp h.2.2.2.1
    have t := block hp hi hx hd hv
    refine ⟨i, hi, by omega, ?_, hx, hd, hv⟩
    exact le_antisymm (le_of_not_gt fun lt => t.2.2.2.2 (h.2.2.1 _ lt))
      (le_of_not_gt fun lt => h.2.2.2.2 (t.2.2.1 _ lt))
  · rintro ⟨i,hi,_,rfl,hx,hd,hv⟩
    exact block hp hi hx hd hv

end Runs
