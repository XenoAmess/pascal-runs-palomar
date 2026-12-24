module

public import Runs

@[expose] public section

namespace Runs
open Finset
open scoped Classical
variable {p a n x l i j b r d e m u t : ℕ}

/-- The residue identity following (1). -/
theorem length_residue (hp : p.Prime) (hi : 0 < i) :
    L p n i = (n+1) % p^(E p n+i) := by
  rw [L, ← Nat.mod_add_mod, Nat.mod_eq_of_lt ((active hp _).mpr (by omega))]

/-- The digit recurrence in the proof of Theorem 5. -/
theorem length_recurrence (p n i : ℕ) :
    L p n (i+1) = L p n i + p^(E p n+i) * (n / p^(E p n+i) % p) := by
  rw [L, L, ← Nat.add_assoc, pow_succ, Nat.mod_mul]
  omega

/-- Lemma 3 with the quotient and the remainder supplied separately. -/
theorem split_block (hp : p.Prime) {z R : ℕ} (hn : n = p^b*m + R)
    (hR : R < p^b) (hz : z ≤ m) (hr : r ≤ R) :
    v p n (p^b*z+r) = v p m z + v p R r := by
  have hx : p^b*z ≤ n := hn.symm ▸ le_trans (Nat.mul_le_mul_left _ hz) (Nat.le_add_right _ _)
  have hm : n / p^b = m := by
    rw [hn, Nat.mul_add_div (pow_pos hp.pos _), Nat.div_eq_of_lt hR, Nat.add_zero]
  have hmod : n % p^b = R := by rw [hn,add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hR]
  rw [profile hp hx (dvd_mul_right _ _) (hmod.symm ▸ hr : r ≤ n % p^b),scale hp hx,hmod,hm]

/-- The signed adjacent-valuation identity, expressed without subtraction. -/
theorem adjacent_identity (_hp : p.Prime) (hx : 0 < x) (hn : x ≤ n) :
    v p n (x-1) + (n+1-x).factorization p = v p n x + x.factorization p := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hx.ne'
  have h := congrArg (fun z : ℕ => z.factorization p) (Nat.choose_succ_right_eq n t)
  rw [Nat.factorization_mul (Nat.choose_ne_zero hn) (Nat.succ_ne_zero _),
    Nat.factorization_mul (Nat.choose_ne_zero (by omega : t ≤ n)) (by omega : n-t ≠ 0),
    add_apply,add_apply] at h
  simpa only [v,Nat.succ_sub_one,show n+1-t.succ = n-t by omega] using h.symm

/-- The bijection in Theorem 1, with uniqueness in both coordinates. -/
theorem unique_pair (hp : p.Prime) (ha : 0 < a) :
    Run p a n x l ↔ ∃! w : ℕ × ℕ, w.1 ∈ Icc 1 a ∧ w.2 ≤ n / p^(E p n+w.1) ∧
      x = p^(E p n+w.1)*w.2 ∧ l = L p n w.1 ∧ v p (n / p^(E p n+w.1)) w.2 = a-w.1 := by
  rw [(classification hp a n ha).1]
  constructor
  · rintro ⟨i,hi,z,hz,hx,hl,hv⟩
    refine ⟨(i,z),⟨hi,hz,hx,hl,hv⟩,?_⟩
    rintro ⟨j,y⟩ ⟨hj,hy,hyx,_,hyv⟩
    simp only at hj hy hyx hyv
    have val (s w : ℕ) (hs : w ≤ n / p^(E p n+s)) (he : x = p^(E p n+s)*w)
        (h : v p (n / p^(E p n+s)) w = a-s) : v p n x = a-s := by
      rw [he,scale hp (by rw [mul_comm]; exact Nat.mul_le_of_le_div _ _ _ hs),h]
    have := val i z hz hx hv
    have := val j y hy hyx hyv
    have ia := (mem_Icc.mp hi).2
    have ja := (mem_Icc.mp hj).2
    have eq : j = i := by omega
    subst j
    exact Prod.ext rfl (Nat.mul_left_cancel (pow_pos hp.pos _) (hyx.symm.trans hx))
  · rintro ⟨⟨i,z⟩,⟨hi,hz,he,hl,hv⟩,_⟩
    exact ⟨i,hi,z,hz,he,hl,hv⟩

/-- Formula (2) for each admissible pair. -/
theorem pair_profile (hp : p.Prime) {z : ℕ} (hz : z ≤ n / p^(E p n+i))
    (hv : v p (n / p^(E p n+i)) z = a-i) (hr : r < L p n i) :
    v p n (p^(E p n+i)*z+r) = a-i + v p (L p n i-1) r := by
  have hx := Nat.mul_le_of_le_div _ _ _ hz
  rw [mul_comm] at hx
  rw [profile hp hx (dvd_mul_right _ _) (Nat.le_of_lt_succ hr),scale hp hx,hv,L,Nat.add_sub_cancel]

/-- The witness criterion in Lemma 4 directly for binomial valuations. -/
theorem valuation_support (hp : p.Prime) (hd : 0 < d) :
    (∃ x ≤ n, p^b ∣ x ∧ v p n x = d) ↔
    ∃ k, b ≤ k ∧ n / p^k % p < p-1 ∧ p^(k+d) ≤ n := by
  have hn := Nat.lt_pow_succ_log_self hp.one_lt n
  rw [← support_iff hp.one_lt hd hn]
  exact exists_congr fun x => and_congr_right fun hx => by rw [count hp hx hn,B]

/-- The row valuations have no gap below any attained value. -/
theorem valuation_interval (hp : p.Prime) (hx : x ≤ n) (hd : d ≤ v p n x) :
    ∃ y ≤ n, v p n y = d := by
  rcases eq_or_ne d 0 with rfl|h
  · exact ⟨0,Nat.zero_le _,by simp [v]⟩
  obtain ⟨k,hk,ht,hb⟩ := (valuation_support (b:=0) hp (by omega : 0 < v p n x)).mp
    ⟨x,hx,by simp,rfl⟩
  obtain ⟨y,hy,_,he⟩ := (valuation_support (b:=0) hp (Nat.pos_of_ne_zero h)).mpr
    ⟨k,hk,ht,le_trans (Nat.pow_le_pow_right hp.pos (Nat.add_le_add_left hd k)) hb⟩
  exact ⟨y,hy,he⟩

/-- The stronger lower bound before the common factor p^e is dropped. -/
theorem scaled_first (hp : p.Prime) (ha : 2 ≤ a) (h : Rich p a n e) :
    p^(e+(if p=2 then 2*a-1 else a)) + ∑ j ∈ range (a-1), p^(e+(j+1)) ≤ n := by
  have h' : Rich p a (n / p^e) 0 := by
    constructor
    · intro i hi hia
      rw [zero_add,Nat.div_div_eq_div_mul,← pow_add]
      exact h.1 i hi hia
    · intro i hi hia
      obtain ⟨k,hk,hd,hb⟩ := h.2 i hi hia
      refine ⟨k,hk,?_,?_⟩
      · rwa [zero_add,Nat.div_div_eq_div_mul,← pow_add]
      · rwa [zero_add,Nat.le_div_iff_mul_le (pow_pos hp.pos _),mul_comm,← pow_add,← add_assoc]
  have hl := Nat.mul_le_of_le_div _ _ _ (firstRow_le hp ha h')
  rw [mul_comm] at hl
  simpa only [firstRow,mul_add,Finset.mul_sum,← pow_add] using hl

/-- Exact powers and quotient rows in the table following Corollary 2. -/
theorem example_table :
    (List.range 3).map (fun j =>
      let q := 2^(E 2 18+(j+1))
      (q,18/q,3-(j+1),(hist 2 (18/q) (3-(j+1))).card)) =
    [(2,9,2,4),(4,4,1,1),(8,2,0,2)] := by
  decide +kernel

/-- Leading position in the progression, used for (14). -/
theorem leading_position (hp : p.Prime) (ha : 0 < a) (hu : 0 < u)
    (hb : u < p^(u.factorization p+a)) (hm : 0 < m) :
    Nat.log p (rowAt p a u m) = u.factorization p + a + Nat.log p m := by
  have hq := (row_data hp ha hu hb m).2.2
  have pos := Nat.pow_pos hp.pos (n:=u.factorization p+a)
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · rw [pow_add,mul_comm,← Nat.le_div_iff_mul_le pos,hq]
    exact Nat.pow_log_le_self _ hm.ne'
  · rw [Nat.add_assoc _ (Nat.log p m),pow_add,mul_comm,← Nat.div_lt_iff_lt_mul pos,hq]
    exact Nat.lt_pow_succ_log_self hp.one_lt m

/-- Each shorter candidate has a least index, strictly below a. -/
theorem first_candidate (hb : u < p^(u.factorization p+a)) (hl : l ∈ shorter p a u) :
    ∃ i, i < a ∧ IsLeast {j : ℕ | 1 ≤ j ∧ u % p^(u.factorization p+j) = l} i := by
  obtain ⟨hne,hm⟩ := mem_erase.mp hl
  obtain ⟨j,hj,eq⟩ := mem_image.mp hm
  obtain ⟨hj,le⟩ := mem_Icc.mp hj
  have ja : j < a := lt_of_le_of_ne le (by
    rintro rfl
    exact hne (eq.symm.trans (Nat.mod_eq_of_lt hb)))
  have h : ∃ i, 1 ≤ i ∧ u % p^(u.factorization p+i) = l := ⟨j,hj,eq⟩
  exact ⟨Nat.find h,lt_of_le_of_lt (Nat.find_min' h ⟨hj,eq⟩) ja,
    Nat.find_spec h,fun _ ht => Nat.find_min' h ht⟩

/-- The digit test for a requested singleton is precisely the first-index rule. -/
theorem requested_first (hp : p.Prime) (ha : 0 < a) (hu : 0 < u)
    (hb : u < p^(u.factorization p+a)) (hi : 1 ≤ i) (hia : i < a) :
    requested p u {l} i ↔ IsLeast {j : ℕ | 1 ≤ j ∧ u % p^(u.factorization p+j) = l} i := by
  obtain ⟨he,hl,_⟩ := row_data hp ha hu hb 0
  simp only [rowAt,mul_zero,add_zero] at he hl
  have step : 0 < (u-1) / p^(u.factorization p+(i-1)) % p ↔ L p (u-1) (i-1) < L p (u-1) i := by
    rw [← he,← length_step hp.two_le,Nat.sub_add_cancel hi]
    rfl
  rw [requested,mem_singleton,Need,step]
  constructor
  · rintro ⟨h,hc⟩
    refine ⟨⟨hi,hc⟩,?_⟩
    rintro j ⟨hj,hjl⟩
    by_contra! lt
    have eq : L p (u-1) j = L p (u-1) i := by
      rw [candidate_at hp ha hl hj (by omega),candidate_at hp ha hl hi hia.le,hjl,hc]
    exact (lt_of_le_of_lt (mono_L (by omega : j ≤ i-1)) (h.resolve_left (by omega))).ne eq
  · rintro ⟨⟨_,hc⟩,hle⟩
    refine ⟨?_,hc⟩
    by_cases hi' : i = 1
    · exact Or.inl hi'
    right
    refine lt_of_le_of_ne (mono_L (by omega)) ?_
    intro eq
    rw [candidate_at hp ha hl (by omega : 1 ≤ i-1) (by omega),
      candidate_at hp ha hl hi hia.le,hc] at eq
    have := hle (show i-1 ∈ {j : ℕ | 1 ≤ j ∧ u % p^(u.factorization p+j) = l} from ⟨by omega,eq⟩)
    omega

/-- Formula (11), using the length of the maximal string at the very first index. -/
theorem tag_digits (hp : p.Prime) (ha : 0 < a) (hu : 0 < u)
    (hb : u < p^(u.factorization p+a)) (hia : i < a)
    (first : IsLeast {j : ℕ | 1 ≤ j ∧ u % p^(u.factorization p+j) = l} i) :
    IsGreatest {t : ℕ | i+t ≤ a ∧ ∀ k, i ≤ k → k < i+t →
      (u-1) / p^(u.factorization p+k) % p = p-1} (tag p a u l).1 ∧
    (tag p a u l).2 = if i+(tag p a u l).1 = a then (tag p a u l).1 else 0 := by
  have h := tag_spec p a u l
  have hi := first.1.1
  have req := (requested_first hp ha hu hb hi hia).mpr first
  have unique (j : ℕ) (hj : 1 ≤ j) (hja : j < a) (hjl : requested p u {l} j) : j = i :=
    ((requested_first hp ha hu hb hj hja).mp hjl).unique first
  have block : i+(tag p a u l).1 ≤ a ∧ ∀ k, i ≤ k → k < i+(tag p a u l).1 →
      saturated p (u-1) (u.factorization p) k := by
    rcases h.1.1 with hz|⟨j,hj,hja,hjl,hb'⟩
    · exact ⟨by omega, fun _ _ _ => by omega⟩
    rwa [unique j hj hja hjl] at hb'
  refine ⟨⟨block,?_⟩,?_⟩
  · rintro t ⟨le,run⟩
    exact h.1.2 (Or.inr ⟨i,hi,hia,req,le,run⟩)
  split
  · rename_i he
    exact le_antisymm (suffix_le h) (h.2.2 (Or.inr ⟨i,⟨hi,hia,req,block⟩,he⟩))
  · rename_i ne
    rcases h.2.1 with hz|⟨j,⟨hj,hja,hjl,_⟩,he⟩
    · exact hz
    rw [unique j hj hja hjl] at he
    have := suffix_le h
    omega

/-- The exceptional congruence on every complete power interval. -/
theorem exceptional_window (hp : p.Prime) {s : ℕ} (hs : r ≤ s)
    (lo : p^s ≤ m) (hi : m < p^(s+1)) :
    ¬ Pass p r b m ↔ 0 < b ∧ p^(s+1-b) ∣ m+1 := by
  have pos := lt_of_lt_of_le (Nat.pow_pos hp.pos) lo
  rw [Pass,Nat.log_eq_of_pow_le_of_lt_pow lo hi]
  simp [hs,pos,Nat.pos_iff_ne_zero]

/-- The complete-interval factor in the notation of Theorem 8. -/
theorem kappa (hp : p.Prime) (b : ℕ) :
    (p-1)*(p^b/p) = if b=0 then 0 else (p-1)*p^(b-1) := by
  cases b with
  | zero => simp [Nat.div_eq_of_lt hp.one_lt]
  | succ b => simp [pow_succ,Nat.mul_div_cancel _ hp.pos]

/-- The pivot set from the proof of Theorem 9, including equality of tags. -/
theorem pivot_set (hp : p.Prime) (ha : 0 < a) (hu : 0 < u)
    (hb : u < p^(u.factorization p+a)) (hbr : b ≤ r) :
    present p a u (pivot p r b) = (shorter p a u).filter fun x => tag p a u x ≤ (r,b) := by
  ext x
  rw [mem_filter]
  by_cases hx : x ∈ shorter p a u
  · rw [and_iff_right hx,tagged hp ha hu hb hx,pivot_iff hp hbr (suffix_le (tag_spec _ _ _ _)),
      Prod.le_def]
  · exact iff_of_false (fun h => hx (present_subset hp ha hu hb _ h)) (fun h => hx h.1)

/-- Choosing the minimum first coordinate within each occupied form suffices. -/
theorem chain_choices (hp : p.Prime) (ha : 0 < a) (hu : 0 < u)
    (hb : u < p^(u.factorization p+a)) {S : Finset ℕ} {y : ℕ}
    (hx : x ∈ shorter p a u \ S) (hy : y ∈ shorter p a u \ S)
    (h : ∀ z ∈ shorter p a u \ S, ∃ w ∈ ({x,y} : Finset ℕ),
      ((tag p a u w).2 = 0 ↔ (tag p a u z).2 = 0) ∧ (tag p a u w).1 ≤ (tag p a u z).1) :
    Exclusions p a u S x y := by
  refine ⟨hx,hy,?_⟩
  intro z hz
  obtain ⟨w,hw,form,le⟩ := h z hz
  have hwz : tag p a u w ≤ tag p a u z := by
    refine Prod.le_def.mpr ⟨le,?_⟩
    by_cases h0 : (tag p a u z).2 = 0
    · exact (form.mpr h0).le.trans (Nat.zero_le _)
    have hz' := (tag_shape hp ha hu hb z).resolve_left h0
    have := suffix_le (tag_spec p a u w)
    omega
  rcases mem_insert.mp hw with rfl|hwy
  · exact Or.inl hwz
  · rw [mem_singleton.mp hwy] at hwz
    exact Or.inr hwz

/-- Repeated candidates force the intervening digit to vanish. -/
theorem repeat_digit (hp : p.Prime) (hij : i < j) (h : L p n i = L p n j) :
    n / p^(E p n+i) % p = 0 := by
  have le : L p n (i+1) ≤ L p n j := mono_L hij
  rw [length_recurrence,← h] at le
  have : p^(E p n+i) * (n / p^(E p n+i) % p) = 0 := by omega
  exact (Nat.mul_eq_zero.mp this).resolve_left (pow_pos hp.pos _).ne'

/-- The right endpoint reflected across the row starts the symmetric run. -/
theorem reflected_start (hp : p.Prime) (ha : 0 < a)
    (h : Run p a n x l) : Run p a n (n-(x+(l-1))) l := by
  have hx : x ≤ n := by have := h.1; have := h.2.1; omega
  obtain ⟨i,hi,z,hz,rfl,rfl,hv⟩ := (classification hp a n ha).1 x l |>.mp h
  have eq : n-(p^(E p n+i)*z+(L p n i-1)) = p^(E p n+i)*(n/p^(E p n+i)-z) := by
    have hm := Nat.div_add_mod n (p^(E p n+i))
    rw [L,Nat.add_sub_cancel,Nat.mul_sub]
    omega
  rw [eq,(classification hp a n ha).1]
  refine ⟨i,hi,_,Nat.sub_le _ z,rfl,rfl,?_⟩
  rwa [v,Nat.choose_symm hz]

/-- The last layer includes the start at column zero. -/
theorem at_zero (hp : p.Prime) (ha : 0 < a) (n : ℕ) :
    Run p a n 0 (L p n a) := by
  exact block hp ha (Nat.zero_le n) (dvd_zero _) (by simp [v])

/-- The exhaustive residue test is independent of the chosen truncation. -/
theorem borrow_levels (hp : p.Prime) (hx : x ≤ n) (hn : n < p^m) :
    (↑(B p n x m) : Set ℕ) = {j : ℕ | 1 ≤ j ∧ n % p^j < x % p^j} := by
  ext j
  simp only [B,mem_coe,mem_filter,mem_Icc,Set.mem_ofPred_eq]
  constructor
  · exact fun h => ⟨h.1.1,h.2⟩
  · rintro ⟨hj,h⟩
    refine ⟨⟨hj,?_⟩,h⟩
    by_contra! lt
    have hnj := lt_of_lt_of_le hn (Nat.pow_le_pow_right hp.pos lt.le)
    rw [Nat.mod_eq_of_lt hnj,Nat.mod_eq_of_lt (lt_of_le_of_lt hx hnj)] at h
    omega

/-- All complete intervals in the example with maximum seven, including the first row. -/
theorem example_seven_shells :
    rowAt 2 3 7 4 = 38 ∧ ∀ s : ℕ, 2 ≤ s →
      ((Ico (2^s) (2^(s+1))).filter fun m =>
        ¬ ({1,3} : Finset ℕ) ⊆ spectrum 2 3 (6+8*m)).card = 2 := by
  have h := census Nat.prime_two (by decide : 0 < 3) (by decide : 0 < 7)
    (by decide +kernel) (by decide +kernel : ({1,3} : Finset ℕ) ⊆ envelope 2 3 7)
    ⟨1,by decide,by decide⟩ request_seven.1
  refine ⟨by decide +kernel,fun s hs => ?_⟩
  have eq := h.2.1 s hs
  have row (m : ℕ) : rowAt 2 3 7 m = 6+8*m := by
    rw [rowAt,show Nat.factorization 7 2 = 0 by decide +kernel]
    rfl
  simp only [row] at eq
  exact eq

/-- The two incomparable tags and both indices singled out in the last paragraph. -/
theorem example_comparison :
    ¬ tag 2 6 55 1 ≤ tag 2 6 55 23 ∧ ¬ tag 2 6 55 23 ≤ tag 2 6 55 1 ∧
    7 ∈ present 2 6 55 2 ∧ 7 ∈ present 2 6 55 3 ∧
    23 ∈ present 2 6 55 2 ∧ 23 ∉ present 2 6 55 3 := by
  have hb : 55 < 2^(Nat.factorization 55 2+6) := by decide +kernel
  obtain ⟨t₁,_,t₇,t₂₃⟩ := illustration_tags
  have h₇ := tagged Nat.prime_two (by decide) (by decide) hb
    (show 7 ∈ shorter 2 6 55 by rw [illustration_data.2.1]; decide)
  have h₂₃ := tagged Nat.prime_two (by decide) (by decide) hb
    (show 23 ∈ shorter 2 6 55 by rw [illustration_data.2.1]; decide)
  simp only [h₇,h₂₃,t₁,t₇,t₂₃,Prod.le_def,Pass]
  decide +kernel

/-- The final example quantified over every row, with no progression hypothesis. -/
theorem example_unique (n : ℕ) :
    spectrum 2 6 n = {3,7,55} ↔ n = 246 := by
  constructor
  · intro h
    have hg : IsGreatest (Lengths 2 6 n) 55 := by
      rw [← spectrum_eq Nat.prime_two,h]
      constructor
      · simp
      · intro x hx
        simp only [mem_coe,mem_insert,mem_singleton] at hx
        omega
    obtain ⟨m,rfl,_⟩ := (fixed_longest Nat.prime_two (by decide) (by decide) (by decide +kernel)).mp hg
    have row : rowAt 2 6 55 m = 54+64*m := by
      rw [rowAt,show Nat.factorization 55 2 = 0 by decide +kernel]
      rfl
    rw [row] at h ⊢
    rw [(illustration_exact m).mp h]
  · rintro rfl
    exact (illustration_exact 3).mpr rfl

/-- Every run of the opening row, listed by increasing starting column. -/
theorem opening_order (x l : ℕ) :
    Run 2 3 18 x l ↔ (x,l) ∈ [(0,3),(4,1),(6,1),(8,3),(12,1),(14,1),(16,3)] := by
  obtain ⟨h₁,h₃,hs,_⟩ := sample_runs
  have cases : Run 2 3 18 x l → l = 1 ∨ l = 3 := by
    intro h
    have mem : l ∈ Lengths 2 3 18 := ⟨x,h⟩
    rw [← spectrum_eq Nat.prime_two,hs] at mem
    simpa using mem
  by_cases h : l = 1 ∨ l = 3
  · rcases h with rfl|rfl
    · simp [← mem_starts,h₁]
    · simp [← mem_starts,h₃]
  · refine iff_of_false (mt cases h) ?_
    simp only [List.mem_cons,List.not_mem_nil,Prod.mk.injEq]
    intro bad; rcases bad with a|a|a|a|a|a|a|a <;> simp_all

/-- The singleton criterion in the introduction, over all rows. -/
theorem opening_inverse (n : ℕ) :
    (IsGreatest (Lengths 2 3 n) 3 ∧ 1 ∈ Lengths 2 3 n) ↔
      ∃ m, 2 ≤ m ∧ n = 2+8*m := by
  have max3 : IsGreatest (Lengths 2 3 n) 3 ↔ ∃! m, n = 2+8*m := by
    rw [fixed_longest Nat.prime_two (by decide) (by decide) (by decide +kernel)]
    simp only [rowAt,show Nat.factorization 3 2 = 0 by decide +kernel]; rfl
  rw [max3,← spectrum_eq Nat.prime_two]
  constructor
  · rintro ⟨⟨m,rfl,_⟩,hm⟩
    exact ⟨m,(request_three.2 m).mp hm,rfl⟩
  · rintro ⟨m,hm,rfl⟩
    exact ⟨⟨m,rfl,by intro j hj; omega⟩,(request_three.2 m).mpr hm⟩

/-- At progression index zero, no layer below the last occurs. -/
theorem initial_layers (hp : p.Prime) (ha : 0 < a) (hu : 0 < u)
    (hb : u < p^(u.factorization p+a)) (hi : i < a) :
    ¬ (layer p a (rowAt p a u 0) i).Nonempty := by
  rw [layer_iff hp hi]
  rintro ⟨k,hk,_,hle⟩
  rw [(row_data hp ha hu hb 0).1] at hle
  have hh := Nat.pow_le_pow_right hp.pos
    (show u.factorization p+a ≤ u.factorization p+k+(a-i) by omega)
  rw [rowAt,mul_zero,add_zero] at hle
  omega

end Runs
