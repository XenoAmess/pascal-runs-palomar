module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Runs of nonzero binomial coefficients modulo prime powers
The accompanying README indexes the results by paper location. Each section
has the same local variables as the corresponding module in the solution. -/
namespace Runs
open Finset

/- Runs.Base -/
section

/-- The entry at column j survives reduction modulo the prime power. -/
def Live (p a n j : ℕ) : Prop := ¬ p ^ a ∣ n.choose j

/-- A nonempty maximal interval of surviving entries, starting at s with length l. -/
def Run (p a n s l : ℕ) : Prop :=
  0 < l ∧ s + l ≤ n + 1 ∧ (∀ r < l, Live p a n (s+r)) ∧
  (s = 0 ∨ ¬ Live p a n (s-1)) ∧ ¬ Live p a n (s+l)

/-- Lengths of maximal runs in row n, without multiplicity. -/
def Lengths (p a n : ℕ) : Set ℕ := {l | ∃ s, Run p a n s l}
end

/- Runs.Blocks -/
section

/-- Exponent of p in the binomial coefficient at column x of row n. -/
def v (p n x : ℕ) := (n.choose x).factorization p

/-- Exponent of p in n + 1. -/
def E (p n : ℕ) := (n+1).factorization p

/-- Candidate length at level i in row n. -/
def L (p n i : ℕ) := n % p^(E p n+i) + 1

/-- Levels up to M with a borrow in the subtraction of x from n. -/
def B (p n x M : ℕ) := (Icc 1 M).filter fun j => n % p^j < x % p^j
variable {p n x M a i l : ℕ}

theorem carry {q y : ℕ} (hq : 0 < q) :
    q ≤ x % q + y % q ↔ (x+y) % q < x % q := by sorry

theorem count (hp : p.Prime) (hx : x ≤ n) (hm : n < p^M) :
    v p n x = (B p n x M).card := by sorry

theorem live_iff (hp : p.Prime) (hx : x ≤ n) :
    Live p a n x ↔ v p n x < a := by sorry

theorem full {q : ℕ} (hq : 0 < q) : q ∣ n+1 ↔ n%q+1 = q := by sorry

theorem active (hp : p.Prime) (j : ℕ) :
    n % p^j + 1 < p^j ↔ E p n < j := by sorry

theorem low (hp : p.Prime) {j : ℕ} (h : n % p^j < x % p^j) :
    E p n < j := by sorry

theorem boundary (hp : p.Prime) (hi : 0 < i) (hv : v p n x + i = a) (hx : x ≤ n) :
    (x = 0 ∨ ¬ Live p a n (x-1)) ↔ p^(E p n+i) ∣ x := by sorry

theorem room {q t : ℕ} (ht : 0 < t) (hq : q ∣ t) (hxq : q ∣ x) :
    x % t + n % q < t := by sorry

theorem inside {q t r : ℕ} (ht : 0 < t) (hq : q ∣ t) (hxq : q ∣ x)
    (hr : r ≤ n % q) : n % t < (x+r) % t ↔ n % t < x % t := by sorry

theorem profile (hp : p.Prime) {b r : ℕ} (hx : x ≤ n) (hd : p^b ∣ x)
    (hr : r ≤ n % p^b) : v p n (x+r) = v p n x + v p (n%p^b) r := by sorry

theorem block (hp : p.Prime) (hi : 0 < i) (hx : x ≤ n) (hd : p^(E p n+i) ∣ x)
    (hv : v p n x + i = a) : Run p a n x (L p n i) := by sorry

theorem run_iff (hp : p.Prime) :
    Run p a n x l ↔ ∃ i, 1 ≤ i ∧ i ≤ a ∧ l = L p n i ∧ x ≤ n ∧
      p^(E p n+i) ∣ x ∧ v p n x + i = a := by sorry
end

/- Runs.Scale -/
section

theorem borrow_scale {p : ℕ} (hp : 2 ≤ p) (z n M b : ℕ) :
    ((Finset.Icc 1 (b + M)).filter fun j => n % p^j < (p^b*z) % p^j).card =
    ((Finset.Icc 1 M).filter fun j => (n / p^b) % p^j < z % p^j).card := by sorry

theorem length_step {p : ℕ} (hp : 2 ≤ p) (e n i : ℕ) :
    (n % p^(e+i) + 1 < n % p^(e+(i+1)) + 1) ↔ 0 < n / p^(e+i) % p := by sorry
end

/- Runs.Frequency -/
section
variable {p a n i l x : ℕ}

/-- Aligned columns of valuation a − i at level i, for 1 ≤ i ≤ a. -/
def layer (p a n i : ℕ) : Finset ℕ :=
  (range (n+1)).filter fun x => p^(E p n+i) ∣ x ∧ v p n x + i = a

/-- Columns of valuation d in row n. -/
def hist (p n d : ℕ) : Finset ℕ :=
  (range (n+1)).filter fun x => v p n x = d

theorem mem_layer : x ∈ layer p a n i ↔
    x ≤ n ∧ p^(E p n+i) ∣ x ∧ v p n x + i = a := by sorry

theorem scale (hp : p.Prime) {b z : ℕ} (h : p^b*z ≤ n) :
    v p n (p^b*z) = v p (n/p^b) z := by sorry

theorem layer_size (hp : p.Prime) (hi : i ≤ a) :
    (layer p a n i).card = (hist p (n / p^(E p n+i)) (a-i)).card := by sorry

/-- Left endpoints of maximal runs of length l. -/
noncomputable def starts (p a n l : ℕ) : Finset ℕ := by
  classical
  exact (range (n+1)).filter fun x => Run p a n x l

theorem mem_starts : x ∈ starts p a n l ↔ Run p a n x l := by sorry

theorem decompose (hp : p.Prime) :
    starts p a n l = ((Icc 1 a).filter (fun i => L p n i = l)).biUnion (layer p a n) := by sorry

theorem frequency (hp : p.Prime) :
    (starts p a n l).card =
    ∑ i ∈ Icc 1 a with L p n i = l, (hist p (n / p^(E p n+i)) (a-i)).card := by sorry

/-- Indices between 1 and a contributing at least one start. -/
def layers (p a n : ℕ) : Finset ℕ :=
  (Icc 1 a).filter fun i => (layer p a n i).Nonempty

/-- Distinct lengths contributed by nonempty levels. -/
def spectrum (p a n : ℕ) := (layers p a n).image (L p n)

theorem spectrum_eq (hp : p.Prime) :
    (↑(spectrum p a n) : Set ℕ) = Lengths p a n := by sorry

theorem bound (p a n : ℕ) : (spectrum p a n).card ≤ a := by sorry
end

/- Runs.Conservation -/
section
variable {p a n i x y j l m : ℕ}

/-- Surviving columns in row n. -/
noncomputable def liveSet (p a n : ℕ) : Finset ℕ := by
  classical
  exact (range (n+1)).filter fun j => Live p a n j

theorem mem_liveSet : j ∈ liveSet p a n ↔ j ≤ n ∧ Live p a n j := by sorry

theorem run_cover (hp : p.Prime) (hj : j ∈ liveSet p a n) :
    ∃ x l, Run p a n x l ∧ x ≤ j ∧ j < x+l := by sorry

theorem run_start_unique (hx : Run p a n x l) (hy : Run p a n y m)
    (hxj : x ≤ j) (hjx : j < x+l) (hyj : y ≤ j) (hjy : j < y+m) : x = y := by sorry

theorem conservation (hp : p.Prime) :
    (liveSet p a n).card =
    ∑ i ∈ Icc 1 a, L p n i * (hist p (n / p^(E p n+i)) (a-i)).card := by sorry
end

/- Runs.Joint -/
section
variable {p a n l d i x j : ℕ}

theorem partition_valuation (hp : p.Prime) :
    liveSet p a n = (range a).biUnion (hist p n) := by sorry

theorem mass (hp : p.Prime) :
    ∑ d ∈ range a, (hist p n d).card =
    ∑ i ∈ Icc 1 a, L p n i * (hist p (n / p^(E p n+i)) (a-i)).card := by sorry

/-- Columns of valuation d lying in maximal runs of length l. -/
noncomputable def joint (p a n l d : ℕ) : Finset ℕ := by
  classical
  exact (range (n+1)).filter fun j => v p n j = d ∧
    ∃ x, Run p a n x l ∧ x ≤ j ∧ j < x+l

/-- Offsets of valuation d − (a − i) within a level i run of length l. -/
def offsets (p a l d i : ℕ) : Finset ℕ :=
  if a-i ≤ d then hist p (l-1) (d-(a-i)) else ∅

theorem mem_offsets (hl : 0 < l) :
    j ∈ offsets p a l d i ↔ j < l ∧ a-i + v p (l-1) j = d := by sorry

theorem joint_count (hp : p.Prime) (hl : 0 < l) :
    (joint p a n l d).card =
    ∑ i ∈ Icc 1 a with L p n i = l,
      (hist p (n / p^(E p n+i)) (a-i)).card *
        (if a-i ≤ d then (hist p (l-1) (d-(a-i))).card else 0) := by sorry

theorem sample_total : (liveSet 2 3 18).card = 13 := by sorry
end

/- Runs.Removal -/
section

/-- Digit constraints for beginning and ending each string of borrows. -/
def BorrowOK (p : ℕ) (D : ℕ → ℕ) (S : Finset ℕ) : Prop :=
  0 ∉ S ∧ ∀ i, (i ∉ S → i+1 ∈ S → D i < p-1) ∧ (i ∈ S → i+1 ∉ S → 0 < D i)
variable {p n M k d : ℕ} {D : ℕ → ℕ} {S T : Finset ℕ}

theorem borrow_remove (hS : BorrowOK p D S) (hp : 1 < p) (hT : BorrowOK p D T)
    (hne : ¬ S ⊆ T) :
    ∃ j ∈ S, j ∉ T ∧ BorrowOK p D (S.erase j) := by sorry

theorem borrow_interpolate {S : Finset ℕ} (hS : BorrowOK p D S) (hp : 1 < p) (hT : BorrowOK p D T)
    (h : T ⊆ S) (hlo : T.card ≤ d) (hhi : d ≤ S.card) :
    ∃ U, T ⊆ U ∧ U ⊆ S ∧ BorrowOK p D U ∧ U.card = d := by sorry

theorem borrowPrefix (hp : 1 < p) (hS : BorrowOK p (fun i => n / p^i % p) S)
    (hk : ∀ j ∈ S, k < j) (m : ℕ) :
    ∃ x < p^m, p^k ∣ x ∧ ∀ j ≤ m, n % p^j < x % p^j ↔ j ∈ S := by sorry

theorem borrow_realize (hS : BorrowOK p (fun i => n / p^i % p) S) (hp : 1 < p)
    (hb : S ⊆ Ioc k M) : ∃ x ≤ n, p^k ∣ x ∧ B p n x M = S := by sorry

theorem borrow_support (hp : 1 < p) (hn : n < p^M)
    (hgap : n / p^k % p < p-1) (hbound : p^(k+d) ≤ n) :
    ∃ x ≤ n, p^k ∣ x ∧ (B p n x M).card = d := by sorry
end

/- Runs.Support -/
section

theorem support_iff {p n M b d : ℕ} (hp : 1 < p) (hd : 0 < d) (hn : n < p^M) :
    (∃ x ≤ n, p^b ∣ x ∧ ((Finset.Icc 1 M).filter fun j => n % p^j < x % p^j).card = d) ↔
    ∃ k, b ≤ k ∧ n / p^k % p < p-1 ∧ p^(k+d) ≤ n := by sorry
end

/- Runs.First -/
section

/-- Digit criterion for attaining a distinct lengths at e = E p n. -/
def Rich (p a n e : ℕ) : Prop :=
  (∀ i, 1 ≤ i → i < a → 0 < n / p^(e+i) % p) ∧
  (∀ i, 1 ≤ i → i < a → ∃ k, i ≤ k ∧ n / p^(e+k) % p < p-1 ∧ p^(e+k+(a-i)) ≤ n)

/-- First row attaining a lengths for a ≥ 2. -/
def firstRow (p a : ℕ) : ℕ :=
  p^(if p = 2 then 2*a - 1 else a) + ∑ j ∈ Finset.range (a-1), p^(j+1)
variable {p a n e : ℕ}

/-- Sum of powers with exponents 1 through b. -/
def stairs (p b : ℕ) : ℕ := ∑ j ∈ Finset.range b, p^(j+1)

theorem stairs_succ (p b : ℕ) : stairs p (b+1) = stairs p b + p^(b+1) := by sorry

theorem stairs_lt (hp : 2 ≤ p) (b : ℕ) : stairs p b < p^(b+1) := by sorry

theorem stairs_mod {i b : ℕ} (hp : 2 ≤ p) (hi : i ≤ b) :
    stairs p b % p^(i+1) = stairs p i := by sorry

theorem stairs_floor {b : ℕ} (hp : 2 ≤ p)
    (hd : ∀ i, 1 ≤ i → i ≤ b → 0 < n / p^(e+i) % p) :
    stairs p b ≤ n % p^(e+b+1) := by sorry

theorem first_cap (hp : p.Prime) (ha : 2 ≤ a) (h : Rich p a n e) :
    p^(e+(if p = 2 then 2*a - 1 else a)) ≤ n := by sorry

theorem firstRow_le (hp : p.Prime) (ha : 2 ≤ a) (h : Rich p a n e) :
    firstRow p a ≤ n := by sorry

theorem firstRow_two (ha : 2 ≤ a) : firstRow 2 a = 2^(2*a-1) + 2^a - 2 := by sorry

theorem firstRow_odd (hp : 2 < p) (ha : 2 ≤ a) :
    firstRow p a = ∑ j ∈ Finset.range a, p^(j+1) := by sorry

theorem firstRow_mod (hp : p.Prime) (ha : 2 ≤ a) {i : ℕ} (hi : i < a) :
    firstRow p a % p^(i+1) = stairs p i := by sorry

theorem firstRow_digit (hp : p.Prime) (ha : 2 ≤ a) {i : ℕ} (hi : 1 ≤ i)
    (hia : i < a) : firstRow p a / p^i % p = 1 := by sorry

theorem firstRow_unit (hp : p.Prime) (ha : 2 ≤ a) : ¬ p ∣ firstRow p a + 1 := by sorry

theorem firstRow_gap (ha : 2 ≤ a) : firstRow 2 a / 2^a % 2 = 0 := by sorry

theorem firstRow_rich (hp : p.Prime) (ha : 2 ≤ a) : Rich p a (firstRow p a) 0 := by sorry
end

/- Runs.Extremal -/
section
variable {p a n i : ℕ}

theorem last_layer (p a n : ℕ) : 0 ∈ layer p a n a := by sorry

theorem layer_iff (hp : p.Prime) (hi : i < a) :
    (layer p a n i).Nonempty ↔
      ∃ k, i ≤ k ∧ n / p^(E p n+k) % p < p-1 ∧ p^(E p n+k+(a-i)) ≤ n := by sorry

theorem mono_L {j : ℕ} (h : i ≤ j) : L p n i ≤ L p n j := by sorry

theorem sharp_iff (hp : p.Prime) :
    (spectrum p a n).card = a ↔ Rich p a n (E p n) := by sorry

theorem prime_case (hp : p.Prime) (n : ℕ) : (spectrum p 1 n).card = 1 := by sorry

theorem first (hp : p.Prime) (ha : 2 ≤ a) :
    IsLeast {n | (spectrum p a n).card = a} (firstRow p a) := by sorry
end

/- Runs.Count -/
section
open scoped Classical

/-- Positive indices passing the size and divisibility tests for a request. -/
def Pass (p r b m : ℕ) : Prop :=
  0 < m ∧ r ≤ Nat.log p m ∧ (b = 0 ∨ ¬ p^(Nat.log p m + 1 - b) ∣ m+1)

theorem pass_first {p r b : ℕ} (hp : p.Prime) (hb : b ≤ r) :
    IsLeast {m | Pass p r b m} (p^r) := by sorry

theorem count_shifted {q : ℕ} (hq : 0 < q) (L U : ℕ) :
    ((Ico (q*L) U).filter fun m => q ∣ m+1).card = U/q-L := by sorry

theorem count_partial {p r b M D : ℕ} (hp : p.Prime) (hb : b ≤ r) (hr : r ≤ D)
    (hhi : M ≤ p^(D+1)) :
    ((Ico (p^D) M).filter fun m => ¬ Pass p r b m).card =
      (if b = 0 then 0 else M / p^(D+1-b) - p^(b-1)) := by sorry

theorem count_shell {p r b D : ℕ} (hp : p.Prime) (hb : b ≤ r) (hr : r ≤ D) :
    ((Ico (p^D) (p^(D+1))).filter fun m => ¬ Pass p r b m).card = (p-1)*(p^b/p) := by sorry

theorem count_exception {p r b D : ℕ} (hp : p.Prime) (hb : b ≤ r) (hr : r ≤ D) :
    ((range (p^D)).filter (fun m => ¬ Pass p r b m)).card =
      p^r + (D-r)*((p-1)*(p^b/p)) := by sorry

theorem count_through {p r b M D : ℕ} (hp : p.Prime) (hb : b ≤ r) (hr : r ≤ D)
    (hlo : p^D ≤ M) (hhi : M < p^(D+1)) :
    ((range M).filter (fun m => ¬ Pass p r b m)).card =
      p^r + (D-r)*((p-1)*(p^b/p)) + (if b = 0 then 0 else M / p^(D+1-b) - p^(b-1)) := by sorry
end

/- Runs.Minimal -/
section

/-- Index constructed to realize the least spectrum containing the request. -/
def pivot (p r b : ℕ) := p^r + p^(r-b) - 1

theorem pass_mono {p r b R B m : ℕ} (hR : R ≤ r) (hB : B ≤ b) (h : Pass p r b m) :
    Pass p R B m := by sorry

theorem pivot_iff {p r b R B : ℕ} (hp : p.Prime) (hb : b ≤ r) (hB : B ≤ R) :
    Pass p R B (pivot p r b) ↔ R ≤ r ∧ B ≤ b := by sorry
end

/- Runs.Windows -/
section

/-- Every required start has a good index within s further steps. -/
def Fit (a s : ℕ) (need bad : ℕ → Prop) : Prop :=
  ∀ i, 1 ≤ i → i < a → need i → ∃ k, i ≤ k ∧ k ≤ i+s ∧ ¬ bad k

/-- Maximal lengths of bad strings from required starts, unrestricted and ending just before a. -/
def Streak (a : ℕ) (need bad : ℕ → Prop) (r b : ℕ) : Prop :=
  let block := fun i t : ℕ => 1 ≤ i ∧ i < a ∧ need i ∧ i+t ≤ a ∧
    ∀ k, i ≤ k → k < i+t → bad k
  IsGreatest {t | t = 0 ∨ ∃ i, block i t} r ∧
  IsGreatest {t | t = 0 ∨ ∃ i, block i t ∧ i+t = a} b

theorem greatest_length {a : ℕ} (S : Set ℕ) (h₀ : 0 ∈ S)
    (ha : ∀ t ∈ S, t ≤ a) : ∃ t, IsGreatest S t := by sorry

theorem suffix_le {a r b : ℕ} {need bad : ℕ → Prop} (h : Streak a need bad r b) :
    b ≤ r := by sorry

theorem streak_exists (a : ℕ) (need bad : ℕ → Prop) :
    ∃ r b, Streak a need bad r b ∧ b ≤ r ∧ r < a+1 := by sorry

theorem fit_iff {a r b s : ℕ} {need bad : ℕ → Prop} (h : Streak a need bad r b) :
    Fit a s need bad ↔ r ≤ s ∧ (b = 0 ∨ ∃ j, j ≤ s-b ∧ ¬ bad (a+j)) := by sorry

theorem streak_congr {a r b : ℕ} {need bad need' bad' : ℕ → Prop}
    (h : Streak a need bad r b)
    (hn : ∀ i, 1 ≤ i → i < a → (need i ↔ need' i))
    (hd : ∀ i, 1 ≤ i → i < a → (bad i ↔ bad' i)) :
    Streak a need' bad' r b := by sorry
end

/- Runs.Envelope -/
section
variable {p n a i u : ℕ}

theorem max_length (hp : p.Prime) (ha : 0 < a) :
    IsGreatest (Lengths p a n) (L p n a) := by sorry

/-- All candidate lengths for fixed attainable maximum u. -/
def envelope (p a u : ℕ) : Finset ℕ :=
  (Icc 1 a).image fun i => u % p^(u.factorization p + i)

theorem L_digits (hp : p.Prime) (hi : 0 < i) :
    L p n i < p^(E p n+i) ∧ (L p n i).factorization p = E p n := by sorry

theorem candidates (hp : p.Prime) (ha : 0 < a) :
    (Icc 1 a).image (L p n) = envelope p a (L p n a) := by sorry

theorem upper_envelope (hp : p.Prime) (ha : 0 < a) :
    spectrum p a n ⊆ envelope p a (L p n a) := by sorry

/-- Row of index m in the progression with maximum u. -/
def rowAt (p a u m : ℕ) := u-1 + p^(u.factorization p+a)*m

theorem row_data (hp : p.Prime) (ha : 0 < a) (hu : 0 < u)
    (hb : u < p^(u.factorization p+a)) (m : ℕ) :
    E p (rowAt p a u m) = u.factorization p ∧
    L p (rowAt p a u m) a = u ∧
    rowAt p a u m / p^(u.factorization p+a) = m := by sorry

theorem fixed_longest (hp : p.Prime) (ha : 0 < a) (hu : 0 < u)
    (hb : u < p^(u.factorization p+a)) :
    IsGreatest (Lengths p a n) u ↔ ∃! m, n = rowAt p a u m := by sorry

/-- Rows in a subprogression realizing all candidate lengths. -/
def realize (p a u t : ℕ) :=
  u-1 + p^(u.factorization p + a) * (p^a+p^(a+1)*t)

theorem attainable (hp : p.Prime) (ha : 0 < a) (hu : 0 < u)
    (hb : u < p^(u.factorization p + a)) (t : ℕ) :
    L p (realize p a u t) a = u ∧
      layers p a (realize p a u t) = Icc 1 a ∧
      spectrum p a (realize p a u t) = envelope p a u := by sorry

theorem realizable_iff {p a u : ℕ} (hp : p.Prime) (ha : 0 < a) :
    (∃ n, IsGreatest (Lengths p a n) u) ↔ 0 < u ∧ u < p^(u.factorization p+a) := by sorry

theorem progression {p : ℕ} (hp : p.Prime) (a u t : ℕ) :
    realize p a u t < realize p a u (t+1) := by sorry
end

/- Runs.Cuts -/
section

/-- First level of a new candidate length at e = E p n. -/
def Need (p n e i : ℕ) : Prop :=
  i = 1 ∨ 0 < n / p^(e+(i-1)) % p

theorem absent_step {p a n i : ℕ} (hp : p.Prime) (hn : p^(E p n+a) ≤ n)
    (hi : i < a) (h : ¬ (layer p a n i).Nonempty) : L p n i < L p n (i+1) := by sorry

theorem subset_iff {p a n : ℕ} {S : Finset ℕ} (hp : p.Prime) (ha : 0 < a)
    (hn : p^(E p n+a) ≤ n) (hs : S ⊆ envelope p a (L p n a)) :
    S ⊆ spectrum p a n ↔
      ∀ i, 1 ≤ i → i < a → Need p n (E p n) i → L p n i ∈ S → (layer p a n i).Nonempty := by sorry

theorem small_spectrum {p a n : ℕ} (hp : p.Prime) (ha : 0 < a) (hn : n < p^(E p n+a)) :
    spectrum p a n = {L p n a} := by sorry
end

/- Runs.Targets -/
section
open scoped Classical
variable {p a n m u i r b D : ℕ} {S : Finset ℕ}

/-- First level of a candidate length requested by S. -/
def requested (p u : ℕ) (S : Finset ℕ) (i : ℕ) : Prop :=
  Need p (u-1) (u.factorization p) i ∧ u % p^(u.factorization p+i) ∈ S

/-- The digit in position e + i is maximal. -/
def saturated (p n e i : ℕ) : Prop := n / p^(e+i) % p = p-1

/-- The two string lengths for the request S at fixed maximum u. -/
def stats (p a u : ℕ) (S : Finset ℕ) (r b : ℕ) : Prop :=
  Streak a (requested p u S) (saturated p (u-1) (u.factorization p)) r b

theorem stats_exist (p a u : ℕ) (S : Finset ℕ) :
    ∃ r b, stats p a u S r b ∧ b ≤ r ∧ r < a+1 := by sorry

theorem missing_digit (hp : p.Prime) (m d : ℕ) :
    (∃ j, j < d ∧ m / p^j % p ≠ p-1) ↔ ¬ p^d ∣ m+1 := by sorry

theorem layer_window (hp : p.Prime) (hi : i < a) (hm : 0 < m)
    (hq : n / p^(E p n+a) = m) :
    (layer p a n i).Nonempty ↔
    ∃ k, i ≤ k ∧ k ≤ i + Nat.log p m ∧ ¬ saturated p n (E p n) k := by sorry

theorem low_digit {e : ℕ} (hl : n % p^(e+a) = u-1) (hi : i < a) :
    (u-1) / p^(e+i) % p = n / p^(e+i) % p := by sorry

theorem candidate_at (hp : p.Prime) (ha : 0 < a) (hl : L p n a = u)
    (hi : 1 ≤ i) (hia : i ≤ a) : L p n i = u % p^(u.factorization p+i) := by sorry

theorem transport (hp : p.Prime) (ha : 0 < a) (hl : L p n a = u)
    (st : stats p a u S r b) :
    Streak a (fun i => Need p n (E p n) i ∧ L p n i ∈ S)
      (saturated p n (E p n)) r b := by sorry

theorem suffix_test {s : ℕ} (hp : p.Prime) (h : b ≤ s)
    (hq : n / p^(E p n+a) = m) :
    (∃ j, j ≤ s-b ∧ ¬ saturated p n (E p n) (a+j)) ↔ ¬ p^(s+1-b) ∣ m+1 := by sorry

theorem targets_iff (hp : p.Prime) (ha : 0 < a) (hu : 0 < u)
    (hb : u < p^(u.factorization p+a)) (hs : S ⊆ envelope p a u)
    (hx : ∃ l ∈ S, l ≠ u) (st : stats p a u S r b) (m : ℕ) :
    S ⊆ spectrum p a (rowAt p a u m) ↔ Pass p r b m := by sorry

theorem census (hp : p.Prime) (ha : 0 < a) (hu : 0 < u)
    (hb : u < p^(u.factorization p+a)) (hs : S ⊆ envelope p a u)
    (hx : ∃ l ∈ S, l ≠ u) (st : stats p a u S r b) :
    IsLeast {m | S ⊆ spectrum p a (rowAt p a u m)} (p^r) ∧
    (∀ D, r ≤ D →
      ((Ico (p^D) (p^(D+1))).filter fun m => ¬ S ⊆ spectrum p a (rowAt p a u m)).card =
        (p-1)*(p^b/p)) ∧
    (∀ M D : ℕ, r ≤ D → p^D ≤ M → M < p^(D+1) →
      ((range M).filter fun m => ¬ S ⊆ spectrum p a (rowAt p a u m)).card =
        p^r + (D-r)*((p-1)*(p^b/p)) +
          (if b = 0 then 0 else M / p^(D+1-b) - p^(b-1))) := by sorry
end

/- Runs.Exact -/
section
open scoped Classical
variable {p a u m r b l R B : ℕ} {S : Finset ℕ}

theorem pivot_member (hp : p.Prime) (ha : 0 < a) (hu : 0 < u)
    (hb : u < p^(u.factorization p+a)) (hl : l ∈ envelope p a u) (hne : l ≠ u)
    (hbr : b ≤ r) (h : stats p a u {l} R B) :
    l ∈ spectrum p a (rowAt p a u (pivot p r b)) ↔ R ≤ r ∧ B ≤ b := by sorry

theorem maximum_mem (hp : p.Prime) (ha : 0 < a) (hu : 0 < u)
    (hb : u < p^(u.factorization p+a)) (m : ℕ) :
    u ∈ spectrum p a (rowAt p a u m) := by sorry

theorem least_spectrum (hp : p.Prime) (ha : 0 < a) (hu : 0 < u)
    (hb : u < p^(u.factorization p+a)) (hs : S ⊆ envelope p a u)
    (hx : ∃ l ∈ S, l ≠ u) (st : stats p a u S r b) :
    let T := spectrum p a (rowAt p a u (pivot p r b))
    insert u S ⊆ T ∧
      ∀ m, S ⊆ spectrum p a (rowAt p a u m) → T ⊆ spectrum p a (rowAt p a u m) := by sorry

theorem exact_iff (hp : p.Prime) (ha : 0 < a) (hu : 0 < u)
    (hb : u < p^(u.factorization p+a)) (hs : S ⊆ envelope p a u)
    (hx : ∃ l ∈ S, l ≠ u) (st : stats p a u S r b) :
    (∃ n, IsGreatest (Lengths p a n) u ∧ spectrum p a n = insert u S) ↔
      spectrum p a (rowAt p a u (pivot p r b)) = insert u S := by sorry

theorem count_initial (hp : p.Prime) (ha : 0 < a) (hu : 0 < u)
    (hb : u < p^(u.factorization p+a)) (hs : S ⊆ envelope p a u)
    (hx : ∃ l ∈ S, l ≠ u) (st : stats p a u S r b) {M : ℕ} (hM : M ≤ p^r) :
    ((range M).filter fun m => ¬ S ⊆ spectrum p a (rowAt p a u m)).card = M := by sorry
end

/- Runs.Tags -/
section

/-- The unique pair of string lengths for a singleton request. -/
noncomputable def tag (p a u l : ℕ) : ℕ × ℕ :=
  let h := stats_exist p a u {l}
  ⟨h.choose, h.choose_spec.choose⟩

theorem tag_spec (p a u l : ℕ) :
    stats p a u {l} (tag p a u l).1 (tag p a u l).2 := by sorry

theorem tag_of_stats {p a u x r b : ℕ} (h : stats p a u {x} r b) :
    tag p a u x = (r,b) := by sorry

theorem tag_shape {p a u : ℕ} (hp : p.Prime) (ha : 0 < a) (hu : 0 < u)
    (hb : u < p^(u.factorization p+a)) (l : ℕ) :
    (tag p a u l).2 = 0 ∨ (tag p a u l).2 = (tag p a u l).1 := by sorry

theorem tag_le {p a u r b x : ℕ} {S : Finset ℕ}
    (h : stats p a u S r b) (hx : x ∈ S) :
    (tag p a u x).1 ≤ r ∧ (tag p a u x).2 ≤ b := by sorry

theorem tag_max {p a u r b : ℕ} {S : Finset ℕ}
    (h : stats p a u S r b) (hs : S.Nonempty) :
    (∃ x ∈ S, (tag p a u x).1 = r) ∧ (∃ y ∈ S, (tag p a u y).2 = b) := by sorry
end

/- Runs.Order -/
section

/-- Candidates other than the fixed maximum u. -/
def shorter (p a u : ℕ) := (envelope p a u).erase u

/-- Shorter lengths occurring at index m in the progression. -/
def present (p a u m : ℕ) := (spectrum p a (rowAt p a u m)).erase u

/-- Downward closure among shorter candidates under coordinatewise comparison. -/
def ClosedRequest (p a u : ℕ) (S : Finset ℕ) : Prop :=
  ∀ y ∈ S, ∀ x ∈ shorter p a u, tag p a u x ≤ tag p a u y → x ∈ S
variable {p a u x y m : ℕ} {S : Finset ℕ}
variable (hp : p.Prime) (ha : 0 < a) (hu : 0 < u) (hb : u < p^(u.factorization p+a))
include hp ha hu hb

theorem present_subset (m : ℕ) : present p a u m ⊆ shorter p a u := by sorry

theorem present_full (m : ℕ) :
    insert u (present p a u m) = spectrum p a (rowAt p a u m) := by sorry

theorem present_zero : present p a u 0 = ∅ := by sorry

theorem tagged (hx : x ∈ shorter p a u) (m : ℕ) :
    x ∈ present p a u m ↔ Pass p (tag p a u x).1 (tag p a u x).2 m := by sorry

theorem forces_iff (hx : x ∈ shorter p a u) (hy : y ∈ shorter p a u) :
    (∀ m, y ∈ present p a u m → x ∈ present p a u m) ↔ tag p a u x ≤ tag p a u y := by sorry

theorem below_one {r b : ℕ} (hs : S.Nonempty) (st : stats p a u S r b)
    (hx : (tag p a u x).1 ≤ r ∧ (tag p a u x).2 ≤ b) :
    ∃ y ∈ S, tag p a u x ≤ tag p a u y := by sorry

theorem down_iff (hS : S ⊆ shorter p a u) :
    (∃ n, IsGreatest (Lengths p a n) u ∧ spectrum p a n = insert u S) ↔
    ClosedRequest p a u S := by sorry
end

/- Runs.Four -/
section

/-- Indices below M whose set contains S. -/
def hits (f : ℕ → Finset ℕ) (M : ℕ) (S : Finset ℕ) :=
  ((range M).filter fun m => S ⊆ f m).card

/-- Indices below M whose set equals S. -/
def exactHits (f : ℕ → Finset ℕ) (M : ℕ) (S : Finset ℕ) :=
  ((range M).filter fun m => f m = S).card

theorem four_terms {f : ℕ → Finset ℕ} {S : Finset ℕ} {x y : ℕ}
    (h : ∀ m, f m = S ↔ S ⊆ f m ∧ x ∉ f m ∧ y ∉ f m) (M : ℕ) :
    exactHits f M S + hits f M (insert x S) + hits f M (insert y S) =
      hits f M S + hits f M (insert x (insert y S)) := by sorry

theorem top_hits {f : ℕ → Finset ℕ} {S : Finset ℕ}
    (h : ∀ m, f m ⊆ S) (M : ℕ) : exactHits f M S = hits f M S := by sorry

theorem hits_complement (f : ℕ → Finset ℕ) (M : ℕ) (S : Finset ℕ) :
    hits f M S + ((range M).filter fun m => ¬ S ⊆ f m).card = M := by sorry
end

/- Runs.Distribution -/
section
variable {p a u x y m : ℕ} {S : Finset ℕ}

/-- Two excluded candidates whose upper sets cover the complement of S. -/
def Exclusions (p a u : ℕ) (S : Finset ℕ) (x y : ℕ) : Prop :=
  let U := shorter p a u \ S
  x ∈ U ∧ y ∈ U ∧ ∀ z ∈ U, tag p a u x ≤ tag p a u z ∨ tag p a u y ≤ tag p a u z

theorem pick {U : Finset ℕ} (hu : U.Nonempty) (f : ℕ → ℕ × ℕ)
    (cond : ℕ → Prop) (chain : ∀ x y, cond x → cond y → (f x).1 ≤ (f y).1 → f x ≤ f y) :
    ∃ x ∈ U, ∀ z ∈ U, cond z → f x ≤ f z := by sorry
variable (hp : p.Prime) (ha : 0 < a) (hu : 0 < u) (hb : u < p^(u.factorization p+a))
include hp ha hu hb

theorem exact_as_spectrum (hs : S ⊆ shorter p a u) (M : ℕ) :
    exactHits (present p a u) M S =
    ((range M).filter fun m => spectrum p a (rowAt p a u m) = insert u S).card := by sorry

theorem two_exclusions (hne : (shorter p a u \ S).Nonempty) :
    ∃ x y, Exclusions p a u S x y := by sorry

theorem exact_by_exclusion (h : Exclusions p a u S x y) (m : ℕ) :
    present p a u m = S ↔
      S ⊆ present p a u m ∧ x ∉ present p a u m ∧ y ∉ present p a u m := by sorry

theorem distribution (h : Exclusions p a u S x y) (M : ℕ) :
    let f := present p a u
    exactHits f M S + hits f M (insert x S) + hits f M (insert y S) =
      hits f M S + hits f M (insert x (insert y S)) := by sorry

theorem distribution_one (h : Exclusions p a u S x x) (M : ℕ) :
    exactHits (present p a u) M S + hits (present p a u) M (insert x S) =
      hits (present p a u) M S := by sorry

theorem distribution_top (M : ℕ) :
    exactHits (present p a u) M (shorter p a u) = hits (present p a u) M (shorter p a u) := by sorry
omit hp ha hu hb in
theorem hits_by_complement (hs : S ⊆ shorter p a u) (M : ℕ) :
    hits (present p a u) M S +
    ((range M).filter fun m => ¬ S ⊆ spectrum p a (rowAt p a u m)).card = M := by sorry
omit hp ha hu hb in
theorem hits_empty (p a u M : ℕ) : hits (present p a u) M ∅ = M := by sorry
end

/- Runs.Illustration -/
section

theorem illustration_data :
    [1,2,3,4,5,6].map (L 2 54) = [1,3,7,7,23,55] ∧
    shorter 2 6 55 = {1,3,7,23} ∧ rowAt 2 6 55 3 = 246 := by sorry

/-- Digit checks for length l at level i with string length t in the modulo 64 example. -/
def digits (l i t : ℕ) : Prop :=
  1 ≤ i ∧ i < 6 ∧ i+t ≤ 6 ∧
  (∀ j : Fin 6, 1 ≤ j.val → (requested 2 55 {l} j.val ↔ j.val = i)) ∧
  (∀ k : Fin 6, i ≤ k.val → k.val < i+t → saturated 2 54 (Nat.factorization 55 2) k.val) ∧
  (i+t < 6 → ¬ saturated 2 54 (Nat.factorization 55 2) (i+t))

theorem read_tag {l i t : ℕ} (hd : digits l i t) :
    tag 2 6 55 l = (t, if i+t = 6 then t else 0) := by sorry

theorem illustration_tags :
    tag 2 6 55 1 = (2,0) ∧ tag 2 6 55 3 = (1,0) ∧
    tag 2 6 55 7 = (0,0) ∧ tag 2 6 55 23 = (1,1) := by sorry

theorem illustration_exact (m : ℕ) :
    spectrum 2 6 (54+64*m) = {3,7,55} ↔ m = 3 := by sorry
end

/- Runs.Examples -/
section
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem first_examples :
    firstRow 2 3 = 38 ∧ firstRow 2 4 = 142 ∧ firstRow 3 4 = 120 ∧ firstRow 5 4 = 780 := by sorry

theorem sample :
    E 2 18 = 0 ∧
    (L 2 18 1, layer 2 3 18 1) = (1,{4,6,12,14}) ∧
    (L 2 18 2, layer 2 3 18 2) = (3,{8}) ∧
    (L 2 18 3, layer 2 3 18 3) = (3,{0,16}) := by sorry

theorem sample_runs :
    starts 2 3 18 1 = {4,6,12,14} ∧ starts 2 3 18 3 = {0,8,16} ∧
    spectrum 2 3 18 = {1,3} ∧ (starts 2 3 18 1).card = 4 ∧
    (starts 2 3 18 3).card = 3 := by sorry

theorem request_three :
    stats 2 3 3 {1} 1 0 ∧ ∀ m, 1 ∈ spectrum 2 3 (2+8*m) ↔ 2 ≤ m := by sorry

theorem stats_seven {S : Finset ℕ} (hs : 1 ∈ S) : stats 2 3 7 S 2 2 := by sorry

theorem request_seven :
    stats 2 3 7 {1,3} 2 2 ∧
    IsLeast {m | ({1,3} : Finset ℕ) ⊆ spectrum 2 3 (6+8*m)} 4 ∧
    (∀ m : ℕ, 4 ≤ m → m < 8 →
      (¬ ({1,3} : Finset ℕ) ⊆ spectrum 2 3 (6+8*m) ↔ m = 5 ∨ m = 7)) := by sorry

theorem forced_three :
    (¬ ∃ n, IsGreatest (Lengths 2 3 n) 7 ∧ spectrum 2 3 n = {7,1}) ∧
    spectrum 2 3 22 = {3,7} := by sorry

theorem tags_eight :
    tag 2 3 3 1 = (1,0) ∧ tag 2 3 7 1 = (2,2) ∧ tag 2 3 7 3 = (1,1) := by sorry
end

/- Runs -/
section

theorem classification {p : ℕ} (hp : p.Prime) (a n : ℕ) (ha : 0 < a) :
    (∀ x l, Run p a n x l ↔ ∃ i ∈ Icc 1 a, ∃ z ≤ n / p^(E p n+i),
      x = p^(E p n+i)*z ∧ l = L p n i ∧ v p (n / p^(E p n+i)) z = a-i) ∧
    (↑(spectrum p a n) : Set ℕ) = Lengths p a n ∧ (spectrum p a n).card ≤ a ∧
    ((spectrum p a n).card = a ↔ Rich p a n (E p n)) ∧
    IsGreatest (Lengths p a n) (L p n a) := by sorry
end

/- PaperDetails -/
section
open scoped Classical
variable {p a n x l i j b r d e m u t : ℕ}

theorem length_residue (hp : p.Prime) (hi : 0 < i) :
    L p n i = (n+1) % p^(E p n+i) := by sorry

theorem length_recurrence (p n i : ℕ) :
    L p n (i+1) = L p n i + p^(E p n+i) * (n / p^(E p n+i) % p) := by sorry

theorem split_block (hp : p.Prime) {z R : ℕ} (hn : n = p^b*m + R)
    (hR : R < p^b) (hz : z ≤ m) (hr : r ≤ R) :
    v p n (p^b*z+r) = v p m z + v p R r := by sorry

theorem adjacent_identity (_hp : p.Prime) (hx : 0 < x) (hn : x ≤ n) :
    v p n (x-1) + (n+1-x).factorization p = v p n x + x.factorization p := by sorry

theorem unique_pair (hp : p.Prime) (ha : 0 < a) :
    Run p a n x l ↔ ∃! w : ℕ × ℕ, w.1 ∈ Icc 1 a ∧ w.2 ≤ n / p^(E p n+w.1) ∧
      x = p^(E p n+w.1)*w.2 ∧ l = L p n w.1 ∧ v p (n / p^(E p n+w.1)) w.2 = a-w.1 := by sorry

theorem pair_profile (hp : p.Prime) {z : ℕ} (hz : z ≤ n / p^(E p n+i))
    (hv : v p (n / p^(E p n+i)) z = a-i) (hr : r < L p n i) :
    v p n (p^(E p n+i)*z+r) = a-i + v p (L p n i-1) r := by sorry

theorem valuation_support (hp : p.Prime) (hd : 0 < d) :
    (∃ x ≤ n, p^b ∣ x ∧ v p n x = d) ↔
    ∃ k, b ≤ k ∧ n / p^k % p < p-1 ∧ p^(k+d) ≤ n := by sorry

theorem valuation_interval (hp : p.Prime) (hx : x ≤ n) (hd : d ≤ v p n x) :
    ∃ y ≤ n, v p n y = d := by sorry

theorem scaled_first (hp : p.Prime) (ha : 2 ≤ a) (h : Rich p a n e) :
    p^(e+(if p=2 then 2*a-1 else a)) + ∑ j ∈ range (a-1), p^(e+(j+1)) ≤ n := by sorry

theorem example_table :
    (List.range 3).map (fun j =>
      let q := 2^(E 2 18+(j+1))
      (q,18/q,3-(j+1),(hist 2 (18/q) (3-(j+1))).card)) =
    [(2,9,2,4),(4,4,1,1),(8,2,0,2)] := by sorry

theorem leading_position (hp : p.Prime) (ha : 0 < a) (hu : 0 < u)
    (hb : u < p^(u.factorization p+a)) (hm : 0 < m) :
    Nat.log p (rowAt p a u m) = u.factorization p + a + Nat.log p m := by sorry

theorem first_candidate (hb : u < p^(u.factorization p+a)) (hl : l ∈ shorter p a u) :
    ∃ i, i < a ∧ IsLeast {j : ℕ | 1 ≤ j ∧ u % p^(u.factorization p+j) = l} i := by sorry

theorem requested_first (hp : p.Prime) (ha : 0 < a) (hu : 0 < u)
    (hb : u < p^(u.factorization p+a)) (hi : 1 ≤ i) (hia : i < a) :
    requested p u {l} i ↔ IsLeast {j : ℕ | 1 ≤ j ∧ u % p^(u.factorization p+j) = l} i := by sorry

theorem tag_digits (hp : p.Prime) (ha : 0 < a) (hu : 0 < u)
    (hb : u < p^(u.factorization p+a)) (hia : i < a)
    (first : IsLeast {j : ℕ | 1 ≤ j ∧ u % p^(u.factorization p+j) = l} i) :
    IsGreatest {t : ℕ | i+t ≤ a ∧ ∀ k, i ≤ k → k < i+t →
      (u-1) / p^(u.factorization p+k) % p = p-1} (tag p a u l).1 ∧
    (tag p a u l).2 = if i+(tag p a u l).1 = a then (tag p a u l).1 else 0 := by sorry

theorem exceptional_window (hp : p.Prime) {s : ℕ} (hs : r ≤ s)
    (lo : p^s ≤ m) (hi : m < p^(s+1)) :
    ¬ Pass p r b m ↔ 0 < b ∧ p^(s+1-b) ∣ m+1 := by sorry

theorem kappa (hp : p.Prime) (b : ℕ) :
    (p-1)*(p^b/p) = if b=0 then 0 else (p-1)*p^(b-1) := by sorry

theorem pivot_set (hp : p.Prime) (ha : 0 < a) (hu : 0 < u)
    (hb : u < p^(u.factorization p+a)) (hbr : b ≤ r) :
    present p a u (pivot p r b) = (shorter p a u).filter fun x => tag p a u x ≤ (r,b) := by sorry

theorem chain_choices (hp : p.Prime) (ha : 0 < a) (hu : 0 < u)
    (hb : u < p^(u.factorization p+a)) {S : Finset ℕ} {y : ℕ}
    (hx : x ∈ shorter p a u \ S) (hy : y ∈ shorter p a u \ S)
    (h : ∀ z ∈ shorter p a u \ S, ∃ w ∈ ({x,y} : Finset ℕ),
      ((tag p a u w).2 = 0 ↔ (tag p a u z).2 = 0) ∧ (tag p a u w).1 ≤ (tag p a u z).1) :
    Exclusions p a u S x y := by sorry

theorem repeat_digit (hp : p.Prime) (hij : i < j) (h : L p n i = L p n j) :
    n / p^(E p n+i) % p = 0 := by sorry

theorem reflected_start (hp : p.Prime) (ha : 0 < a)
    (h : Run p a n x l) : Run p a n (n-(x+(l-1))) l := by sorry

theorem at_zero (hp : p.Prime) (ha : 0 < a) (n : ℕ) :
    Run p a n 0 (L p n a) := by sorry

theorem borrow_levels (hp : p.Prime) (hx : x ≤ n) (hn : n < p^m) :
    (↑(B p n x m) : Set ℕ) = {j : ℕ | 1 ≤ j ∧ n % p^j < x % p^j} := by sorry

theorem example_seven_shells :
    rowAt 2 3 7 4 = 38 ∧ ∀ s : ℕ, 2 ≤ s →
      ((Ico (2^s) (2^(s+1))).filter fun m =>
        ¬ ({1,3} : Finset ℕ) ⊆ spectrum 2 3 (6+8*m)).card = 2 := by sorry

theorem example_comparison :
    ¬ tag 2 6 55 1 ≤ tag 2 6 55 23 ∧ ¬ tag 2 6 55 23 ≤ tag 2 6 55 1 ∧
    7 ∈ present 2 6 55 2 ∧ 7 ∈ present 2 6 55 3 ∧
    23 ∈ present 2 6 55 2 ∧ 23 ∉ present 2 6 55 3 := by sorry

theorem example_unique (n : ℕ) :
    spectrum 2 6 n = {3,7,55} ↔ n = 246 := by sorry

theorem opening_order (x l : ℕ) :
    Run 2 3 18 x l ↔ (x,l) ∈ [(0,3),(4,1),(6,1),(8,3),(12,1),(14,1),(16,3)] := by sorry

theorem opening_inverse (n : ℕ) :
    (IsGreatest (Lengths 2 3 n) 3 ∧ 1 ∈ Lengths 2 3 n) ↔
      ∃ m, 2 ≤ m ∧ n = 2+8*m := by sorry

theorem initial_layers (hp : p.Prime) (ha : 0 < a) (hu : 0 < u)
    (hb : u < p^(u.factorization p+a)) (hi : i < a) :
    ¬ (layer p a (rowAt p a u 0) i).Nonempty := by sorry
end

end Runs
