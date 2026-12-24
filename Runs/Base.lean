module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Runs

def Live (p a n j : ℕ) : Prop := ¬ p ^ a ∣ n.choose j

def Run (p a n s l : ℕ) : Prop :=
  0 < l ∧ s + l ≤ n + 1 ∧ (∀ r < l, Live p a n (s+r)) ∧
  (s = 0 ∨ ¬ Live p a n (s-1)) ∧ ¬ Live p a n (s+l)

def Lengths (p a n : ℕ) : Set ℕ := {l | ∃ s, Run p a n s l}

end Runs
