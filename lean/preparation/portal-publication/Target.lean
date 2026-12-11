import Mathlib

def wishpool_target_prop : Prop :=
  let s : ℕ → ℤ := fun n =>
    Finset.sum (Finset.range (n + 1)) (fun k =>
      (-1 : ℤ) ^ k * (Nat.choose (2 * n + 2) k : ℤ) *
        (Nat.choose (5 * n - 4 * k) (2 * n - 1) : ℤ))
  s 2 = 0 ∧ ∀ n : ℕ, 2 ≤ n → s (n + 1) < s n
