import Target
import Mathlib

/-!
Strict decrease of the Miró-Roig–Tran alternating binomial sums.

Proof sketch:
Let Q(X) = 1 + X + X^2 + X^3 in ℤ[X], and c(m, r) = [X^r] Q(X)^m.
Using the truncated negative binomial polynomial B_d(X) = ∑_{j ≤ N} C(j + d, d) X^j,
which satisfies [X^r] ((1 - X)^(d+1) B_d(X)) = δ_{r,0} for r ≤ N, the polynomial identity
  (1 - X^4)^(2n+2) B_{2n-1}(X) = ((1 - X)^(2n) B_{2n-1}(X)) * (1 - X)^2 Q(X)^(2n+2)
extracts
  s(n) = c(2n+2, 3n+1) - 2 c(2n+2, 3n) + c(2n+2, 3n-1).
Since (1 - X) Q(X) = 1 - X^4 and c(2n+2, 3n+4) = c(2n+2, 3n+2) by symmetry, we also get
  s(n+1) = c(2n+2, 3n+2) - 2 c(2n+2, 3n) + c(2n+2, 3n-4),
so s(n) - s(n+1) = (c(2n+2, 3n-1) - c(2n+2, 3n-4)) - (c(2n+2, 3n+2) - c(2n+2, 3n+1)).
Differentiating Q(X)^m gives the exact linear recurrence
  (r+3) c(m,r+3) + (r+2) c(m,r+2) + (r+1) c(m,r+1) + r c(m,r)
    = m c(m,r+2) + 2m c(m,r+1) + 3m c(m,r).
Evaluating at m = 2n+2 and r = 3n-1, 3n-4, combined with unimodality and positivity of
c(m, r), yields s(n+1) < s(n) for all n ≥ 5. The cases n = 2, 3, 4 and s(2) = 0 are
checked directly.
-/

private def af13_s (n : ℕ) : ℤ :=
  Finset.sum (Finset.range (n + 1)) (fun k =>
    (-1 : ℤ) ^ k * (Nat.choose (2 * n + 2) k : ℤ) *
      (Nat.choose (5 * n - 4 * k) (2 * n - 1) : ℤ))

private noncomputable def quadPoly : Polynomial ℤ :=
  1 + Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3

private noncomputable def quadCoeff (m r : ℕ) : ℤ :=
  (quadPoly ^ m).coeff r

private lemma quadPoly_mul_one_sub_X :
    (1 - Polynomial.X) * quadPoly = 1 - Polynomial.X ^ 4 := by
  unfold quadPoly
  ring

private lemma quadCoeff_zero (r : ℕ) :
    quadCoeff 0 r = if r = 0 then 1 else 0 := by
  simp [quadCoeff, Polynomial.coeff_one]

private lemma coeff_mul_X_ite (p : Polynomial ℤ) (r : ℕ) :
    (p * Polynomial.X).coeff r = if 1 ≤ r then p.coeff (r - 1) else 0 := by
  have h := Polynomial.coeff_mul_X_pow' p 1 r
  simpa [pow_one] using h

private lemma quadCoeff_succ (m r : ℕ) :
    quadCoeff (m + 1) r =
      quadCoeff m r +
      (if 1 ≤ r then quadCoeff m (r - 1) else 0) +
      (if 2 ≤ r then quadCoeff m (r - 2) else 0) +
      (if 3 ≤ r then quadCoeff m (r - 3) else 0) := by
  unfold quadCoeff
  rw [pow_succ]
  nth_rw 2 [quadPoly]
  simp only [mul_add, mul_one, Polynomial.coeff_add, Polynomial.coeff_mul_X_pow', coeff_mul_X_ite]

private lemma quadCoeff_eq_zero_of_gt (m r : ℕ) (h : 3 * m < r) :
    quadCoeff m r = 0 := by
  induction m generalizing r with
  | zero =>
    rw [quadCoeff_zero]
    split_ifs <;> omega
  | succ m ih =>
    rw [quadCoeff_succ]
    have h0 : quadCoeff m r = 0 := ih r (by omega)
    have h1 : (if 1 ≤ r then quadCoeff m (r - 1) else 0) = 0 := by
      split_ifs with hr
      · exact ih (r - 1) (by omega)
      · rfl
    have h2 : (if 2 ≤ r then quadCoeff m (r - 2) else 0) = 0 := by
      split_ifs with hr
      · exact ih (r - 2) (by omega)
      · rfl
    have h3 : (if 3 ≤ r then quadCoeff m (r - 3) else 0) = 0 := by
      split_ifs with hr
      · exact ih (r - 3) (by omega)
      · rfl
    rw [h0, h1, h2, h3]
    ring

private lemma quadCoeff_nonneg (m r : ℕ) : 0 ≤ quadCoeff m r := by
  induction m generalizing r with
  | zero =>
    rw [quadCoeff_zero]
    split_ifs <;> norm_num
  | succ m ih =>
    rw [quadCoeff_succ]
    have h0 : 0 ≤ quadCoeff m r := ih r
    have h1 : 0 ≤ if 1 ≤ r then quadCoeff m (r - 1) else 0 := by
      split_ifs <;> [exact ih _; exact le_rfl]
    have h2 : 0 ≤ if 2 ≤ r then quadCoeff m (r - 2) else 0 := by
      split_ifs <;> [exact ih _; exact le_rfl]
    have h3 : 0 ≤ if 3 ≤ r then quadCoeff m (r - 3) else 0 := by
      split_ifs <;> [exact ih _; exact le_rfl]
    linarith

private lemma quadCoeff_pos (m r : ℕ) (h : r ≤ 3 * m) : 0 < quadCoeff m r := by
  induction m generalizing r with
  | zero =>
    have hr : r = 0 := by omega
    subst hr
    simp [quadCoeff_zero]
  | succ m ih =>
    rw [quadCoeff_succ]
    have h0 : 0 ≤ quadCoeff m r := quadCoeff_nonneg m r
    have h1 : 0 ≤ if 1 ≤ r then quadCoeff m (r - 1) else 0 := by
      split_ifs <;> [exact quadCoeff_nonneg _ _; exact le_rfl]
    have h2 : 0 ≤ if 2 ≤ r then quadCoeff m (r - 2) else 0 := by
      split_ifs <;> [exact quadCoeff_nonneg _ _; exact le_rfl]
    have h3 : 0 ≤ if 3 ≤ r then quadCoeff m (r - 3) else 0 := by
      split_ifs <;> [exact quadCoeff_nonneg _ _; exact le_rfl]
    by_cases hr0 : r ≤ 3 * m
    · have := ih r hr0; linarith
    · by_cases hr1 : r = 3 * m + 1
      · have hpos : 0 < if 1 ≤ r then quadCoeff m (r - 1) else 0 := by
          simp only [show 1 ≤ r by omega, ↓reduceIte]
          exact ih (r - 1) (by omega)
        linarith
      · by_cases hr2 : r = 3 * m + 2
        · have hpos : 0 < if 2 ≤ r then quadCoeff m (r - 2) else 0 := by
            simp only [show 2 ≤ r by omega, ↓reduceIte]
            exact ih (r - 2) (by omega)
          linarith
        · have hpos : 0 < if 3 ≤ r then quadCoeff m (r - 3) else 0 := by
            simp only [show 3 ≤ r by omega, ↓reduceIte]
            exact ih (r - 3) (by omega)
          linarith

private lemma quadCoeff_symm (m r : ℕ) (h : r ≤ 3 * m) :
    quadCoeff m (3 * m - r) = quadCoeff m r := by
  induction m generalizing r with
  | zero =>
    have hr : r = 0 := by omega
    subst hr
    rfl
  | succ m ih =>
    rw [quadCoeff_succ, quadCoeff_succ]
    have t0 : quadCoeff m (3 * (m + 1) - r) =
        if 3 ≤ r then quadCoeff m (r - 3) else 0 := by
      split_ifs with hr
      · have heq : 3 * (m + 1) - r = 3 * m - (r - 3) := by omega
        rw [heq]
        exact ih (r - 3) (by omega)
      · exact quadCoeff_eq_zero_of_gt m (3 * (m + 1) - r) (by omega)
    have t1 : (if 1 ≤ 3 * (m + 1) - r then quadCoeff m (3 * (m + 1) - r - 1) else 0) =
        if 2 ≤ r then quadCoeff m (r - 2) else 0 := by
      split_ifs with h1 h2
      · have heq : 3 * (m + 1) - r - 1 = 3 * m - (r - 2) := by omega
        rw [heq]
        exact ih (r - 2) (by omega)
      · exact quadCoeff_eq_zero_of_gt m (3 * (m + 1) - r - 1) (by omega)
      · exact (quadCoeff_eq_zero_of_gt m (r - 2) (by omega)).symm
      · rfl
    have t2 : (if 2 ≤ 3 * (m + 1) - r then quadCoeff m (3 * (m + 1) - r - 2) else 0) =
        if 1 ≤ r then quadCoeff m (r - 1) else 0 := by
      split_ifs with h1 h2
      · have heq : 3 * (m + 1) - r - 2 = 3 * m - (r - 1) := by omega
        rw [heq]
        exact ih (r - 1) (by omega)
      · exact quadCoeff_eq_zero_of_gt m (3 * (m + 1) - r - 2) (by omega)
      · exact (quadCoeff_eq_zero_of_gt m (r - 1) (by omega)).symm
      · rfl
    have t3 : (if 3 ≤ 3 * (m + 1) - r then quadCoeff m (3 * (m + 1) - r - 3) else 0) =
        quadCoeff m r := by
      split_ifs with h1
      · have heq : 3 * (m + 1) - r - 3 = 3 * m - r := by omega
        rw [heq]
        exact ih r (by omega)
      · exact (quadCoeff_eq_zero_of_gt m r (by omega)).symm
    rw [t0, t1, t2, t3]
    ring

private lemma quadCoeff_diff_succ (m r : ℕ) :
    quadCoeff (m + 1) (r + 1) - quadCoeff (m + 1) r =
      quadCoeff m (r + 1) - (if 3 ≤ r then quadCoeff m (r - 3) else 0) := by
  rw [quadCoeff_succ, quadCoeff_succ]
  simp only [show 1 ≤ r + 1 by omega, ↓reduceIte, Nat.add_sub_cancel]
  by_cases hr1 : 1 ≤ r
  · simp only [hr1, show 2 ≤ r + 1 by omega, ↓reduceIte, show r + 1 - 2 = r - 1 by omega]
    by_cases hr2 : 2 ≤ r
    · simp only [hr2, show 3 ≤ r + 1 by omega, ↓reduceIte, show r + 1 - 3 = r - 2 by omega]
      ring
    · simp only [hr2, show ¬ (3 ≤ r + 1) by omega, show ¬ (3 ≤ r) by omega, ↓reduceIte]
      ring
  · simp only [hr1, show ¬ (2 ≤ r + 1) by omega, show ¬ (2 ≤ r) by omega,
      show ¬ (3 ≤ r + 1) by omega, show ¬ (3 ≤ r) by omega, ↓reduceIte]
    ring

private lemma quadCoeff_mono (m : ℕ) :
    ∀ a b : ℕ, a ≤ b → 2 * b ≤ 3 * m → quadCoeff m a ≤ quadCoeff m b := by
  induction m with
  | zero =>
    intro a b hab hb
    have ha : a = 0 := by omega
    have hb0 : b = 0 := by omega
    subst ha; subst hb0; exact le_rfl
  | succ m ih =>
    have hstep : ∀ r : ℕ, 2 * (r + 1) ≤ 3 * (m + 1) →
        quadCoeff (m + 1) r ≤ quadCoeff (m + 1) (r + 1) := by
      intro r hr
      have hdiff := quadCoeff_diff_succ m r
      by_cases hr3 : 3 ≤ r
      · simp only [hr3, ↓reduceIte] at hdiff
        have hle : quadCoeff m (r - 3) ≤ quadCoeff m (r + 1) := by
          by_cases hhalf : 2 * (r + 1) ≤ 3 * m
          · exact ih (r - 3) (r + 1) (by omega) hhalf
          · have hrle : r + 1 ≤ 3 * m := by omega
            rw [← quadCoeff_symm m (r + 1) hrle]
            exact ih (r - 3) (3 * m - (r + 1)) (by omega) (by omega)
        linarith
      · simp only [hr3, ↓reduceIte] at hdiff
        have hnn := quadCoeff_nonneg m (r + 1)
        linarith
    intro a b hab hb
    induction b with
    | zero =>
      have ha : a = 0 := by omega
      subst ha; exact le_rfl
    | succ b ihb =>
      by_cases h : a = b + 1
      · subst h; exact le_rfl
      · have h1 : quadCoeff (m + 1) a ≤ quadCoeff (m + 1) b :=
          ihb (by omega) (by omega)
        have h2 : quadCoeff (m + 1) b ≤ quadCoeff (m + 1) (b + 1) :=
          hstep b hb
        exact le_trans h1 h2

private lemma quadPoly_deriv_eq :
    Polynomial.derivative quadPoly = 1 + 2 * Polynomial.X + 3 * Polynomial.X ^ 2 := by
  unfold quadPoly
  simp only [Polynomial.derivative_add, Polynomial.derivative_one, Polynomial.derivative_X,
    Polynomial.derivative_pow]
  norm_num

private lemma quadPoly_mul_deriv_pow (m : ℕ) :
    quadPoly * Polynomial.derivative (quadPoly ^ m) =
      (m : Polynomial ℤ) * Polynomial.derivative quadPoly * quadPoly ^ m := by
  cases m with
  | zero => simp
  | succ m =>
    rw [Polynomial.derivative_pow]
    simp only [Polynomial.C_eq_natCast]
    push_cast
    ring

private lemma quadCoeff_deriv_rec_add3 (m r : ℕ) :
    ((r + 3 : ℕ) : ℤ) * quadCoeff m (r + 3) +
    ((r + 2 : ℕ) : ℤ) * quadCoeff m (r + 2) +
    ((r + 1 : ℕ) : ℤ) * quadCoeff m (r + 1) +
    (r : ℤ) * quadCoeff m r =
    (m : ℤ) * quadCoeff m (r + 2) +
    2 * (m : ℤ) * quadCoeff m (r + 1) +
    3 * (m : ℤ) * quadCoeff m r := by
  have hpoly := quadPoly_mul_deriv_pow m
  rw [quadPoly_deriv_eq] at hpoly
  have hcoeff := congrArg (fun p : Polynomial ℤ => p.coeff (r + 2)) hpoly
  have hlhs : (quadPoly * Polynomial.derivative (quadPoly ^ m)).coeff (r + 2) =
      ((r + 3 : ℕ) : ℤ) * quadCoeff m (r + 3) +
      ((r + 2 : ℕ) : ℤ) * quadCoeff m (r + 2) +
      ((r + 1 : ℕ) : ℤ) * quadCoeff m (r + 1) +
      (r : ℤ) * quadCoeff m r := by
    have hmul : quadPoly * Polynomial.derivative (quadPoly ^ m) =
        Polynomial.derivative (quadPoly ^ m) +
        Polynomial.derivative (quadPoly ^ m) * Polynomial.X +
        Polynomial.derivative (quadPoly ^ m) * Polynomial.X ^ 2 +
        Polynomial.derivative (quadPoly ^ m) * Polynomial.X ^ 3 := by
      unfold quadPoly
      ring
    rw [hmul]
    simp only [Polynomial.coeff_add, Polynomial.coeff_mul_X_pow', coeff_mul_X_ite]
    simp only [show 1 ≤ r + 2 by omega, show 2 ≤ r + 2 by omega, ↓reduceIte,
      show r + 2 - 1 = r + 1 by omega, show r + 2 - 2 = r by omega]
    by_cases hr3 : 3 ≤ r + 2
    · simp only [hr3, ↓reduceIte, Polynomial.coeff_derivative, quadCoeff]
      have e3 : r + 2 - 3 + 1 = r := by omega
      have hcast : ((r - 1 : ℕ) : ℤ) + 1 = (r : ℤ) := by omega
      rw [e3]
      push_cast
      rw [hcast]
      ring
    · have hr0 : r = 0 := by omega
      subst hr0
      simp only [hr3, ↓reduceIte, Polynomial.coeff_derivative, quadCoeff]
      norm_num
      ring
  have hrhs : ((m : Polynomial ℤ) * (1 + 2 * Polynomial.X + 3 * Polynomial.X ^ 2) * quadPoly ^ m).coeff (r + 2) =
      (m : ℤ) * quadCoeff m (r + 2) +
      2 * (m : ℤ) * quadCoeff m (r + 1) +
      3 * (m : ℤ) * quadCoeff m r := by
    have hmul : (m : Polynomial ℤ) * (1 + 2 * Polynomial.X + 3 * Polynomial.X ^ 2) * quadPoly ^ m =
        Polynomial.C (m : ℤ) * (quadPoly ^ m) +
        Polynomial.C (2 * (m : ℤ)) * (quadPoly ^ m * Polynomial.X) +
        Polynomial.C (3 * (m : ℤ)) * (quadPoly ^ m * Polynomial.X ^ 2) := by
      simp only [map_mul, map_ofNat, Polynomial.C_eq_natCast]
      ring
    rw [hmul]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X_pow',
      coeff_mul_X_ite, show 1 ≤ r + 2 by omega, show 2 ≤ r + 2 by omega, ↓reduceIte,
      show r + 2 - 1 = r + 1 by omega, show r + 2 - 2 = r by omega]
    rfl
  rw [hlhs, hrhs] at hcoeff
  exact hcoeff

private noncomputable def truncBinom (N d : ℕ) : Polynomial ℤ :=
  Finset.sum (Finset.range (N + 1)) (fun j =>
    Polynomial.C (Nat.choose (j + d) d : ℤ) * Polynomial.X ^ j)

private lemma coeff_truncBinom (N d r : ℕ) :
    (truncBinom N d).coeff r = if r ≤ N then (Nat.choose (r + d) d : ℤ) else 0 := by
  unfold truncBinom
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hr : r ≤ N
  · simp only [hr, ↓reduceIte]
    rw [Finset.sum_eq_single r]
    · simp
    · intro b _ hbr
      simp [Ne.symm hbr]
    · intro hr_mem
      exact False.elim (hr_mem (Finset.mem_range.mpr (by omega)))
  · simp only [hr, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro b hb
    have hlt : b < N + 1 := Finset.mem_range.mp hb
    simp [show r ≠ b by omega]

private lemma coeff_one_sub_X_mul_truncBinom (N d r : ℕ) (hr : r ≤ N) :
    ((1 - Polynomial.X) * truncBinom N (d + 1)).coeff r = (truncBinom N d).coeff r := by
  have hsub : (1 - Polynomial.X) * truncBinom N (d + 1) =
      truncBinom N (d + 1) - truncBinom N (d + 1) * Polynomial.X := by ring
  rw [hsub, Polynomial.coeff_sub, coeff_mul_X_ite]
  cases r with
  | zero =>
    simp [coeff_truncBinom]
  | succ r =>
    simp only [show 1 ≤ r + 1 by omega, ↓reduceIte, Nat.add_sub_cancel,
      coeff_truncBinom, hr, show r ≤ N by omega]
    have hpas : Nat.choose (r + 1 + (d + 1)) (d + 1) =
        Nat.choose (r + d + 1) d + Nat.choose (r + d + 1) (d + 1) := by
      have : r + 1 + (d + 1) = (r + d + 1) + 1 := by omega
      rw [this, Nat.choose_succ_succ]
    have e1 : r + (d + 1) = r + d + 1 := by omega
    have e2 : r + 1 + d = r + d + 1 := by omega
    rw [hpas, e1, e2]
    push_cast
    ring

private lemma coeff_one_sub_X_pow_mul_truncBinom (N d : ℕ) :
    ∀ r ≤ N, ((1 - Polynomial.X) ^ (d + 1) * truncBinom N d).coeff r =
      if r = 0 then 1 else 0 := by
  induction d with
  | zero =>
    intro r hr
    rw [pow_one]
    have hsub : (1 - Polynomial.X) * truncBinom N 0 =
        truncBinom N 0 - truncBinom N 0 * Polynomial.X := by ring
    rw [hsub, Polynomial.coeff_sub, coeff_mul_X_ite]
    cases r with
    | zero => simp [coeff_truncBinom]
    | succ r =>
      simp only [show 1 ≤ r + 1 by omega, ↓reduceIte, Nat.add_sub_cancel,
        coeff_truncBinom, hr, show r ≤ N by omega, Nat.choose_zero_right]
      simp
  | succ d ih =>
    intro r hr
    have hmul : (1 - Polynomial.X) ^ (d + 1 + 1) * truncBinom N (d + 1) =
        (1 - Polynomial.X) ^ (d + 1) * ((1 - Polynomial.X) * truncBinom N (d + 1)) := by ring
    rw [hmul, Polynomial.coeff_mul]
    have heq :
        (∑ x ∈ Finset.HasAntidiagonal.antidiagonal r,
          ((1 - (Polynomial.X : Polynomial ℤ)) ^ (d + 1)).coeff x.1 *
            ((1 - Polynomial.X) * truncBinom N (d + 1)).coeff x.2) =
        (∑ x ∈ Finset.HasAntidiagonal.antidiagonal r,
          ((1 - (Polynomial.X : Polynomial ℤ)) ^ (d + 1)).coeff x.1 * (truncBinom N d).coeff x.2) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hsum : x.1 + x.2 = r := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      have hx2 : x.2 ≤ N := by omega
      rw [coeff_one_sub_X_mul_truncBinom N d x.2 hx2]
    rw [heq, ← Polynomial.coeff_mul]
    exact ih r hr

private lemma af13_s_eq_poly_coeff (n : ℕ) (hn : 1 ≤ n) :
    af13_s n = ((1 - Polynomial.X) ^ 2 * quadPoly ^ (2 * n + 2)).coeff (3 * n + 1) := by
  have hpoly : (1 - Polynomial.X ^ 4) ^ (2 * n + 2) * truncBinom (3 * n + 1) (2 * n - 1) =
      ((1 - Polynomial.X) ^ (2 * n) * truncBinom (3 * n + 1) (2 * n - 1)) *
        ((1 - Polynomial.X) ^ 2 * quadPoly ^ (2 * n + 2)) := by
    rw [← quadPoly_mul_one_sub_X, mul_pow]
    ring
  have hcoeff := congrArg (fun p : Polynomial ℤ => p.coeff (3 * n + 1)) hpoly
  have hrhs : (((1 - Polynomial.X) ^ (2 * n) * truncBinom (3 * n + 1) (2 * n - 1)) *
      ((1 - Polynomial.X) ^ 2 * quadPoly ^ (2 * n + 2))).coeff (3 * n + 1) =
      ((1 - Polynomial.X) ^ 2 * quadPoly ^ (2 * n + 2)).coeff (3 * n + 1) := by
    rw [Polynomial.coeff_mul]
    have h2n : 2 * n = (2 * n - 1) + 1 := by omega
    rw [Finset.sum_eq_single (0, 3 * n + 1)]
    · dsimp only
      have hc0 : ((1 - Polynomial.X) ^ (2 * n) * truncBinom (3 * n + 1) (2 * n - 1)).coeff 0 = 1 := by
        rw [h2n]
        simpa using coeff_one_sub_X_pow_mul_truncBinom (3 * n + 1) (2 * n - 1) 0 (by omega)
      rw [hc0, one_mul]
    · intro x hx hne
      have hsum : x.1 + x.2 = 3 * n + 1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      have hx1 : x.1 ≠ 0 := by
        intro h0
        apply hne
        ext
        · exact h0
        · dsimp; omega
      have hcx : ((1 - Polynomial.X) ^ (2 * n) * truncBinom (3 * n + 1) (2 * n - 1)).coeff x.1 = 0 := by
        rw [h2n]
        have := coeff_one_sub_X_pow_mul_truncBinom (3 * n + 1) (2 * n - 1) x.1 (by omega)
        simpa [hx1] using this
      rw [hcx, zero_mul]
    · intro hmem
      exact False.elim (hmem (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega)))
  have hlhs : ((1 - Polynomial.X ^ 4) ^ (2 * n + 2) *
      truncBinom (3 * n + 1) (2 * n - 1)).coeff (3 * n + 1) = af13_s n := by
    have hbin : (1 - Polynomial.X ^ 4) ^ (2 * n + 2) =
        ∑ k ∈ Finset.range (2 * n + 2 + 1),
          Polynomial.C ((-1 : ℤ) ^ k * (Nat.choose (2 * n + 2) k : ℤ)) *
            Polynomial.X ^ (4 * k) := by
      have h1 : (1 - Polynomial.X ^ 4 : Polynomial ℤ) = -(Polynomial.X ^ 4) + 1 := by ring
      rw [h1, add_pow]
      apply Finset.sum_congr rfl
      intro k _
      rw [one_pow, mul_one, neg_pow, ← pow_mul]
      simp only [map_mul, map_pow, map_neg, map_one, Polynomial.C_eq_natCast]
      ring
    rw [hbin, Finset.sum_mul, Polynomial.finsetSum_coeff]
    have hterm : ∀ k : ℕ,
        (Polynomial.C ((-1 : ℤ) ^ k * (Nat.choose (2 * n + 2) k : ℤ)) *
            Polynomial.X ^ (4 * k) * truncBinom (3 * n + 1) (2 * n - 1)).coeff (3 * n + 1) =
          if 4 * k ≤ 3 * n + 1 then
            (-1 : ℤ) ^ k * (Nat.choose (2 * n + 2) k : ℤ) *
              (Nat.choose (5 * n - 4 * k) (2 * n - 1) : ℤ)
          else 0 := by
      intro k
      rw [mul_assoc, Polynomial.coeff_C_mul, mul_comm (Polynomial.X ^ (4 * k)),
          Polynomial.coeff_mul_X_pow']
      split_ifs with hk
      · rw [coeff_truncBinom]
        simp only [show 3 * n + 1 - 4 * k ≤ 3 * n + 1 by omega, ↓reduceIte]
        have heq : 3 * n + 1 - 4 * k + (2 * n - 1) = 5 * n - 4 * k := by omega
        rw [heq]
      · ring
    simp_rw [hterm]
    unfold af13_s
    have hsub :
        (∑ k ∈ Finset.range (n + 1),
          if 4 * k ≤ 3 * n + 1 then
            (-1 : ℤ) ^ k * (Nat.choose (2 * n + 2) k : ℤ) *
              (Nat.choose (5 * n - 4 * k) (2 * n - 1) : ℤ)
          else 0) =
        (∑ k ∈ Finset.range (2 * n + 2 + 1),
          if 4 * k ≤ 3 * n + 1 then
            (-1 : ℤ) ^ k * (Nat.choose (2 * n + 2) k : ℤ) *
              (Nat.choose (5 * n - 4 * k) (2 * n - 1) : ℤ)
          else 0) := by
      apply Finset.sum_subset (Finset.range_mono (by omega : n + 1 ≤ 2 * n + 2 + 1))
      intro k hk hnot
      simp only [Finset.mem_range] at hk hnot
      simp [show ¬ (4 * k ≤ 3 * n + 1) by omega]
    rw [← hsub]
    apply Finset.sum_congr rfl
    intro k _
    split_ifs with hk
    · rfl
    · have hlt : 5 * n - 4 * k < 2 * n - 1 := by omega
      rw [Nat.choose_eq_zero_of_lt hlt]
      simp
  rw [hlhs, hrhs] at hcoeff
  exact hcoeff

private lemma af13_s_eq_quadCoeff (n : ℕ) (hn : 1 ≤ n) :
    af13_s n =
      quadCoeff (2 * n + 2) (3 * n + 1) -
      2 * quadCoeff (2 * n + 2) (3 * n) +
      quadCoeff (2 * n + 2) (3 * n - 1) := by
  rw [af13_s_eq_poly_coeff n hn]
  have hmul : (1 - Polynomial.X) ^ 2 * quadPoly ^ (2 * n + 2) =
      quadPoly ^ (2 * n + 2) -
      Polynomial.C (2 : ℤ) * (quadPoly ^ (2 * n + 2) * Polynomial.X) +
      quadPoly ^ (2 * n + 2) * Polynomial.X ^ 2 := by
    simp only [map_ofNat]
    ring
  rw [hmul, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_mul_X_pow', coeff_mul_X_ite]
  simp only [show 1 ≤ 3 * n + 1 by omega, show 2 ≤ 3 * n + 1 by omega, ↓reduceIte,
    show 3 * n + 1 - 1 = 3 * n by omega, show 3 * n + 1 - 2 = 3 * n - 1 by omega]
  rfl

private lemma af13_s_succ_eq_quadCoeff (n : ℕ) (hn : 2 ≤ n) :
    af13_s (n + 1) =
      quadCoeff (2 * n + 2) (3 * n + 2) -
      2 * quadCoeff (2 * n + 2) (3 * n) +
      quadCoeff (2 * n + 2) (3 * n - 4) := by
  rw [af13_s_eq_poly_coeff (n + 1) (by omega)]
  have hpow : (1 - Polynomial.X) ^ 2 * quadPoly ^ (2 * (n + 1) + 2) =
      ((1 - Polynomial.X) * quadPoly) ^ 2 * quadPoly ^ (2 * n + 2) := by
    have : 2 * (n + 1) + 2 = (2 * n + 2) + 2 := by omega
    rw [this]
    ring
  rw [hpow, quadPoly_mul_one_sub_X]
  have hmul : (1 - Polynomial.X ^ 4) ^ 2 * quadPoly ^ (2 * n + 2) =
      quadPoly ^ (2 * n + 2) -
      Polynomial.C (2 : ℤ) * (quadPoly ^ (2 * n + 2) * Polynomial.X ^ 4) +
      quadPoly ^ (2 * n + 2) * Polynomial.X ^ 8 := by
    simp only [map_ofNat]
    ring
  rw [hmul, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_mul_X_pow', Polynomial.coeff_mul_X_pow']
  have hr : 3 * (n + 1) + 1 = 3 * n + 4 := by omega
  rw [hr]
  simp only [show 4 ≤ 3 * n + 4 by omega, show 8 ≤ 3 * n + 4 by omega, ↓reduceIte,
    show 3 * n + 4 - 4 = 3 * n by omega, show 3 * n + 4 - 8 = 3 * n - 4 by omega]
  change quadCoeff (2 * n + 2) (3 * n + 4) - 2 * quadCoeff (2 * n + 2) (3 * n) +
      quadCoeff (2 * n + 2) (3 * n - 4) = _
  have hsym : quadCoeff (2 * n + 2) (3 * n + 4) = quadCoeff (2 * n + 2) (3 * n + 2) := by
    have h := quadCoeff_symm (2 * n + 2) (3 * n + 2) (by omega)
    have e3 : 3 * (2 * n + 2) - (3 * n + 2) = 3 * n + 4 := by omega
    rw [e3] at h
    exact h
  rw [hsym]

private lemma af13_s_strict_decrease_ge_five (n : ℕ) (hn : 5 ≤ n) :
    af13_s (n + 1) < af13_s n := by
  rw [af13_s_eq_quadCoeff n (by omega), af13_s_succ_eq_quadCoeff n (by omega)]
  have hrec1 := quadCoeff_deriv_rec_add3 (2 * n + 2) (3 * n - 1)
  have hrec2 := quadCoeff_deriv_rec_add3 (2 * n + 2) (3 * n - 4)
  have e10 : 3 * n - 1 + 3 = 3 * n + 2 := by omega
  have e11 : 3 * n - 1 + 2 = 3 * n + 1 := by omega
  have e12 : 3 * n - 1 + 1 = 3 * n := by omega
  have e20 : 3 * n - 4 + 3 = 3 * n - 1 := by omega
  have e21 : 3 * n - 4 + 2 = 3 * n - 2 := by omega
  have e22 : 3 * n - 4 + 1 = 3 * n - 3 := by omega
  rw [e10, e11, e12] at hrec1
  rw [e20, e21, e22] at hrec2
  have hm1 : quadCoeff (2 * n + 2) (3 * n - 1) ≤ quadCoeff (2 * n + 2) (3 * n) :=
    quadCoeff_mono (2 * n + 2) (3 * n - 1) (3 * n) (by omega) (by omega)
  have hm2 : quadCoeff (2 * n + 2) (3 * n) ≤ quadCoeff (2 * n + 2) (3 * n + 1) :=
    quadCoeff_mono (2 * n + 2) (3 * n) (3 * n + 1) (by omega) (by omega)
  have hm3 : quadCoeff (2 * n + 2) (3 * n - 4) ≤ quadCoeff (2 * n + 2) (3 * n - 3) :=
    quadCoeff_mono (2 * n + 2) (3 * n - 4) (3 * n - 3) (by omega) (by omega)
  have hm4 : quadCoeff (2 * n + 2) (3 * n - 3) ≤ quadCoeff (2 * n + 2) (3 * n - 2) :=
    quadCoeff_mono (2 * n + 2) (3 * n - 3) (3 * n - 2) (by omega) (by omega)
  have hm5 : quadCoeff (2 * n + 2) (3 * n - 2) ≤ quadCoeff (2 * n + 2) (3 * n - 1) :=
    quadCoeff_mono (2 * n + 2) (3 * n - 2) (3 * n - 1) (by omega) (by omega)
  have hpos : 0 < quadCoeff (2 * n + 2) (3 * n - 4) :=
    quadCoeff_pos (2 * n + 2) (3 * n - 4) (by omega)
  have hcast1 : ((3 * n - 1 : ℕ) : ℤ) = 3 * (n : ℤ) - 1 := by omega
  have hcast2 : ((3 * n - 2 : ℕ) : ℤ) = 3 * (n : ℤ) - 2 := by omega
  have hcast3 : ((3 * n - 3 : ℕ) : ℤ) = 3 * (n : ℤ) - 3 := by omega
  have hcast4 : ((3 * n - 4 : ℕ) : ℤ) = 3 * (n : ℤ) - 4 := by omega
  push_cast at hrec1 hrec2
  rw [hcast1] at hrec1
  rw [hcast1, hcast2, hcast3, hcast4] at hrec2
  have hnZ : (5 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  set c2 := quadCoeff (2 * n + 2) (3 * n + 2)
  set c1 := quadCoeff (2 * n + 2) (3 * n + 1)
  set c0 := quadCoeff (2 * n + 2) (3 * n)
  set cm1 := quadCoeff (2 * n + 2) (3 * n - 1)
  set cm2 := quadCoeff (2 * n + 2) (3 * n - 2)
  set cm3 := quadCoeff (2 * n + 2) (3 * n - 3)
  set cm4 := quadCoeff (2 * n + 2) (3 * n - 4)
  have heq1 : (3 * (n : ℤ) + 2) * (c2 - c1) + (4 * (n : ℤ) + 1) * (c1 - c0) +
      (3 * (n : ℤ) - 3) * (c0 - cm1) = 10 * cm1 := by linarith
  have heq2 : (3 * (n : ℤ) - 1) * (cm1 - cm2) + (4 * (n : ℤ) - 5) * (cm2 - cm3) +
      (3 * (n : ℤ) - 12) * (cm3 - cm4) = 22 * cm4 := by linarith
  have ha1 : 0 ≤ (4 * (n : ℤ) + 1) * (c1 - c0) :=
    mul_nonneg (by linarith) (by linarith)
  have ha2 : 0 ≤ (3 * (n : ℤ) - 3) * (c0 - cm1) :=
    mul_nonneg (by linarith) (by linarith)
  have hub1 : (3 * (n : ℤ) + 2) * (c2 - c1) ≤ 10 * cm1 := by linarith
  have hb1 : (3 * (n : ℤ) - 1) * (cm1 - cm2) ≤ (4 * (n : ℤ) - 5) * (cm1 - cm2) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hb3 : (3 * (n : ℤ) - 12) * (cm3 - cm4) ≤ (4 * (n : ℤ) - 5) * (cm3 - cm4) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hlb2 : 22 * cm4 ≤ (4 * (n : ℤ) - 5) * (cm1 - cm4) := by linarith
  have hdiff_pos : 0 < cm1 - cm4 := by
    by_contra hle
    have hle : cm1 - cm4 ≤ 0 := by omega
    have hnonpos : (4 * (n : ℤ) - 5) * (cm1 - cm4) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) hle
    linarith
  have hcomb : 22 * (3 * (n : ℤ) + 2) * (c2 - c1) ≤ (40 * (n : ℤ) + 170) * (cm1 - cm4) := by
    have h1 : 22 * ((3 * (n : ℤ) + 2) * (c2 - c1)) ≤ 220 * cm1 := by linarith
    have h2 : 220 * cm4 ≤ 10 * ((4 * (n : ℤ) - 5) * (cm1 - cm4)) := by linarith
    linarith
  have hstrict : (40 * (n : ℤ) + 170) * (cm1 - cm4) < 22 * (3 * (n : ℤ) + 2) * (cm1 - cm4) :=
    mul_lt_mul_of_pos_right (by linarith) hdiff_pos
  have hmul_lt : 22 * (3 * (n : ℤ) + 2) * (c2 - c1) < 22 * (3 * (n : ℤ) + 2) * (cm1 - cm4) :=
    lt_of_le_of_lt hcomb hstrict
  have hlt : c2 - c1 < cm1 - cm4 :=
    lt_of_mul_lt_mul_left hmul_lt (by linarith)
  linarith

theorem wishpool_solution : wishpool_target_prop := by
  change af13_s 2 = 0 ∧ ∀ n : ℕ, 2 ≤ n → af13_s (n + 1) < af13_s n
  refine ⟨by decide, ?_⟩
  intro n hn
  by_cases h5 : 5 ≤ n
  · exact af13_s_strict_decrease_ge_five n h5
  · have hcases : n = 2 ∨ n = 3 ∨ n = 4 := by omega
    rcases hcases with rfl | rfl | rfl <;> decide
