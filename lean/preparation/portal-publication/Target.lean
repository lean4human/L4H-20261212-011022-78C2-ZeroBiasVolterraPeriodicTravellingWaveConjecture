import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (hn : 3 ≤ n) (D : ℝ), 0 < D →
    let prev : Fin n → Fin n := fun i =>
      ⟨(i.val + (n - 1)) % n, Nat.mod_lt _ (by omega)⟩
    let next : Fin n → Fin n := fun i =>
      ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩
    ¬ ∃ (c P : ℝ) (W : Fin n → ℝ → ℝ),
      c ≠ 0 ∧ 0 < P ∧
      (∀ i, ContDiff ℝ 2 (W i)) ∧
      (∀ i z, W i (z + P) = W i z) ∧
      (∀ z, (∀ i, 0 ≤ W i z) ∧ Finset.sum Finset.univ (fun i => W i z) = 1) ∧
      (∃ (i : Fin n) (z₁ z₂ : ℝ), W i z₁ ≠ W i z₂) ∧
      (∀ i z, D * deriv (deriv (W i)) z =
        c * deriv (W i) z - W i z * (W (prev i) z - W (next i) z))
