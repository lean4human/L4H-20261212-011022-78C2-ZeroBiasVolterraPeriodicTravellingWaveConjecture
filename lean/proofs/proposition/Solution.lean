import Target
import PeriodicScalar

open Finset MeasureTheory intervalIntegral

private theorem cancel_cycle {V : Type} [Fintype V] (next : Equiv.Perm V) (m : V → ℝ) :
    (∑ i, m i * (m (next.symm i) - m (next i))) = 0 := by
  simp only [mul_sub, sum_sub_distrib]
  have r := Equiv.sum_comp next (fun i => m i * m (next.symm i))
  simp only [Equiv.symm_apply_apply, mul_comm (m (next _))] at r
  linarith

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn D hD prev next counter
  obtain ⟨c, P, W, hc, hp, smooth, period, simplex, nonconstant, equation⟩ := counter
  let g (i : Fin n) (t : ℝ) := (W (prev i) t - W (next i) t) / D
  have nn (i : Fin n) (t : ℝ) : 0 ≤ W i t := (simplex t).1 i
  have ub (i : Fin n) (t : ℝ) : W i t ≤ 1 := by
    rw [← (simplex t).2]
    exact single_le_sum (f := fun j => W j t) (fun j _ => nn j t) (mem_univ i)
  have gb (i : Fin n) (t : ℝ) : |g i t| ≤ 1 / D := by
    dsimp [g]
    rw [abs_div, abs_of_pos hD]
    apply div_le_div_of_nonneg_right _ hD.le
    exact abs_le.mpr ⟨by linarith [nn (prev i) t, ub (next i) t],
      by linarith [ub (prev i) t, nn (next i) t]⟩
  have eq (i : Fin n) (t : ℝ) :
      deriv (deriv (W i)) t = (c / D) * deriv (W i) t - W i t * g i t := by
    dsimp [g]
    field_simp [hD.ne']
    linarith [equation i t]
  have support (i : Fin n) : (∀ t, 0 < W i t) ∨ (∀ t, W i t = 0) :=
    PeriodicScalar.positive_or_zero (period i) hp (smooth i) (nn i) (gb i) (eq i)
  have firstInverse (i : Fin n) : prev (next i) = i := by
    apply Fin.ext
    change ((i.val + 1) % n + (n - 1)) % n = i.val
    rw [Nat.mod_add_mod, show i.val + 1 + (n - 1) = i.val + n by omega]
    simp [Nat.mod_eq_of_lt i.isLt]
  have secondInverse (i : Fin n) : next (prev i) = i := by
    apply Fin.ext
    change ((i.val + (n - 1)) % n + 1) % n = i.val
    rw [Nat.mod_add_mod, show i.val + (n - 1) + 1 = i.val + n by omega]
    simp [Nat.mod_eq_of_lt i.isLt]
  let perm : Equiv.Perm (Fin n) := ⟨next, prev, firstInverse, secondInverse⟩
  have allZero (z : ℝ) (i : Fin n) : deriv (W i) z = 0 := by
    let left := z - P / 2
    let right := left + P
    have lr : left < right := by dsimp [right]; linarith
    have inside : z ∈ Set.Icc left right := by dsimp [left, right]; constructor <;> linarith
    let m (j : Fin n) : ℝ := ∫ t in left..right, W j t
    let square (j : Fin n) (t : ℝ) := (deriv (W j) t / W j t) ^ 2
    let e (j : Fin n) : ℝ := ∫ t in left..right, square j t
    have mNonneg (j : Fin n) : 0 ≤ m j :=
      intervalIntegral.integral_nonneg lr.le (fun t _ => nn j t)
    have eNonneg (j : Fin n) : 0 ≤ e j :=
      intervalIntegral.integral_nonneg lr.le (fun t _ => sq_nonneg _)
    have balance (j : Fin n) : m j * (m (prev j) - m (next j)) = -(D * (m j * e j)) := by
      rcases support j with active | absent
      · have csub : Continuous (W (prev j) - W (next j)) :=
          (smooth (prev j)).continuous.sub (smooth (next j)).continuous
        have cG : Continuous (g j) := csub.div_const D
        have hint := PeriodicScalar.log_ratio_identity (x₀ := left) (period j) (smooth j)
          active cG (eq j)
        have intSub := intervalIntegral.integral_sub (μ := volume)
          ((smooth (prev j)).continuous.intervalIntegrable left right)
          ((smooth (next j)).continuous.intervalIntegrable left right)
        change (∫ t in left..right, W (prev j) t - W (next j) t) =
          m (prev j) - m (next j) at intSub
        have integralG : (∫ t in left..right, g j t) = (m (prev j) - m (next j)) / D := by
          change (∫ t in left..right, (W (prev j) t - W (next j) t) / D) = _
          rw [intervalIntegral.integral_div, intSub]
        change (∫ t in left..right, g j t) = -e j at hint
        rw [integralG] at hint
        have hdq := (div_eq_iff hD.ne').mp hint
        rw [hdq]
        ring
      · have empty : m j = 0 := by simp [m, absent]
        simp [empty]
    have summed := congrArg (fun f : Fin n → ℝ => ∑ j, f j) (funext balance)
    change (∑ j, m j * (m (prev j) - m (next j))) =
      ∑ j, -(D * (m j * e j)) at summed
    have skew : (∑ j, m j * (m (prev j) - m (next j))) = 0 := cancel_cycle perm m
    rw [skew, sum_neg_distrib, ← mul_sum] at summed
    have sol : (∑ j, m j * e j) = 0 := by
      have dz : D * (∑ j, m j * e j) = 0 := by linarith
      exact (mul_eq_zero.mp dz).resolve_left hD.ne'
    have individual := (sum_eq_zero_iff_of_nonneg
      (fun j _ => mul_nonneg (mNonneg j) (eNonneg j))).mp sol i (mem_univ i)
    rcases support i with active | absent
    · have mPos : 0 < m i :=
        intervalIntegral.integral_pos lr (smooth i).continuous.continuousOn
          (fun t _ => nn i t) ⟨z, inside, active z⟩
      have ei := (mul_eq_zero.mp individual).resolve_left mPos.ne'
      by_contra hder
      have sqpos : 0 < square i z := sq_pos_of_ne_zero (div_ne_zero hder (active z).ne')
      have cont : Continuous (square i) :=
        (((smooth i).continuous_deriv (by norm_num)).div (smooth i).continuous
          (fun t => (active t).ne')).pow 2
      have ePos : 0 < e i := intervalIntegral.integral_pos lr cont.continuousOn
        (fun t _ => sq_nonneg _) ⟨z, inside, sqpos⟩
      exact ePos.ne' ei
    · have zero : W i = fun _ => 0 := funext absent
      rw [zero, deriv_const]
  obtain ⟨i, z₁, z₂, conflict⟩ := nonconstant
  exact conflict (is_const_of_deriv_eq_zero ((smooth i).differentiable (by norm_num))
    (fun z => allZero z i) z₁ z₂)
