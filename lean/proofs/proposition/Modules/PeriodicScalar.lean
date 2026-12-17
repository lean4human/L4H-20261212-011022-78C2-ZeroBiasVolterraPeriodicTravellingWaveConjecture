import Mathlib

open MeasureTheory intervalIntegral

namespace PeriodicScalar

theorem diff_deriv {f : ℝ → ℝ} (smooth : ContDiff ℝ 2 f) :
    Differentiable ℝ (deriv f) := by
  have step : ContDiff ℝ (1 + 1) f := smooth
  exact ((contDiff_succ_iff_deriv.mp step).2.2).differentiable (by norm_num)

theorem positive_or_zero {f g : ℝ → ℝ} {p a B : ℝ}
    (period : Function.Periodic f p) (hp : 0 < p)
    (smooth : ContDiff ℝ 2 f) (nonneg : ∀ x, 0 ≤ f x)
    (gBound : ∀ x, |g x| ≤ B)
    (equation : ∀ x, deriv (deriv f) x = a * deriv f x - f x * g x) :
    (∀ x, 0 < f x) ∨ (∀ x, f x = 0) := by
  by_cases hz : ∃ x, f x = 0
  · obtain ⟨x₀, hx₀⟩ := hz
    right
    have minPoint : IsMinOn f Set.univ x₀ := isMinOn_iff.mpr (fun x _ => hx₀ ▸ nonneg x)
    have dv₀ := (minPoint.isLocalMin Filter.univ_mem).deriv_eq_zero
    let E (x : ℝ) : ℝ := f x ^ 2 + deriv f x ^ 2
    let K := 1 + B + 2 * |a|
    let F (x : ℝ) : ℝ := E x * Real.exp (-K * x)
    have derivE (x : ℝ) :
        HasDerivAt E (2 * (1 - g x) * (f x * deriv f x) + 2 * a * deriv f x ^ 2) x := by
      have df := (smooth.differentiable (by norm_num) x).hasDerivAt
      have dd := (diff_deriv smooth x).hasDerivAt
      convert (df.pow 2).add (dd.pow 2) using 1
      rw [equation x]
      push_cast
      ring
    have growth (x : ℝ) :
        2 * (1 - g x) * (f x * deriv f x) + 2 * a * deriv f x ^ 2 ≤ K * E x := by
      have coeff : |1 - g x| ≤ 1 + B := by
        calc
          _ ≤ |(1 : ℝ)| + |g x| := abs_sub _ _
          _ ≤ 1 + B := by simpa using add_le_add_left (gBound x) 1
      have prodBound : 2 * |f x * deriv f x| ≤ E x := by
        rw [abs_mul]
        dsimp [E]
        nlinarith [sq_nonneg (|f x| - |deriv f x|), sq_abs (f x), sq_abs (deriv f x)]
      have cross : 2 * (1 - g x) * (f x * deriv f x) ≤ (1 + B) * E x := by
        calc
          _ = 2 * ((1 - g x) * (f x * deriv f x)) := by ring
          _ ≤ 2 * |(1 - g x) * (f x * deriv f x)| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)
          _ = |1 - g x| * (2 * |f x * deriv f x|) := by rw [abs_mul]; ring
          _ ≤ (1 + B) * E x := mul_le_mul coeff prodBound (by positivity)
            (le_trans (abs_nonneg _) coeff)
      have squareTerm : 2 * a * deriv f x ^ 2 ≤ (2 * |a|) * E x := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)
        · dsimp [E]
          linarith [sq_nonneg (f x)]
        · positivity
        · positivity
      dsimp [K]
      linarith [add_mul (1 + B) (2 * |a|) (E x)]
    let D (x : ℝ) := (2 * (1 - g x) * (f x * deriv f x) + 2 * a * deriv f x ^ 2 - K * E x) *
      Real.exp (-K * x)
    have dF (x : ℝ) : HasDerivAt F (D x) x := by
      have h := (derivE x).mul (((hasDerivAt_id x).const_mul (-K)).exp)
      change HasDerivAt F (_ * Real.exp (-K * x) + E x * (Real.exp (-K * x) * (-K * 1))) x at h
      convert h using 1
      dsimp [D]
      ring
    have decreases : Antitone F := by
      apply antitone_of_deriv_nonpos (fun x => (dF x).differentiableAt)
      intro x
      rw [(dF x).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (growth x)) (Real.exp_pos _).le
    have fzero : ∀ y, x₀ ≤ y → f y = 0 := by
      intro y hy
      have above := decreases hy
      have atZero : F x₀ = 0 := by simp [F, E, hx₀, dv₀]
      rw [atZero] at above
      change E y * Real.exp (-K * y) ≤ 0 at above
      have he := nonpos_of_mul_nonpos_left above (Real.exp_pos _)
      dsimp [E] at he
      nlinarith [sq_nonneg (f y), sq_nonneg (deriv f y)]
    intro y
    obtain ⟨m, hm⟩ := exists_nat_gt ((x₀ - y) / p)
    have hy : x₀ ≤ y + (m : ℝ) * p := by
      have := (div_lt_iff₀ hp).1 hm
      linarith
    have shift : f (y + (m : ℝ) * p) = f y := by
      simpa only [nsmul_eq_mul] using (period.nsmul m) y
    rw [← shift]
    exact fzero _ hy
  · left
    intro x
    exact lt_of_le_of_ne (nonneg x) (Ne.symm fun he => hz ⟨x, he⟩)

theorem log_ratio_identity {f g : ℝ → ℝ} {p a x₀ : ℝ}
    (period : Function.Periodic f p) (smooth : ContDiff ℝ 2 f)
    (pos : ∀ x, 0 < f x) (g_cont : Continuous g)
    (equation : ∀ x, deriv (deriv f) x = a * deriv f x - f x * g x) :
    (∫ x in x₀..(x₀ + p), g x) = -(∫ x in x₀..(x₀ + p), (deriv f x / f x) ^ 2) := by
  let v (x : ℝ) : ℝ := deriv f x / f x
  have v_cont : Continuous v :=
    (smooth.continuous_deriv (by norm_num)).div smooth.continuous (fun x => (pos x).ne')
  have d (x : ℝ) := (smooth.differentiable (by norm_num) x).hasDerivAt
  have log_deriv (x : ℝ) : HasDerivAt (fun t => Real.log (f t)) (v x) x :=
    (d x).log (pos x).ne'
  have log_int : (∫ x in x₀..(x₀ + p), v x) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => log_deriv x)
      (v_cont.intervalIntegrable _ _), period x₀, sub_self]
  have derivPer (x : ℝ) : deriv f (x + p) = deriv f x := by
    rw [← deriv_comp_add_const]
    congr 1
    funext t
    exact period t
  have vperiod : v (x₀ + p) = v x₀ := by dsimp [v]; rw [derivPer, period x₀]
  have hv (x : ℝ) : HasDerivAt v (a * v x - g x - v x ^ 2) x := by
    have dh := ((diff_deriv smooth x).hasDerivAt).div (d x) (pos x).ne'
    convert dh using 1
    dsimp [v]
    rw [equation x]
    field_simp [(pos x).ne']
  have acont : Continuous (fun x => a * v x) := continuous_const.mul v_cont
  have sqcont : Continuous (fun x => v x ^ 2) := v_cont.pow 2
  have integralD := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := x₀) (b := x₀ + p) (fun x _ => hv x)
    (((acont.sub g_cont).sub sqcont).intervalIntegrable _ _)
  have split₁ := intervalIntegral.integral_sub (μ := volume)
    ((acont.sub g_cont).intervalIntegrable x₀ (x₀ + p))
    (sqcont.intervalIntegrable x₀ (x₀ + p))
  change (∫ y in x₀..(x₀ + p), a * v y - g y - v y ^ 2) =
    (∫ y in x₀..(x₀ + p), a * v y - g y) - (∫ y in x₀..(x₀ + p), v y ^ 2) at split₁
  have split₂ := intervalIntegral.integral_sub (μ := volume)
    (acont.intervalIntegrable x₀ (x₀ + p)) (g_cont.intervalIntegrable x₀ (x₀ + p))
  change (∫ y in x₀..(x₀ + p), a * v y - g y) =
    (∫ y in x₀..(x₀ + p), a * v y) - (∫ y in x₀..(x₀ + p), g y) at split₂
  rw [vperiod, sub_self, split₁, split₂, intervalIntegral.integral_const_mul, log_int] at integralD
  change (∫ x in x₀..(x₀ + p), g x) = -(∫ x in x₀..(x₀ + p), v x ^ 2)
  linarith

end PeriodicScalar
