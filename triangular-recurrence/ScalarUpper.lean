import ColumnUpper
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace Triangle

open Real Set

/-- Comparison with the stronger discrete increment bound 1 / (n + 1). -/
private noncomputable def gap (x : ℝ) : ℝ :=
  x * log (1 + (1 + log x) / x) - log (x + 1)

private noncomputable def slope (x : ℝ) : ℝ :=
  log (1 + (1 + log x) / x) - log x / (x + (1 + log x)) - 1 / (x + 1)

private lemma gap_deriv {x : ℝ} (hx : 1 ≤ x) : HasDerivAt gap (slope x) x := by
  have h : 0 < x := by linarith
  have hl := Real.log_nonneg hx
  have hp : 0 < 1 + (1 + log x) / x := by positivity
  have hd : 0 < x + (1 + log x) := by positivity
  have hid := hasDerivAt_id' x
  have hv := (((Real.hasDerivAt_log h.ne').const_add 1).div hid h.ne').const_add 1
  have hf := (hid.mul (hv.log hp.ne')).sub ((hid.add_const 1).log (by dsimp; positivity))
  convert hf using 1 <;> try rfl
  dsimp [slope]
  field_simp
  ring

private lemma slope_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ slope x := by
  have h : 0 < x := by linarith
  have hl := Real.log_nonneg hx
  have hd : 0 < x + (1 + log x) := by positivity
  have ht : 0 < (1 + log x) / x + 2 := by positivity
  have hy : 0 < 1 + log x + 2 * x := by positivity
  have hlb := Real.le_log_one_add_of_nonneg (show 0 ≤ (1 + log x) / x by positivity)
  unfold slope
  have hk : log x / (x + (1 + log x)) + 1 / (x + 1) ≤
      2 * ((1 + log x) / x) / ((1 + log x) / x + 2) := by
    field_simp
    nlinarith [mul_nonneg h.le (sq_nonneg (log x))]
  linarith

private lemma gap_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ gap x := by
  have hm : MonotoneOn gap (Ici 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (f' := slope) (convex_Ici 1)
      (fun _ ha => (gap_deriv ha).continuousAt.continuousWithinAt)
      (fun _ ha => (gap_deriv (interior_subset ha)).hasDerivWithinAt)
      (fun _ ha => slope_nonneg (interior_subset ha))
  simpa [gap] using hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx

/-- The first column for the zero-boundary triangular recurrence. -/
theorem scalar_upper (b : ℕ → ℝ) (init : b 1 = 1)
    (step : ∀ n : ℕ, 1 ≤ n → b (n+1) = b n + ((1 + b n / (n:ℝ))^n)⁻¹)
    (nonneg : ∀ n : ℕ, 1 ≤ n → 0 ≤ b n) (n : ℕ) (hn : 1 ≤ n) :
    b n ≤ 1 + Real.log n := by
  induction n, hn using Nat.le_induction with
  | base => simp [init]
  | succ n hn ih =>
    have h : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    have hp : 0 < (n:ℝ) := by linarith
    have hl := Real.log_nonneg h
    have hg := gap_nonneg h
    unfold gap at hg
    have hpow : (n:ℝ) + 1 ≤ (1 + (1 + log (n:ℝ)) / (n:ℝ))^n := by
      apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
      rw [Real.log_pow]
      linarith
    have hi := (inv_le_inv₀ (by positivity) (by positivity)).mpr hpow
    have hr := Real.one_sub_inv_le_log_of_pos (show 0 < ((n:ℝ)+1) / n by positivity)
    rw [Real.log_div (by positivity) hp.ne',
      show (((n:ℝ)+1) / n)⁻¹ = 1 - ((n:ℝ)+1)⁻¹ by field_simp; ring] at hr
    rw [step n hn, Nat.cast_add, Nat.cast_one]
    apply (add_gain_mono hn (nonneg n hn) ih).trans
    unfold gain
    linarith

end Triangle
