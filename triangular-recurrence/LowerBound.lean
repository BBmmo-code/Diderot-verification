import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Triangle
open Real

private lemma gain_lower (n : ℕ) (hn : 1 ≤ n) (u : ℝ) (hu : 0 < 1 + u / n) :
    Real.exp (-u) ≤ ((1 + u / (n:ℝ))^n)⁻¹ := by
  have hN : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [Real.exp_neg]
  apply inv_anti₀ (pow_pos hu n)
  calc
    _ ≤ (Real.exp (u / n))^n := by
      exact pow_le_pow_left₀ hu.le (by linarith [Real.add_one_le_exp (u / n)]) n
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; field_simp

private lemma tangent (n d : ℕ) (hd : 1 ≤ d) (hdn : d ≤ n)
    (u v : ℝ) (hp : 0 < 1 + (u - v) / n)
    (hu : (d:ℝ) * (Real.log n - Real.log d) ≤ u)
    (hv : ((d:ℝ) - 1) * (Real.log n - Real.log d) ≤ v) :
    (d:ℝ) * (Real.log (n+1 : ℝ) - Real.log d) <
      u + ((1 + (u-v)/(n:ℝ))^n)⁻¹ := by
  have hD : 0 < (d:ℝ) := by exact_mod_cast hd
  have hN : 0 < (n:ℝ) := by exact_mod_cast hd.trans hdn
  have hdn' : (d:ℝ) / n ≤ 1 := (div_le_one hN).mpr (by exact_mod_cast hdn)
  have hln : Real.log ((n:ℝ)+1) - Real.log n < 1 / (n:ℝ) := by
    rw [← Real.log_div (by positivity) hN.ne']
    have hlt := Real.log_lt_sub_one_of_pos (x:=((n:ℝ)+1)/n)
      (by positivity) (by rw [ne_eq, div_eq_iff hN.ne']; linarith)
    convert hlt using 1
    field_simp
    ring
  have hexp := mul_le_mul_of_nonneg_left
    (Real.add_one_le_exp (Real.log n - Real.log d - (u-v))) (show 0 ≤ (d:ℝ)/n by positivity)
  rw [Real.exp_sub, Real.exp_sub, Real.exp_log hN, Real.exp_log hD] at hexp
  have eq : (d:ℝ) / n * ((n:ℝ) / d / Real.exp (u-v)) = Real.exp (-(u-v)) := by
    rw [Real.exp_neg]
    field_simp
  rw [eq] at hexp
  have g := hexp.trans (gain_lower n (hd.trans hdn) _ hp)
  have a := mul_le_mul_of_nonneg_left hv (show 0 ≤ (d:ℝ)/n by positivity)
  have b := mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hdn')
  have hlast := mul_lt_mul_of_pos_left hln hD
  rw [← mul_div_assoc, mul_one] at hlast
  linarith only [a,b,g,hlast]

noncomputable def harmonicSum (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, 1 / ((i:ℝ)+1)

lemma harmonic_log (n d : ℕ) (hd : 1 ≤ d) (hdn : d ≤ n) :
    harmonicSum n - harmonicSum d ≤ Real.log n - Real.log d := by
  induction n, hdn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hN : 0 < (n:ℝ) := by exact_mod_cast hd.trans hn
    have h := Real.log_le_sub_one_of_pos (x:=(n:ℝ)/(n+1)) (by positivity)
    rw [Real.log_div hN.ne' (by positivity)] at h
    have heq : (n:ℝ)/(n+1)-1 = -(1/(n+1:ℝ)) := by field_simp; ring
    rw [heq] at h
    have hstep : harmonicSum (n+1) = harmonicSum n + 1 / ((n:ℝ)+1) :=
      Finset.sum_range_succ _ _
    rw [hstep, Nat.cast_add, Nat.cast_one]
    linarith

theorem lower_log (x : ℕ → ℕ → ℝ)
    (boundary : ∀ n : ℕ, 1 ≤ n → 0 ≤ x n 0)
    (diag : ∀ d : ℕ, 1 ≤ d → x d d = (d:ℝ))
    (step : ∀ n d : ℕ, 1 ≤ d → d ≤ n →
      x (n+1) d = x n d + ((1 + (x n d - x n (d-1)) / (n:ℝ))^n)⁻¹)
    (pos : ∀ n d : ℕ, 1 ≤ d → d ≤ n → 0 < 1 + (x n d - x n (d-1)) / (n:ℝ))
    (n d : ℕ) (hd : 1 ≤ d) (hdn : d ≤ n) :
    (d:ℝ) * (Real.log n - Real.log d) < x n d := by
  induction n generalizing d with
  | zero => omega
  | succ n ih =>
    by_cases he : d = n + 1
    · subst d
      rw [diag _ hd, sub_self, mul_zero]
      positivity
    have h : d ≤ n := by omega
    have hn := hd.trans h
    rw [step n d hd h, Nat.cast_add, Nat.cast_one]
    apply tangent n d hd h _ _ (pos n d hd h) (ih d hd h).le
    by_cases h1 : d = 1
    · subst d
      simpa using boundary n hn
    have h2 : 1 ≤ d - 1 := by omega
    have h3 : (0:ℝ) < ((d - 1 : ℕ):ℝ) := by exact_mod_cast h2
    have h4 := Real.log_le_log h3 (show ((d - 1 : ℕ):ℝ) ≤ d by exact_mod_cast Nat.sub_le d 1)
    have h5 := mul_le_mul_of_nonneg_left (sub_le_sub_left h4 (Real.log n)) h3.le
    have h6 := h5.trans (ih (d-1) h2 (by omega)).le
    rwa [Nat.cast_sub hd, Nat.cast_one] at h6

theorem harmonic_lower (x : ℕ → ℕ → ℝ)
    (boundary : ∀ n : ℕ, 1 ≤ n → 0 ≤ x n 0)
    (diag : ∀ d : ℕ, 1 ≤ d → x d d = (d:ℝ))
    (step : ∀ n d : ℕ, 1 ≤ d → d ≤ n →
      x (n+1) d = x n d + ((1 + (x n d - x n (d-1)) / (n:ℝ))^n)⁻¹)
    (pos : ∀ n d : ℕ, 1 ≤ d → d ≤ n → 0 < 1 + (x n d - x n (d-1)) / (n:ℝ))
    (n d : ℕ) (hd : 1 ≤ d) (hdn : d ≤ n) :
    (d:ℝ) * (harmonicSum n - harmonicSum d) < x n d :=
  (mul_le_mul_of_nonneg_left (harmonic_log n d hd hdn) (Nat.cast_nonneg d)).trans_lt
    (lower_log x boundary diag step pos n d hd hdn)

open Filter Topology

theorem column_limit (a : ℕ → ℝ) (d : ℕ) (hd : 1 ≤ d) (C : ℝ)
    (lo : ∀ n, d ≤ n → (d:ℝ) * (Real.log n - Real.log d) < a n)
    (hi : ∀ n, d ≤ n → a n ≤ (d:ℝ) * (C + Real.log n)) :
    Tendsto (fun n : ℕ => (a n / n) / ((d:ℝ) * Real.log n / n)) atTop (𝓝 1) := by
  have ht : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hD : (0:ℝ) < d := by exact_mod_cast hd
  have low : Tendsto (fun n : ℕ => 1 - Real.log d / Real.log n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ)) (f := (atTop : Filter ℕ))).sub
      (ht.const_div_atTop (Real.log d))
  have high : Tendsto (fun n : ℕ => 1 + C / Real.log n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ)) (f := (atTop : Filter ℕ))).add
      (ht.const_div_atTop C)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low high
  · filter_upwards [eventually_ge_atTop d, ht.eventually (eventually_gt_atTop 0)] with n hn h
    have hN : 0 < (n:ℝ) := by exact_mod_cast hd.trans hn
    have hp : 0 < Real.log n := h
    rw [div_div_div_cancel_right₀ hN.ne', le_div_iff₀ (by positivity)]
    have he : (1 - Real.log d / Real.log n) * ((d:ℝ)*Real.log n) =
        (d:ℝ) * (Real.log n - Real.log d) := by field_simp
    exact he.le.trans (lo n hn).le
  · filter_upwards [eventually_ge_atTop d, ht.eventually (eventually_gt_atTop 0)] with n hn h
    have hN : 0 < (n:ℝ) := by exact_mod_cast hd.trans hn
    have hp : 0 < Real.log n := h
    rw [div_div_div_cancel_right₀ hN.ne', div_le_iff₀ (by positivity)]
    apply (hi n hn).trans
    exact le_of_eq (by field_simp; ring)

end Triangle
