import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Triangle

noncomputable def gain (n : ℕ) (s : ℝ) : ℝ := ((1 + s / (n : ℝ)) ^ n)⁻¹

private lemma gain_bounds (n : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ gain n s ∧ gain n s ≤ 1 := by
  unfold gain
  exact ⟨by positivity, inv_le_one_of_one_le₀ (one_le_pow₀ (by simp; positivity))⟩

-- Bernoulli's inequality applied to the ratio of the two bases.
lemma add_gain_mono {n : ℕ} (hn : 1 ≤ n) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) : s + gain n s ≤ t + gain n t := by
  have ht := hs.trans hst
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let w := (1 + s / (n : ℝ)) / (1 + t / (n : ℝ))
  have hw : 0 ≤ w := by unfold w; positivity
  have hgap : s - t ≤ (n : ℝ) * (w - 1) := by
    unfold w
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr hst) ht]
  have hpow : 1 + (s - t) ≤ w ^ n := by
    have h := one_add_mul_le_pow (show -2 ≤ w - 1 by linarith) n
    rw [show 1 + (w - 1) = w by ring] at h
    exact le_trans (add_le_add_right hgap 1) h
  have heq : w ^ n * gain n s = gain n t := by
    unfold w gain
    rw [div_pow]
    field_simp
  obtain ⟨h0, h1⟩ := gain_bounds n hs
  have h := mul_le_mul_of_nonneg_right hpow h0
  rw [heq] at h
  nlinarith [mul_nonneg (sub_nonneg.mpr hst) (sub_nonneg.mpr h1)]

variable (x : ℕ → ℕ → ℝ)
  (boundary : ∀ n : ℕ, 1 ≤ n → x n 0 = 0)
  (diag : ∀ d : ℕ, 1 ≤ d → x d d = (d : ℝ))
  (step : ∀ n d : ℕ, 1 ≤ d → d ≤ n →
    x (n+1) d = x n d + ((1 + (x n d - x n (d-1)) / (n : ℝ))^n)⁻¹)

include boundary diag step

private lemma column_differences (n : ℕ) (hn : 1 ≤ n) :
    1 ≤ x n 1 ∧ ∀ d : ℕ, 1 ≤ d → d ≤ n →
      0 ≤ x n d - x n (d-1) ∧ x n d - x n (d-1) ≤ x n 1 := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h : x 1 1 = 1 := by simpa using diag 1 le_rfl
    refine ⟨h.ge, ?_⟩
    intro d hd hdn
    obtain rfl : d = 1 := le_antisymm hdn hd
    simp [boundary 1 le_rfl, h]
  | succ n hn ih =>
    obtain ⟨hb, hr⟩ := ih
    have hs (d : ℕ) (hd : 1 ≤ d) (hdn : d ≤ n) :
        x (n+1) d = x n d + gain n (x n d - x n (d-1)) := step n d hd hdn
    have hb' : x (n+1) 1 = x n 1 + gain n (x n 1) := by
      rw [hs 1 le_rfl hn]
      simp [boundary n hn]
    have h1 : 1 ≤ x (n+1) 1 := by
      rw [hb']
      exact hb.trans (le_add_of_nonneg_right (gain_bounds n (by linarith : 0 ≤ x n 1)).1)
    refine ⟨h1, ?_⟩
    intro d hd hdn
    by_cases hfirst : d = 1
    · subst d
      rw [show 1 - 1 = (0 : ℕ) by decide, boundary (n+1) (by omega), sub_zero]
      exact ⟨by linarith, le_rfl⟩
    by_cases hlast : d = n + 1
    · subst d
      have hbound := gain_bounds n (hr n hn le_rfl).1
      rw [diag (n+1) (by omega), Nat.add_sub_cancel, hs n hn le_rfl,
        Nat.cast_add, Nat.cast_one]
      constructor <;> linarith [diag n hn]
    have hdn' : d ≤ n := by omega
    obtain ⟨h0, hu⟩ := hr d hd hdn'
    obtain ⟨hp0, hp1⟩ := gain_bounds n (hr (d-1) (by omega) (by omega)).1
    have hlow := add_gain_mono hn le_rfl h0
    have hhigh := add_gain_mono hn h0 hu
    have hz : gain n 0 = 1 := by simp [gain]
    rw [hs d hd hdn', hs (d-1) (by omega) (by omega), hb']
    constructor <;> linarith

theorem column_ordered (n d : ℕ) (hd : 1 ≤ d) (hdn : d ≤ n) :
    x n (d-1) ≤ x n d :=
  sub_nonneg.mp ((column_differences x boundary diag step n (hd.trans hdn)).2 d hd hdn).1

theorem column_upper (n d : ℕ) (hd : 1 ≤ d) (hdn : d ≤ n) :
    x n d ≤ (d : ℝ) * x n 1 := by
  have hr := (column_differences x boundary diag step n (hd.trans hdn)).2
  induction d, hd using Nat.le_induction with
  | base => simp
  | succ d hd ih =>
    have h := (hr (d+1) (by omega) hdn).2
    rw [Nat.add_sub_cancel] at h
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    linarith [ih (by omega)]

end Triangle
