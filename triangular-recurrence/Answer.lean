import LowerBound
import ColumnUpper
import ScalarUpper

/-! Two questions on the triangular recurrence, with the zeroth column
    fixed by the one-dimensional recurrence. See MSE 1412290 and 1250720. -/

namespace Triangle
open Filter Topology

theorem scaled_answer (x : ℕ → ℕ → ℝ)
    (boundary : ∀ n : ℕ, 1 ≤ n → x n 0 = 0)
    (diag : ∀ d : ℕ, 1 ≤ d → x d d = (d:ℝ))
    (step : ∀ n d : ℕ, 1 ≤ d → d ≤ n →
      x (n+1) d = x n d + ((1 + (x n d - x n (d-1)) / (n:ℝ))^n)⁻¹)
    (d : ℕ) (hd : 1 ≤ d) :
    (∀ n : ℕ, d ≤ n → (d:ℝ) * (harmonicSum n - harmonicSum d) < x n d) ∧
    Tendsto (fun n : ℕ => (x n d / n) / ((d:ℝ) * Real.log n / n)) atTop (𝓝 1) := by
  have pos : ∀ n k : ℕ, 1 ≤ k → k ≤ n → 0 < 1 + (x n k - x n (k-1)) / (n:ℝ) := by
    intro n k hk hkn
    have h := column_ordered x boundary diag step n k hk hkn
    exact add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (sub_nonneg.mpr h) (Nat.cast_nonneg n))
  constructor
  · exact fun n hn => harmonic_lower x (fun m hm => (boundary m hm).ge) diag step pos n d hd hn
  · apply column_limit (fun n => x n d) d hd 1
    · exact fun n hn => lower_log x (fun m hm => (boundary m hm).ge) diag step pos n d hd hn
    intro n hn
    apply (column_upper x boundary diag step n d hd hn).trans
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg d)
    apply scalar_upper (fun m => x m 1) _ _ _ n (hd.trans hn)
    · simpa using diag 1 le_rfl
    · intro m hm
      simpa [boundary m hm] using step m 1 le_rfl hm
    · intro m hm
      simpa [boundary m hm] using column_ordered x boundary diag step m 1 le_rfl hm

/-- With zero boundary, both conclusions follow without any auxiliary estimates. -/
theorem answer (y : ℕ → ℕ → ℝ)
    (boundary : ∀ n : ℕ, 1 ≤ n → y n 0 = 0)
    (diag : ∀ d : ℕ, 1 ≤ d → y d d = 1)
    (step : ∀ n d : ℕ, 1 ≤ d → d ≤ n →
      ((n:ℝ)+1) * y (n+1) d = (n:ℝ) * y n d + ((1 + y n d - y n (d-1))^n)⁻¹)
    (d : ℕ) (hd : 1 ≤ d) :
    (∀ n : ℕ, d ≤ n → 1 ≤ 1 + y n d - y n (d-1)) ∧
    (∀ n : ℕ, d ≤ n → (d:ℝ) * (harmonicSum n - harmonicSum d) < (n:ℝ) * y n d) ∧
    Tendsto (fun n : ℕ => y n d / ((d:ℝ) * Real.log n / n)) atTop (𝓝 1) := by
  let x := fun n d : ℕ => (n:ℝ) * y n d
  have h0 : ∀ n : ℕ, 1 ≤ n → x n 0 = 0 := by
    intro n hn
    simp [x, boundary n hn]
  have hdiag : ∀ k : ℕ, 1 ≤ k → x k k = (k:ℝ) := by
    intro k hk
    simp [x, diag k hk]
  have hstep : ∀ n k : ℕ, 1 ≤ k → k ≤ n →
      x (n+1) k = x n k + ((1 + (x n k - x n (k-1)) / (n:ℝ))^n)⁻¹ := by
    intro n k hk hkn
    have hN : 0 < (n:ℝ) := by exact_mod_cast hk.trans hkn
    dsimp [x]
    rw [Nat.cast_add, Nat.cast_one, ← mul_sub, mul_div_cancel_left₀ _ hN.ne', ← add_sub_assoc]
    exact step n k hk hkn
  constructor
  · intro n hn
    have hN : 0 < (n:ℝ) := by exact_mod_cast hd.trans hn
    have h := column_ordered x h0 hdiag hstep n d hd hn
    have h' : y n (d-1) ≤ y n d := (mul_le_mul_iff_right₀ hN).mp h
    linarith
  obtain ⟨lo, hi⟩ := scaled_answer x h0 hdiag hstep d hd
  refine ⟨lo, hi.congr' ?_⟩
  filter_upwards [eventually_ge_atTop d] with n hn
  have hN : 0 < (n:ℝ) := by exact_mod_cast hd.trans hn
  simp [x, mul_div_cancel_left₀ _ hN.ne']

/-- An explicit solution, extended by zero outside the triangle. -/
noncomputable def row : ℕ → ℕ → ℝ
  | 0 => fun _ => 0
  | n+1 => fun d =>
      if d = 0 then 0
      else if d = n+1 then 1
      else if d ≤ n then
        ((n:ℝ) * row n d + ((1 + row n d - row n (d-1))^n)⁻¹) / ((n:ℝ)+1)
      else 0

lemma row_zero (n : ℕ) (_ : 1 ≤ n) : row n 0 = 0 := by
  cases n <;> simp [row]

lemma row_diag (d : ℕ) (hd : 1 ≤ d) : row d d = 1 := by
  cases d with
  | zero => omega
  | succ d => rw [row]; simp

lemma row_step (n d : ℕ) (hd : 1 ≤ d) (hdn : d ≤ n) :
    ((n:ℝ)+1) * row (n+1) d = (n:ℝ) * row n d + ((1 + row n d - row n (d-1))^n)⁻¹ := by
  rw [row]
  dsimp only
  rw [if_neg (by omega), if_neg (by omega), if_pos hdn]
  exact mul_div_cancel₀ _ (by positivity)

/-- On the actual solution, every inverted base is at least one. -/
theorem row_base (n d : ℕ) (hd : 1 ≤ d) (hdn : d ≤ n) :
    1 ≤ 1 + row n d - row n (d-1) :=
  (answer row row_zero row_diag row_step d hd).1 n hdn

theorem row_answer (d : ℕ) (hd : 1 ≤ d) :
    (∀ n : ℕ, d ≤ n → (d:ℝ) * (harmonicSum n - harmonicSum d) < (n:ℝ) * row n d) ∧
    Tendsto (fun n : ℕ => row n d / ((d:ℝ) * Real.log n / n)) atTop (𝓝 1) :=
  (answer row row_zero row_diag row_step d hd).2

end Triangle

#print axioms Triangle.answer
#print axioms Triangle.row_base
#print axioms Triangle.row_answer

