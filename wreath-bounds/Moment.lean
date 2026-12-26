import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
One-layer negative moment, starting with the product law of the disjoint
private trials and the shared atom indicators. All weights are finite.
-/

namespace WreathMoment
open Real Finset

/-- A private success of probability at least 1/32 saves a fixed factor. -/
theorem private_factor {u : ℝ} (hu : 1/32 ≤ u) :
    (1-u)*exp 0 + u*exp (-1) ≤ exp (-(1/64)) := by
  have h : exp (-1) ≤ 1/2 := by
    rw [exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 1])
  rw [Real.exp_zero]
  linarith [Real.add_one_le_exp (-(1/64)), mul_le_mul_of_nonneg_left h
    (show 0 ≤ u by linarith)]

/-- A shared trial can spoil at most r successes. -/
theorem shared_factor (u r : ℝ) :
    (1-u)*exp (r*0) + u*exp (r*1) ≤ exp (u*(exp r-1)) := by
  simp only [mul_zero, exp_zero, mul_one]
  linarith [Real.add_one_le_exp (u*(exp r-1))]

/-- The product identity is a finite version of mutual independence with
private and shared Bernoulli probabilities p and q. The deterministic
loss estimate and the weighted shared-volume estimate are inputs. -/
theorem moment {Ω I J : Type*} [Fintype Ω] [Fintype I] [Fintype J]
    (mass : Ω → ℝ) (hpositive : ∀ a, 0 ≤ mass a)
    (privateHit : Ω → I → ℝ) (selected : Ω → J → ℝ)
    (p : I → ℝ) (q r : J → ℝ) (Y : Ω → ℝ)
    (hprivate : ∀ i, 1/32 ≤ p i ∧ p i ≤ 1)
    (hprob : ∀ j, 0 ≤ q j ∧ q j ≤ 1)
    (product_law : ∀ (f : I → ℝ → ℝ) (g : J → ℝ → ℝ),
      (∑ a, mass a * ((∏ i, f i (privateHit a i)) * ∏ j, g j (selected a j))) =
      (∏ i, ((1-p i)*f i 0 + p i*f i 1)) * ∏ j, ((1-q j)*g j 0 + q j*g j 1))
    (lost : ∀ a, (∑ i, privateHit a i) - ∑ j, r j * selected a j ≤ Y a)
    (overlap : ∑ j, q j * (exp (r j) - 1) ≤ (Fintype.card I : ℝ)/1000) :
    ∑ a, mass a * exp (-Y a) ≤ exp (-((Fintype.card I:ℝ)/70)) := by
  let f := fun (_ : I) (b : ℝ) => exp (-b)
  let g := fun (j : J) (b : ℝ) => exp (r j * b)
  have hp (i : I) : 0 ≤ (1-p i)*f i 0 + p i*f i 1 := by
    have t : 0 ≤ 1-p i := sub_nonneg.mpr (hprivate i).2
    have u : 0 ≤ p i := by linarith [(hprivate i).1]
    unfold f
    positivity
  have hq (j : J) : 0 ≤ (1-q j)*g j 0 + q j*g j 1 := by
    have t : 0 ≤ 1-q j := sub_nonneg.mpr (hprob j).2
    have u := (hprob j).1
    unfold g
    positivity
  calc
    _ ≤ ∑ a, mass a * ((∏ i, f i (privateHit a i)) * ∏ j, g j (selected a j)) := by
      apply sum_le_sum
      intro a _
      apply mul_le_mul_of_nonneg_left _ (hpositive a)
      unfold f g
      rw [← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add, sum_neg_distrib]
      apply exp_le_exp.mpr
      linarith only [lost a]
    _ = _ := product_law f g
    _ ≤ (∏ _i : I, exp (-(1/64))) * ∏ j, exp (q j * (exp (r j) - 1)) := by
      apply mul_le_mul _ _ (prod_nonneg fun j _ => hq j) (prod_nonneg fun _ _ => (exp_pos _).le)
      · apply prod_le_prod (fun i _ => hp i)
        intro i _
        simpa only [f, neg_zero] using private_factor (hprivate i).1
      · exact prod_le_prod (fun j _ => hq j) (fun j _ => shared_factor (q j) (r j))
    _ ≤ _ := by
      rw [← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add, sum_const, card_univ, nsmul_eq_mul]
      apply exp_le_exp.mpr
      linarith only [overlap, Nat.cast_nonneg (α:=ℝ) (Fintype.card I)]

end WreathMoment

#print axioms WreathMoment.moment

