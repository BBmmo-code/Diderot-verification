import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
From the one-layer exponential moment to a common palette.
A finite distribution and a finite family of labelled witnesses are inputs.
The proof chooses successive layers by averaging.
-/

open Finset Real

namespace WreathPalette

private lemma average_choice {Ω : Type*} [Fintype Ω]
    (p f : Ω → ℝ) (mass : ∑ a, p a = 1) (pos : ∀ a, 0 ≤ p a)
    (bound : ℝ) (avg : ∑ a, p a * f a ≤ bound) : ∃ a, f a ≤ bound := by
  by_contra! hn
  have h : ∃ a, 0 < p a := by
    by_contra! no
    have he : (∑ a, p a) ≤ 0 := sum_nonpos (fun a _ => no a)
    linarith
  obtain ⟨b, hb⟩ := h
  have hlt : ∑ a, p a * bound < ∑ a, p a * f a := by
    apply sum_lt_sum
    · exact fun a _ => mul_le_mul_of_nonneg_left (hn a).le (pos a)
    exact ⟨b, mem_univ b, mul_lt_mul_of_pos_left (hn b) hb⟩
  rw [← sum_mul, mass, one_mul] at hlt
  exact (not_lt.mpr avg) hlt

private theorem shrink {Ω W : Type*} [Fintype Ω] [Fintype W]
    (p : Ω → ℝ) (mass : ∑ a, p a = 1) (pos : ∀ a, 0 ≤ p a)
    (Y : W → Ω → ℝ) (r : ℝ)
    (moment : ∀ w, ∑ a, p a * exp (-Y w a) ≤ exp (-r)) (q : ℕ) :
    ∃ layers : Fin q → Ω,
      (∑ w, exp (-(∑ i, Y w (layers i)))) ≤ (Fintype.card W : ℝ) * exp (-(q:ℝ) * r) := by
  induction q with
  | zero =>
    use Fin.elim0
    simp
  | succ q ih =>
    obtain ⟨t, ht⟩ := ih
    let E (w : W) := exp (-(∑ i, Y w (t i)))
    have he : ∑ w, E w ≤ (Fintype.card W : ℝ) * exp (-(q:ℝ) * r) := ht
    let f (a : Ω) := ∑ w, E w * exp (-Y w a)
    have hf : ∑ a, p a * f a ≤ (∑ w, E w) * exp (-r) := by
      simp only [f, mul_sum]
      rw [sum_comm, sum_mul]
      apply sum_le_sum
      intro w _
      simp_rw [mul_left_comm (p _) (E w)]
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (moment w) (exp_pos _).le
    obtain ⟨a, ha⟩ := average_choice p f mass pos _ hf
    refine ⟨Fin.cons a t, ?_⟩
    calc
      _ = f a := by
        apply sum_congr rfl
        intro w _
        simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, E]
        rw [neg_add, exp_add, mul_comm]
      _ ≤ _ := ha
      _ ≤ _ := mul_le_mul_of_nonneg_right he (exp_pos _).le
      _ = _ := by rw [mul_assoc, ← exp_add, Nat.cast_succ]; congr 2; ring

/-- Assume the one-layer bound for every m-leaf witness. The selected q layers
give every witness a leaf with more than q/200 hits. The Bool records membership. -/
theorem palette {Ω W V : Type*} [Fintype Ω] [Fintype W]
    (m q : ℕ) (hm : 0 < m) (A : ℝ) (hq : 120 * A < q)
    (count : (Fintype.card W : ℝ) ≤ exp (m * A))
    (p : Ω → ℝ) (mass : ∑ a, p a = 1) (pos : ∀ a, 0 ≤ p a)
    (leaf : W → Fin m → V) (hit : Ω → V → Bool)
    (moment : ∀ w, ∑ a, p a * exp (-(∑ i, if hit a (leaf w i) then (1:ℝ) else 0))
          ≤ exp (-((m:ℝ) / 70))) :
    ∃ t : Fin q → Ω, ∀ w, ∃ i : Fin m,
       (q:ℝ)/200 < ∑ j, if hit (t j) (leaf w i) then (1:ℝ) else 0 := by
  let Y (w : W) (a : Ω) : ℝ := ∑ i, if hit a (leaf w i) then (1:ℝ) else 0
  obtain ⟨t, ht⟩ := shrink p mass pos Y ((m:ℝ)/70) moment q
  refine ⟨t, ?_⟩
  intro w
  by_contra! hn
  have hy : ∑ j, Y w (t j) ≤ (m:ℝ) * (q/200:ℝ) := by
    unfold Y
    rw [sum_comm]
    simpa using sum_le_sum (s := (univ : Finset (Fin m))) (fun i _ => hn i)
  have hM : (0:ℝ) < m := by exact_mod_cast hm
  have hcoef : A - (q:ℝ)/70 < -(q/200:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) q]
  have hsmall : (m:ℝ) * A + -(q:ℝ) * (m/70) < -(∑ j, Y w (t j)) := by
    linarith [mul_lt_mul_of_pos_left hcoef hM]
  have hlo : exp (-(∑ j, Y w (t j))) ≤
      ∑ v, exp (-(∑ j, Y v (t j))) :=
    single_le_sum (f := fun v => exp (-(∑ j, Y v (t j))))
      (fun v _ => (exp_pos _).le) (mem_univ w)
  have bad := (hlo.trans ht).trans (mul_le_mul_of_nonneg_right count (exp_pos _).le)
  rw [← exp_add] at bad
  exact (not_lt.mpr bad) (exp_lt_exp.mpr hsmall)

end WreathPalette

#print axioms WreathPalette.palette

