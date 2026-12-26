import Init

/-!
Two-coloring the rooted tree of finite words by depth bands.
The distance bound is expressed by deleting both suffixes back to a common prefix.
-/

namespace PolynomialWreath

variable {α : Type} {s : Nat}

/-- The two words are at tree distance at most `s`. -/
def treeStep (s : Nat) (u v : List α) : Prop :=
  ∃ w a b : List α, u = w ++ a ∧ v = w ++ b ∧ a.length + b.length ≤ s

def bandColor (s : Nat) (u : List α) : Fin 2 :=
  ⟨u.length / s % 2, Nat.mod_lt _ (by decide)⟩

-- The ancestor one band below the lower edge, clamped at the root.
private def ancestor (s : Nat) (u : List α) : List α :=
  u.take (u.length / s * s - s)

private theorem sameAncestor (hs : 0 < s) {u v : List α} (step : treeStep s u v)
    (color : bandColor s u = bandColor s v) : ancestor s u = ancestor s v := by
  obtain ⟨w, a, b, rfl, rfl, dist⟩ := step
  simp only [bandColor, Fin.mk.injEq, List.length_append] at color
  simp only [ancestor, List.length_append]
  have up := Nat.div_le_div_right (c := s)
    (show w.length + a.length ≤ w.length + b.length + s by omega)
  have down := Nat.div_le_div_right (c := s)
    (show w.length + b.length ≤ w.length + a.length + s by omega)
  rw [Nat.add_div_right _ hs] at up down
  have band : (w.length + a.length) / s = (w.length + b.length) / s := by omega
  have depth : (w.length + a.length) / s * s - s ≤ w.length := by
    have := Nat.div_mul_le_self (w.length + a.length) s
    omega
  rw [← band, List.take_append_of_le_length depth, List.take_append_of_le_length depth]

/-- Any two vertices of a monochromatic finite `s`-path are within distance `4s`. -/
theorem treeBands (hs : 0 < s) (p : Nat → List α) {n : Nat}
    (step : ∀ i, i < n → treeStep s (p i) (p (i + 1)))
    (mono : ∀ i, i < n → bandColor s (p i) = bandColor s (p (i + 1)))
    {i j : Nat} (hi : i ≤ n) (hj : j ≤ n) :
    treeStep (4 * s) (p i) (p j) := by
  have fixed (k : Nat) (hk : k ≤ n) : ancestor s (p 0) = ancestor s (p k) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      exact (ih (by omega)).trans (sameAncestor hs (step k hk) (mono k hk))
  let tail (u : List α) := u.drop (u.length / s * s - s)
  have split (k : Nat) (hk : k ≤ n) : p k = ancestor s (p 0) ++ tail (p k) := by
    rw [fixed k hk]
    exact (List.take_append_drop _ _).symm
  have short (u : List α) : (tail u).length ≤ 2 * s := by
    unfold tail
    rw [List.length_drop]
    have : u.length < u.length / s * s + s := Nat.lt_div_mul_add hs
    omega
  refine ⟨_, _, _, split i hi, split j hj, ?_⟩
  have tails := Nat.add_le_add (short (p i)) (short (p j))
  omega

#print axioms treeBands

end PolynomialWreath

