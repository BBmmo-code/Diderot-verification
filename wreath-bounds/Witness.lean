import Init

/-!
A path contains a witness of a given height once its endpoints are far enough apart.
The two subtrees record their leaves as lists, in left-to-right order.
Only the elementary properties of a natural-number-valued distance are used.
-/

namespace PolynomialWreath

def gap (L h : Nat) : Nat := 2 ^ h * L

def radius (L s : Nat) : Nat → Nat
  | 0 => 0
  | h + 1 => 2 * radius L s h + gap L (h + 1) + s

theorem radius_closed (L s h : Nat) :
    radius L s h = 2 ^ h * L * h + (2 ^ h - 1) * s := by
  have eq : radius L s h + s = 2 ^ h * L * h + 2 ^ h * s := by
    induction h with
    | zero => simp [radius]
    | succ h ih =>
      rw [radius, gap, Nat.pow_succ, Nat.mul_two, Nat.add_mul, Nat.mul_succ,
        Nat.add_mul, Nat.add_mul]
      omega
  have ep : 0 < (2 : Nat) ^ h := Nat.pow_pos (by decide)
  have mul := Nat.mul_le_mul_right s ep
  rw [Nat.one_mul] at mul
  rw [Nat.sub_mul, Nat.one_mul]
  omega

variable {X : Type} {d : X → X → Nat} {L s : Nat}

/-- A derivation records a perfect binary tree. The index `a` is its anchor.
Each internal node supplies the separation and short displacement used for counting. -/
inductive Witness (d : X → X → Nat) (L s : Nat) : Nat → X → List X → Prop where
  | leaf (a : X) : Witness d L s 0 a [a]
  | node {h : Nat} {a b : X} {xs ys : List X}
      (left : Witness d L s h a xs) (right : Witness d L s h b ys)
      (sep : ∀ x ∈ xs, ∀ y ∈ ys, gap L (h + 1) ≤ d x y)
      (near : ∃ x ∈ xs, d x b ≤ gap L (h + 1) + s)
      (bound : ∀ y ∈ xs ++ ys, d a y ≤ radius L s (h + 1)) :
      Witness d L s (h + 1) a (xs ++ ys)

theorem Witness.first {h : Nat} {a : X} {xs : List X} (w : Witness d L s h a xs) :
    ∃ rest, xs = a :: rest := by
  induction w with
  | leaf => exact ⟨[], rfl⟩
  | node _ _ _ _ _ ih _ =>
    obtain ⟨rest, rfl⟩ := ih
    exact ⟨_, rfl⟩

theorem Witness.size {h : Nat} {a : X} {xs : List X} (w : Witness d L s h a xs) :
    xs.length = 2 ^ h := by
  induction w with
  | leaf => rfl
  | node _ _ _ _ _ ih jh =>
    rw [List.length_append, ih, jh, Nat.pow_succ, Nat.mul_two]

theorem Witness.within (zero : ∀ x, d x x = 0) {h : Nat} {a : X} {xs : List X}
    (w : Witness d L s h a xs) : ∀ x ∈ xs, d a x ≤ radius L s h := by
  cases w with
  | leaf =>
    intro x hx
    obtain rfl := List.mem_singleton.mp hx
    rw [zero]
    exact Nat.zero_le _
  | node _ _ _ _ bound => exact bound

theorem Witness.distinct (zero : ∀ x, d x x = 0) (pos : 0 < L)
    {h : Nat} {a : X} {xs : List X} (w : Witness d L s h a xs) : xs.Nodup := by
  induction w with
  | leaf => simp
  | node _ _ sep _ _ ih jh =>
    refine List.nodup_append.mpr ⟨ih, jh, ?_⟩
    intro x hx y hy eq
    subst y
    have hsep := sep x hx x hy
    rw [zero] at hsep
    exact Nat.not_le_of_gt (Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) pos) hsep

/-- Last occurrence of a predicate on a nonempty finite interval. -/
private theorem lastIndex (P : Nat → Prop) [DecidablePred P] {a b : Nat} (ab : a ≤ b) (ha : P a) :
    ∃ i, a ≤ i ∧ i ≤ b ∧ P i ∧ ∀ j, i < j → j ≤ b → ¬ P j := by
  induction b with
  | zero =>
    exact ⟨a, Nat.le_refl _, ab, ha, by intros; omega⟩
  | succ b ih =>
    by_cases hb : P (b + 1)
    · exact ⟨_, ab, Nat.le_refl _, hb, by intros; omega⟩
    have h : a ≤ b := Nat.le_of_lt_succ <|
      Nat.lt_of_le_of_ne ab (fun e => hb (Eq.mp (congrArg P e) ha))
    obtain ⟨i, ai, ib, hi, tail⟩ := ih h
    refine ⟨i, ai, by omega, hi, ?_⟩
    intro j ij jb
    by_cases e : j = b + 1
    · exact e.symm ▸ hb
    · exact tail j ij (by omega)

/-- For a path on the inclusive interval `[a,b]`, the leftmost leaf is `p a`
and every leaf is a point on that interval. -/
theorem extract
    (zero : ∀ x, d x x = 0)
    (tri : ∀ x y z, d x z ≤ d x y + d y z)
    (pos : 0 < L) (p : Nat → X) (h : Nat) {a b : Nat}
    (ab : a ≤ b) (step : ∀ i, a ≤ i → i < b → d (p i) (p (i + 1)) ≤ s)
    (far : radius L s h ≤ d (p a) (p b)) :
    ∃ xs, Witness d L s h (p a) xs ∧ ∀ x ∈ xs, ∃ i, a ≤ i ∧ i ≤ b ∧ p i = x := by
  induction h generalizing a b with
  | zero =>
    refine ⟨[p a], .leaf _, ?_⟩
    intro x hx
    exact ⟨a, Nat.le_refl _, ab, (List.mem_singleton.mp hx).symm⟩
  | succ h ih =>
    rw [radius] at far
    obtain ⟨xs, left, occur⟩ := ih ab step (by omega)
    have lx := left.within zero
    -- Stop just beyond the last visit to the open gap-neighborhood of the left leaves.
    let near := fun i => ∃ x ∈ xs, d x (p i) < gap L (h + 1)
    have finish : ¬ near b := by
      rintro ⟨x, hx, small⟩
      have triangle := tri (p a) x (p b)
      have left_bound := lx x hx
      omega
    have start : near a := by
      have mem : p a ∈ xs := by
        obtain ⟨rest, hr⟩ := left.first
        rw [hr]
        exact List.mem_cons_self
      refine ⟨p a, mem, ?_⟩
      rw [zero]
      exact Nat.mul_pos (Nat.pow_pos (by decide)) pos
    obtain ⟨i, ai, ib, close, tail⟩ := lastIndex near ab start
    clear start
    have ib' : i < b := Nat.lt_of_le_of_ne ib (fun e => finish (e ▸ close))
    obtain ⟨x, hx, small⟩ := close
    -- One extra path step provides the short displacement from the chosen left leaf.
    have jump : d x (p (i + 1)) ≤ gap L (h + 1) + s := by
      have triangle := tri x (p i) (p (i + 1))
      have step_bound := step i ai ib'
      omega
    have reach : d (p a) (p (i + 1)) ≤ radius L s h + gap L (h + 1) + s := by
      have triangle := tri (p a) x (p (i + 1))
      have left_bound := lx x hx
      omega
    have far' : radius L s h ≤ d (p (i + 1)) (p b) := by
      have triangle := tri (p a) (p (i + 1)) (p b)
      omega
    -- The entire suffix remains separated, including every leaf of the right witness.
    obtain ⟨ys, right, later⟩ := ih ib' (fun j hj => step j (by omega)) far'
    refine ⟨xs ++ ys, .node left right ?_ ⟨x, hx, jump⟩ ?_, ?_⟩
    · intro u hu v hv
      obtain ⟨j, ij, jb, rfl⟩ := later v hv
      exact Nat.le_of_not_lt (fun hlt => tail j ij jb ⟨u, hu, hlt⟩)
    · intro y hy
      rw [radius]
      rcases List.mem_append.mp hy with hleft | hright
      · have left_bound := lx y hleft
        omega
      · have right_bound : d (p (i + 1)) y ≤ radius L s h := right.within zero y hright
        have triangle := tri (p a) (p (i + 1)) y
        omega
    · intro y hy
      rcases List.mem_append.mp hy with hleft | hright
      · exact occur y hleft
      · obtain ⟨j, ij, jb, eq⟩ := later y hright
        exact ⟨j, by omega, jb, eq⟩

#print axioms radius_closed
#print axioms Witness.first
#print axioms Witness.size
#print axioms Witness.distinct
#print axioms Witness.within
#print axioms extract

end PolynomialWreath

