import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.Order.Basic

/-!
A six-family, 4-disjoint uniformly bounded cover of the integer 6-grid.
The separation convention is that of Definition 1.1 in arXiv:1008.3868v1.
This is a standalone statement, independent of the proposed MO 85090 file.
-/
namespace SixCover

abbrev Point (n : ℕ) := Fin n → ℤ

def l1 {n : ℕ} (x y : Point n) : ℕ :=
  ∑ i, (x i - y i).natAbs

/-- A cover by d+1 families. The same bound D works for every set in every
family. Separation is required between distinct sets of the same family. -/
def DimLE (n sep d : ℕ) : Prop :=
  ∃ (F : Fin (d+1) → Set (Set (Point n))) (D : ℕ),
    (∀ x, ∃ c, ∃ A ∈ F c, x ∈ A) ∧
    (∀ c, ∀ A ∈ F c, ∀ x ∈ A, ∀ y ∈ A, l1 x y ≤ D) ∧
    (∀ c, ∀ A ∈ F c, ∀ B ∈ F c, A ≠ B →
      ∀ x ∈ A, ∀ y ∈ B, sep ≤ l1 x y)

/-- Move the last three systems of walls by 5, so that all six tests below
can use the same formula for the walls. -/
def coord (x : Point 6) : Point 6 :=
  let u := x 0 + x 1 + x 2
  let v := x 3 + x 4 + x 5
  ![u+v-2*x 0, u+v-2*x 1, u+v-2*x 2,
    -u+v-2*x 3-5, -u+v-2*x 4-5, -u+v-2*x 5-5]

def near (a : ℤ) (c : Fin 6) : Prop :=
  ∃ k : ℤ, (a - 10 * (c.val : ℤ) - 60*k).natAbs ≤ 1

theorem near_unique {a : ℤ} {c d : Fin 6} (hc : near a c) (hd : near a d) : c = d := by
  obtain ⟨k, hk⟩ := hc
  obtain ⟨m, hm⟩ := hd
  apply Fin.ext
  omega

private theorem triple (a b c : ℤ)
    (ha : a.natAbs ≤ 1) (hb : b.natAbs ≤ 1) (hc : c.natAbs ≤ 1)
    (hab : a % 2 = b % 2) (hbc : b % 2 = c % 2) :
    (a % 2 = 0 ∧ a+b+c = 0) ∨
    (a % 2 = 1 ∧ -3 ≤ a+b+c ∧ a+b+c ≤ 3 ∧ (a+b+c) % 2 = 1) := by
  by_cases h : a % 2 = 0
  · left
    omega
  · right
    omega

private theorem impossible (a b c d e f : ℤ)
    (ha : a.natAbs ≤ 1) (hb : b.natAbs ≤ 1) (hc : c.natAbs ≤ 1)
    (hd : d.natAbs ≤ 1) (he : e.natAbs ≤ 1) (hf : f.natAbs ≤ 1)
    (hdvd : (2*(a+b+c) - (d+e+f)) % 5 = 0)
    (hp : a % 2 = b % 2 ∧ b % 2 = c % 2 ∧ d % 2 = e % 2 ∧ e % 2 = f % 2 ∧
          a % 2 ≠ d % 2) : False := by
  obtain ⟨hab, hbc, hde, hef, hne⟩ := hp
  have hx := triple a b c ha hb hc hab hbc
  have hy := triple d e f hd he hf hde hef
  clear ha hb hc hd he hf hab hbc hde hef
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> omega

theorem uncovered_axis (x : Point 6) : ¬ (∀ i, ∃ c, near (coord x i) c) := by
  intro h
  have wall (i : Fin 6) : ∃ k : ℤ, (coord x i - 10*k).natAbs ≤ 1 := by
    obtain ⟨c, k, hk⟩ := h i
    exact ⟨(c.val : ℤ) + 6*k, by omega⟩
  obtain ⟨a, ha⟩ := wall 0
  obtain ⟨b, hb⟩ := wall 1
  obtain ⟨c, hc⟩ := wall 2
  obtain ⟨d, hd⟩ := wall 3
  obtain ⟨e, he⟩ := wall 4
  obtain ⟨f, hf⟩ := wall 5
  apply impossible _ _ _ _ _ _ ha hb hc hd he hf
  · dsimp [coord]
    omega
  · dsimp [coord]
    omega

theorem available (x : Point 6) : ∃ c, ∀ i, ¬near (coord x i) c := by
  by_contra! h
  choose f hf using h
  have hi : Function.Injective f := by
    intro c d eq
    exact near_unique (hf c) (eq.symm ▸ hf d : near (coord x (f c)) d)
  apply uncovered_axis x
  intro i
  obtain ⟨c, rfl⟩ := Finite.surjective_of_injective hi i
  exact ⟨c, hf c⟩

def band (c : Fin 6) (a : ℤ) : ℤ := (a - 10*(c.val : ℤ)) / 60

theorem interior {c : Fin 6} {a : ℤ} (h : ¬near a c) :
    2 ≤ a - 10*(c.val : ℤ) - 60*band c a ∧
    a - 10*(c.val : ℤ) - 60*band c a ≤ 58 := by
  have hl : ¬ (a - 10*(c.val : ℤ) - 60*band c a).natAbs ≤ 1 :=
    fun ht => h ⟨_, ht⟩
  have hr : ¬ (a - 10*(c.val : ℤ) - 60*(band c a+1)).natAbs ≤ 1 :=
    fun ht => h ⟨_, ht⟩
  unfold band at *
  omega

theorem l1_six (x y : Point 6) :
    l1 x y = (x 0 - y 0).natAbs + ((x 1 - y 1).natAbs + ((x 2 - y 2).natAbs +
      ((x 3 - y 3).natAbs + ((x 4 - y 4).natAbs + (x 5 - y 5).natAbs)))) := by
  simp only [l1, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  rfl

theorem step (x y : Point 6) (i : Fin 6) :
    (coord x i - coord y i).natAbs ≤ l1 x y := by
  rw [l1_six]
  fin_cases i <;> dsimp [coord] <;> omega

private theorem inverse_estimate (p q a b c d e f : ℤ)
    (ha : a.natAbs ≤ 56) (hb : b.natAbs ≤ 56) (hc : c.natAbs ≤ 56)
    (hd : d.natAbs ≤ 56) (he : e.natAbs ≤ 56) (hf : f.natAbs ≤ 56)
    (eq : 10 * (p-q) = -3*a + 2*b + 2*c + d + e + f) :
    (p-q).natAbs ≤ 56 := by
  have bounds (z : ℤ) (hz : z.natAbs ≤ 56) : -56 ≤ z ∧ z ≤ 56 := by omega
  have ba := bounds _ ha
  have bb := bounds _ hb
  have bc := bounds _ hc
  have bd := bounds _ hd
  have be := bounds _ he
  have bf := bounds _ hf
  clear ha hb hc hd he hf
  omega

/-- Each row of the inverse linear map has absolute row sum 1. -/
theorem diameter (x y : Point 6)
    (h : ∀ i, (coord x i - coord y i).natAbs ≤ 56) : l1 x y ≤ 336 := by
  have h' (i : Fin 6) : (coord y i - coord x i).natAbs ≤ 56 := by
    have := h i
    omega
  have h0 := inverse_estimate (x 0) (y 0) _ _ _ _ _ _
    (h 0) (h 1) (h 2) (h' 3) (h' 4) (h' 5) (by dsimp [coord]; omega)
  have h1 := inverse_estimate (x 1) (y 1) _ _ _ _ _ _
    (h 1) (h 0) (h 2) (h' 3) (h' 4) (h' 5) (by dsimp [coord]; omega)
  have h2 := inverse_estimate (x 2) (y 2) _ _ _ _ _ _
    (h 2) (h 0) (h 1) (h' 3) (h' 4) (h' 5) (by dsimp [coord]; omega)
  have h3 := inverse_estimate (x 3) (y 3) _ _ _ _ _ _
    (h 3) (h 4) (h 5) (h 0) (h 1) (h 2) (by dsimp [coord]; omega)
  have h4 := inverse_estimate (x 4) (y 4) _ _ _ _ _ _
    (h 4) (h 3) (h 5) (h 0) (h 1) (h 2) (by dsimp [coord]; omega)
  have h5 := inverse_estimate (x 5) (y 5) _ _ _ _ _ _
    (h 5) (h 3) (h 4) (h 0) (h 1) (h 2) (by dsimp [coord]; omega)
  rw [l1_six]
  omega

/-- A point can belong to several colors. The definition of cover allows this. -/
def cell (c : Fin 6) (b : Point 6) : Set (Point 6) :=
  {x | ∀ i, ¬near (coord x i) c ∧ band c (coord x i) = b i}

def family (c : Fin 6) : Set (Set (Point 6)) :=
  {A | A.Nonempty ∧ ∃ b, A = cell c b}

theorem covers (x : Point 6) : ∃ c, ∃ A ∈ family c, x ∈ A := by
  obtain ⟨c, hc⟩ := available x
  let b : Point 6 := fun i => band c (coord x i)
  have hx : x ∈ cell c b := fun i => ⟨hc i, rfl⟩
  exact ⟨c, cell c b, ⟨⟨x, hx⟩, b, rfl⟩, hx⟩

theorem bounded (c : Fin 6) (A : Set (Point 6)) (ha : A ∈ family c)
    (x : Point 6) (hx : x ∈ A) (y : Point 6) (hy : y ∈ A) : l1 x y ≤ 336 := by
  obtain ⟨_, b, rfl⟩ := ha
  apply diameter
  intro i
  obtain ⟨sx, bx⟩ := hx i
  obtain ⟨sy, by'⟩ := hy i
  have tx := interior sx
  have ty := interior sy
  omega

theorem separated (c : Fin 6) (A : Set (Point 6)) (ha : A ∈ family c)
    (B : Set (Point 6)) (hb : B ∈ family c) (hne : A ≠ B)
    (x : Point 6) (hx : x ∈ A) (y : Point 6) (hy : y ∈ B) : 4 ≤ l1 x y := by
  obtain ⟨_, a, rfl⟩ := ha
  obtain ⟨_, b, rfl⟩ := hb
  by_contra! h
  apply hne
  apply congrArg (cell c)
  funext i
  obtain ⟨sx, bx⟩ := hx i
  obtain ⟨sy, by'⟩ := hy i
  have tx := interior sx
  have ty := interior sy
  have ts := step x y i
  omega

theorem six_cover : DimLE 6 4 5 :=
  ⟨family, 336, covers, bounded, separated⟩

/-- Equality to n would in particular rule out all covers with fewer families. -/
def DimEq (n sep d : ℕ) : Prop :=
  DimLE n sep d ∧ ∀ k : ℕ, DimLE n sep k → d ≤ k

theorem counterexample : 6 < 2^(4-1 : ℕ) ∧ ¬DimEq 6 4 6 := by
  refine ⟨by decide, fun h => ?_⟩
  exact (by decide : ¬ (6 : ℕ) ≤ 5) (h.2 5 six_cover)

/-- Even the positive-integer restriction of the original Lemma 3.7 is false. -/
theorem lemma37_false :
    ¬ (∀ (n s : ℕ), 0 < n → 0 < s → n < 2^(s-1) → DimEq n s n) := by
  intro h
  exact counterexample.2 (h 6 4 (by decide) (by decide) counterexample.1)

#print axioms six_cover
#print axioms lemma37_false

end SixCover
