import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Group.Int

/-! Integer path and finite lamp aggregation lemmas for a fixed forbidden block. -/

namespace Folding

/-- The forbidden residues are a, a+1, ..., a+2s-1 modulo M. -/
def Allowed (s M a x : ℤ) : Prop := 2 * s ≤ (x - a) % M

/-- A translate of the integers in [0,M) has distinct residues. -/
theorem mod_injective {b M x y : ℤ} (hx : b ≤ x ∧ x < b + M)
    (hy : b ≤ y ∧ y < b + M) (he : x % M = y % M) : x = y := by
  have h : (x - b) % M = (y - b) % M := by
    rw [Int.sub_emod, he, ← Int.sub_emod]
  rw [Int.emod_eq_of_lt (by omega) (by omega),
      Int.emod_eq_of_lt (by omega) (by omega)] at h
  omega

/-- A step from a fixed allowed interval stays there if its endpoint is allowed. -/
theorem allowed_step {s M a b x y : ℤ} (hs : 0 < s) (hM : 2 * s < M)
    (hb : b % M = a % M) (hx : b + 2 * s ≤ x ∧ x < b + M)
    (hstep : |y - x| ≤ s) (hy : Allowed s M a y) :
    b + 2 * s ≤ y ∧ y < b + M := by
  have hdist := abs_le.mp hstep
  unfold Allowed at hy
  have hr := Int.emod_lt_of_pos (y - a) (by omega : 0 < M)
  have he : y % M = (b + (y - a) % M) % M := by
    rw [Int.add_emod b, hb, Int.emod_emod, ← Int.add_emod]
    rw [show a + (y - a) = y by omega]
  have : y = b + (y - a) % M :=
    mod_injective (b := b + s) (by constructor <;> omega) (by constructor <;> omega) he
  constructor <;> omega

/-- Every finite allowed s-path lies in one interval of M-2s consecutive integers.
The translate b is determined by the initial point. -/
theorem allowed_path {s M a : ℤ} (hs : 0 < s) (hM : 2 * s < M)
    (p : ℕ → ℤ) (n : ℕ) (ha : ∀ i ≤ n, Allowed s M a (p i))
    (hstep : ∀ i < n, |p (i + 1) - p i| ≤ s) :
    let b := p 0 - (p 0 - a) % M
    b % M = a % M ∧ ∀ i ≤ n, b + 2 * s ≤ p i ∧ p i < b + M := by
  let b := p 0 - (p 0 - a) % M
  have hb : b % M = a % M := by
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    rw [show b - a = p 0 - a - (p 0 - a) % M by unfold b; omega,
        Int.sub_emod, Int.emod_emod, sub_self, Int.zero_emod]
  refine ⟨hb, ?_⟩
  intro i hi
  induction i with
  | zero =>
    have h₀ := ha 0 (Nat.zero_le n)
    unfold Allowed at h₀
    have hr := Int.emod_lt_of_pos (p 0 - a) (by omega : 0 < M)
    constructor <;> omega
  | succ i ih =>
    exact allowed_step hs hM hb (ih (by omega)) (hstep i hi) (ha _ hi)

/-- Enlarging the allowed interval by s at both ends leaves exactly M positions. -/
theorem expanded_injective {s M b x y u v : ℤ}
    (hx : b + 2 * s ≤ x ∧ x < b + M) (hy : b + 2 * s ≤ y ∧ y < b + M)
    (hu : |u - x| ≤ s) (hv : |v - y| ≤ s) (he : u % M = v % M) : u = v := by
  have hdu := abs_le.mp hu
  have hdv := abs_le.mp hv
  exact mod_injective (b := b + s) (by constructor <;> omega) (by constructor <;> omega) he

section Positions

variable {ι κ : Type*}

/-- Keep the cursor and reduce the selected lamp coordinates modulo M. -/
def foldPosition (J : Set ι) (M : ℤ) (u : κ × (ι → ℤ)) : κ × (J → ℤ) :=
  (u.1, fun i ↦ u.2 i % M)

/-- Lamps outside J are fixed, and those in J lie within s of a common path vertex. -/
def nearPath (J : Set ι) (s : ℤ) (p : ℕ → ι → ℤ) (n : ℕ) (u : ι → ℤ) : Prop :=
  (∀ i ∉ J, u i = p 0 i) ∧ ∃ k ≤ n, ∀ i ∈ J, |u i - p k i| ≤ s

theorem foldPosition_injective {s M a : ℤ} (hs : 0 < s) (hM : 2 * s < M)
    {J : Set ι} {p : ℕ → ι → ℤ} {n : ℕ}
    (ha : ∀ i ∈ J, ∀ k ≤ n, Allowed s M a (p k i))
    (hstep : ∀ i ∈ J, ∀ k < n, |p (k + 1) i - p k i| ≤ s)
    {u v : κ × (ι → ℤ)} (hu : nearPath J s p n u.2) (hv : nearPath J s p n v.2)
    (he : foldPosition J M u = foldPosition J M v) : u = v := by
  obtain ⟨hu₀, k, hk, hku⟩ := hu
  obtain ⟨hv₀, l, hl, hlv⟩ := hv
  refine Prod.ext (congrArg (@Prod.fst κ (J → ℤ)) he) ?_
  funext i
  by_cases hi : i ∈ J
  · have h := (allowed_path hs hM (fun t ↦ p t i) n (ha i hi) (hstep i hi)).2
    exact expanded_injective (h k hk) (h l hl) (hku i hi) (hlv i hi)
      (congrFun (congrArg Prod.snd he) ⟨i, hi⟩)
  · exact (hu₀ i hi).trans (hv₀ i hi).symm

end Positions

section Aggregation

variable {α β : Type*} [DecidableEq β]

/-- Sum the lamps at all sites that project to the same index. -/
def aggregate (T : Finset α) (π : α → β) (f : α → ℤ) (j : β) : ℤ :=
  ∑ i ∈ T with π i = j, f i

/-- Even before a forbidden block is chosen, aggregation cannot increase distance. -/
theorem aggregate_l1_le (T : Finset α) (π : α → β) (f g : α → ℤ)
    (B : Finset β) (hB : ∀ i ∈ T, π i ∈ B) :
    ∑ j ∈ B, |aggregate T π f j - aggregate T π g j| ≤ ∑ i ∈ T, |f i - g i| := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := π) hB (fun i ↦ |f i - g i|)]
  refine Finset.sum_le_sum ?_
  intro j _
  unfold aggregate
  rw [← Finset.sum_sub_distrib]
  exact Finset.abs_sum_le_sum_abs _ _

/-- Collisions involving unchanged lamps do not affect the ℓ¹ norm of the difference. -/
theorem aggregate_l1 (T : Finset α) (π : α → β) (f g : α → ℤ)
    (B : Finset β) (hB : ∀ i ∈ T, π i ∈ B)
    (hinj : ∀ x ∈ T, ∀ y ∈ T, f x ≠ g x → f y ≠ g y → π x = π y → x = y) :
    ∑ j ∈ B, |aggregate T π f j - aggregate T π g j| = ∑ i ∈ T, |f i - g i| := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := π) hB (fun i ↦ |f i - g i|)]
  refine Finset.sum_congr rfl ?_
  intro j _
  unfold aggregate
  rw [← Finset.sum_sub_distrib]
  let S := T.filter (fun i ↦ π i = j)
  by_cases h : ∃ x ∈ S, f x ≠ g x
  · obtain ⟨x, hx, hne⟩ := h
    have hz (y : α) (hy : y ∈ S) (hyx : y ≠ x) : f y - g y = 0 := by
      obtain ⟨hxt, hxj⟩ := Finset.mem_filter.mp hx
      obtain ⟨hyt, hyj⟩ := Finset.mem_filter.mp hy
      apply sub_eq_zero.mpr
      by_contra hny
      exact hyx (hinj y hyt x hxt hny hne (hyj.trans hxj.symm))
    rw [Finset.sum_eq_single x hz (fun hnx ↦ (hnx hx).elim),
        Finset.sum_eq_single x (fun y hy hyx ↦ by rw [hz y hy hyx, abs_zero])
          (fun hnx ↦ (hnx hx).elim)]
  · have hz (i : α) (hi : i ∈ S) : f i - g i = 0 := by
      apply sub_eq_zero.mpr
      by_contra hne
      exact h ⟨i, hi, hne⟩
    rw [Finset.sum_eq_zero hz, abs_zero,
        Finset.sum_eq_zero (fun i hi ↦ by rw [hz i hi, abs_zero])]

end Aggregation

/-- The outer lamp difference has the same ℓ¹ norm after folding whenever all
changed sites satisfy the path bounds. Unchanged sites have no such restriction. -/
theorem folded_l1 {ι κ : Type*} {s M a : ℤ} (hs : 0 < s) (hM : 2 * s < M)
    {J : Set ι} {p : ℕ → ι → ℤ} {n : ℕ}
    (ha : ∀ i ∈ J, ∀ k ≤ n, Allowed s M a (p k i))
    (hstep : ∀ i ∈ J, ∀ k < n, |p (k + 1) i - p k i| ≤ s)
    [DecidableEq (κ × (J → ℤ))]
    (T : Finset (κ × (ι → ℤ))) (f g : κ × (ι → ℤ) → ℤ)
    (hsupp : ∀ u ∈ T, f u ≠ g u → nearPath J s p n u.2) :
    let π := foldPosition (κ := κ) J M
    ∑ j ∈ T.image π, |aggregate T π f j - aggregate T π g j| = ∑ u ∈ T, |f u - g u| := by
  apply aggregate_l1 _ _ _ _ _ (fun _ hu ↦ Finset.mem_image_of_mem _ hu)
  intro u hu v hv hfu hfv
  exact foldPosition_injective hs hM ha hstep (hsupp u hu hfu) (hsupp v hv hfv)

#print axioms mod_injective
#print axioms allowed_step
#print axioms allowed_path
#print axioms expanded_injective
#print axioms foldPosition_injective
#print axioms aggregate_l1_le
#print axioms aggregate_l1
#print axioms folded_l1

end Folding
