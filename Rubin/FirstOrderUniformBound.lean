import Rubin.FirstOrderPeriodic

/-! The length bound in the passage from periodic orbits to periodic points. -/

open scoped commutatorElement IsMulCommutative

namespace FirstOrderUniformBound

variable {G P Q A : Type*} [Group G] [Group P] [Group Q] [Group A]

/-- Every list entry is an allowed value or the inverse of one. -/
def Factors (S : Set G) (xs : List G) : Prop :=
  ∀ x ∈ xs, x ∈ S ∨ x⁻¹ ∈ S

private theorem factors_append {S : Set G} {xs ys : List G}
    (hx : Factors S xs) (hy : Factors S ys) : Factors S (xs ++ ys) := by
  intro x hh
  rcases List.mem_append.mp hh with h | h
  · exact hx x h
  · exact hy x h

private def inverseList (xs : List G) : List G := xs.reverse.map Inv.inv

private theorem inverseList_prod (xs : List G) : (inverseList xs).prod = xs.prod⁻¹ := by
  simpa only [inverseList, List.map_reverse] using (List.prod_inv_reverse xs).symm

private theorem factors_inverseList {S : Set G} {xs : List G}
    (hx : Factors S xs) : Factors S (inverseList xs) := by
  intro x hh
  simp only [inverseList, List.mem_map, List.mem_reverse] at hh
  obtain ⟨y, hy, rfl⟩ := hh
  simpa [or_comm] using hx y hy

private def conjugateList (g : G) (xs : List G) : List G :=
  xs.map (fun x => g * x * g⁻¹)

private theorem conjugateList_prod (g : G) (xs : List G) :
    (conjugateList g xs).prod = g * xs.prod * g⁻¹ := by
  induction xs with
  | nil => simp [conjugateList]
  | cons x xs ih =>
    change (g * x * g⁻¹) * (conjugateList g xs).prod = g * (x * xs.prod) * g⁻¹
    rw [ih]
    group

private theorem factors_conjugateList {S : Set G} {xs : List G}
    (hS : ∀ g x : G, x ∈ S → g * x * g⁻¹ ∈ S) (hx : Factors S xs) (g : G) :
    Factors S (conjugateList g xs) := by
  intro x hh
  change x ∈ xs.map (fun y => g * y * g⁻¹) at hh
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hh
  rcases hx y hy with h | h
  · exact Or.inl (hS g y h)
  · apply Or.inr
    have he : (g * y * g⁻¹)⁻¹ = g * y⁻¹ * g⁻¹ := by group
    rw [he]
    exact hS g y⁻¹ h

/-- Expand a commutator of products after commuting the two discrepancies. -/
private theorem commutator_with_rotations (u v a b : P) (hab : Commute a b) :
    ⁅u * a, v * b⁆ = u * (a * v * a⁻¹) * (b * u⁻¹ * b⁻¹) * v⁻¹ := by
  have hconj : a * b * a⁻¹ = b := by
    rw [hab.eq]
    group
  calc
    ⁅u * a, v * b⁆ = u * (a * v * a⁻¹) * (a * b * a⁻¹) * u⁻¹ * b⁻¹ * v⁻¹ := by
      rw [commutatorElement_def]
      group
    _ = u * (a * v * a⁻¹) * (b * u⁻¹ * b⁻¹) * v⁻¹ := by
      rw [hconj]
      group

/-- Matching each entry up to an abelian kernel takes at most `4 * J` factors
to match their commutator. The conjugators lift through the surjection `r`. -/
theorem match_commutator (r : G →* P) (π : P →* Q) (hr : Function.Surjective r)
    [IsMulCommutative π.ker] (S : Set G)
    (hS : ∀ g x : G, x ∈ S → g * x * g⁻¹ ∈ S) (s : A →* P) (J : ℕ)
    (hcover : ∀ a : A, ∃ xs : List G, xs.length ≤ J ∧ Factors S xs ∧
      π (r xs.prod) = π (s a)) (a b : A) :
    ∃ xs : List G, xs.length ≤ 4 * J ∧ Factors S xs ∧ r xs.prod = s ⁅a, b⁆ := by
  obtain ⟨xs, hxs, Fx, hex⟩ := hcover a
  obtain ⟨ys, hys, Fy, hey⟩ := hcover b
  let dx := (r xs.prod)⁻¹ * s a
  let dy := (r ys.prod)⁻¹ * s b
  have hdx : dx ∈ π.ker := by
    change π ((r xs.prod)⁻¹ * s a) = 1
    simp [hex]
  have hdy : dy ∈ π.ker := by
    change π ((r ys.prod)⁻¹ * s b) = 1
    simp [hey]
  have hc : Commute dx dy :=
    (Commute.all (⟨dx, hdx⟩ : π.ker) (⟨dy, hdy⟩ : π.ker)).map π.ker.subtype
  have hsa : s a = r xs.prod * dx := by dsimp [dx]; group
  have hsb : s b = r ys.prod * dy := by dsimp [dy]; group
  obtain ⟨gx, hgx⟩ := hr dx
  obtain ⟨gy, hgy⟩ := hr dy
  refine ⟨xs ++ conjugateList gx ys ++ conjugateList gy (inverseList xs) ++ inverseList ys,
    ?_, ?_, ?_⟩
  · simp only [List.length_append, conjugateList, inverseList, List.length_map,
      List.length_reverse]
    omega
  · exact factors_append (factors_append (factors_append Fx
      (factors_conjugateList hS Fy gx))
      (factors_conjugateList hS (factors_inverseList Fx) gy)) (factors_inverseList Fy)
  · rw [map_commutatorElement, hsa, hsb,
      commutator_with_rotations (r xs.prod) (r ys.prod) dx dy hc]
    simp only [List.prod_append, conjugateList_prod, inverseList_prod, map_mul, map_inv, hgx, hgy,
      mul_assoc]

/-- Evaluate a list of pairs as an ordered product of commutators. -/
def commutatorProduct (cs : List (A × A)) : A :=
  (cs.map (fun c => ⁅c.1, c.2⁆)).prod

/-- A finite perfect group admits a commutator length bound depending only on
the group itself. -/
theorem finite_perfect_commutator_bound (A : Type*) [Group A] [Finite A] [Group.IsPerfect A] :
    ∃ k : ℕ, ∀ a : A, ∃ cs : List (A × A), cs.length ≤ k ∧ commutatorProduct cs = a := by
  have hlist : ∀ xs : List A, Factors (commutatorSet A) xs →
      ∃ cs : List (A × A), commutatorProduct cs = xs.prod := by
    intro xs
    induction xs with
    | nil => exact fun _ => ⟨[], rfl⟩
    | cons x xs ih =>
      intro hx
      have hx' : x ∈ commutatorSet A := by
        rcases hx x (by simp) with h | h
        · exact h
        · obtain ⟨u, v, huv⟩ := mem_commutatorSet_iff.mp h
          refine mem_commutatorSet_iff.mpr ⟨v, u, ?_⟩
          simpa using congrArg Inv.inv huv
      obtain ⟨u, v, huv⟩ := mem_commutatorSet_iff.mp hx'
      obtain ⟨cs, hcs⟩ := ih (fun y hy => hx y (List.mem_cons_of_mem _ hy))
      refine ⟨(u, v) :: cs, ?_⟩
      change ⁅u, v⁆ * commutatorProduct cs = x * xs.prod
      rw [huv, hcs]
  have hproduct (a : A) : ∃ cs : List (A × A), commutatorProduct cs = a := by
    have ha : a ∈ Subgroup.closure (commutatorSet A) := by
      rw [← commutator_eq_closure, Group.IsPerfect.commutator_eq_top]
      exact Subgroup.mem_top a
    obtain ⟨xs, hx, hp⟩ := FirstOrderPeriodic.exists_list_of_mem_closure _ ha
    obtain ⟨cs, hcs⟩ := hlist xs hx
    exact ⟨cs, hcs.trans hp⟩
  classical
  letI : Fintype A := Fintype.ofFinite A
  choose cs hc using hproduct
  refine ⟨Finset.univ.sup (fun a : A => (cs a).length), fun a => ⟨cs a, ?_, hc a⟩⟩
  exact Finset.le_sup (f := fun a : A => (cs a).length) (Finset.mem_univ a)

private theorem match_commutator_product (r : G →* P) (π : P →* Q)
    (hr : Function.Surjective r) [IsMulCommutative π.ker] (S : Set G)
    (hS : ∀ g x : G, x ∈ S → g * x * g⁻¹ ∈ S) (s : A →* P) (J : ℕ)
    (hcover : ∀ a : A, ∃ xs : List G, xs.length ≤ J ∧ Factors S xs ∧
      π (r xs.prod) = π (s a)) (cs : List (A × A)) :
    ∃ xs : List G, xs.length ≤ 4 * J * cs.length ∧ Factors S xs ∧
      r xs.prod = s (commutatorProduct cs) := by
  induction cs with
  | nil => exact ⟨[], by simp, by simp [Factors], by simp [commutatorProduct]⟩
  | cons c cs ih =>
    obtain ⟨xs, hxs, Fx, hex⟩ := match_commutator r π hr S hS s J hcover c.1 c.2
    obtain ⟨ys, hys, Fy, hey⟩ := ih
    refine ⟨xs ++ ys, ?_, factors_append Fx Fy, ?_⟩
    · simp only [List.length_append, List.length_cons, Nat.mul_succ]
      omega
    · simp only [commutatorProduct, List.map_cons, List.prod_cons, List.prod_append,
        map_mul] at hey ⊢
      rw [hex, hey]

/-- A bound of `J` on quotient-level word values or inverses upgrades to
`4 * J * k` on the periodic image, if the section group has commutator
length at most `k`. The bound is independent of the periodic image. -/
theorem uniform_word_cutoff {ι : Type*} (r : G →* P) (π : P →* Q)
    (hr : Function.Surjective r) [IsMulCommutative π.ker]
    (W : Set (FreeGroup ι)) (s : A →* P) (J k : ℕ)
    (hcover : ∀ a : A, ∃ xs : List G, xs.length ≤ J ∧
      Factors (FirstOrderPeriodic.wordValues W) xs ∧ π (r xs.prod) = π (s a))
    (hcomm : ∀ a : A, ∃ cs : List (A × A), cs.length ≤ k ∧ commutatorProduct cs = a) :
    ∀ a : A, ∃ xs : List G, xs.length ≤ 4 * J * k ∧
      Factors (FirstOrderPeriodic.wordValues W) xs ∧ r xs.prod = s a := by
  intro a
  obtain ⟨cs, hcs, rfl⟩ := hcomm a
  have hS (g x : G) (hx : x ∈ FirstOrderPeriodic.wordValues W) :
      g * x * g⁻¹ ∈ FirstOrderPeriodic.wordValues W :=
    FirstOrderPeriodic.conjugate_word_value W hx g
  obtain ⟨xs, hxs, Fx, hex⟩ := match_commutator_product r π hr _ hS s J hcover cs
  exact ⟨xs, hxs.trans (Nat.mul_le_mul_left (4 * J) hcs), Fx, hex⟩

end FirstOrderUniformBound
