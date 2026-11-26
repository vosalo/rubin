import Std

/-!
The periodic-window stabilization argument for the ambient extension step of
Brix–Bruce (arXiv:2611.30772v1, §7.4).

`P n` is the set of points of least period at most `n` in the application.
The theorem takes the quantitative matching of windows by short periodic points
as a hypothesis. The matching itself uses closing paths in a presentation graph.
-/

namespace Rubin.PeriodicWindow

universe u v w

/-- The observation `f` is determined on `P` by a window of radius `r`. -/
def HasRadius {X : Type u} {B : Type v} (window : Nat → X → X → Prop)
    (P : X → Prop) (f : X → B) (r : Nat) : Prop :=
  ∀ ⦃x y : X⦄, P x → P y → window r x y → f x = f y

/-- Enlarging the period bound by one preserves the old radius if windows of
the new radius can be realized in the old set. The radii themselves need no
monotonicity or minimality hypothesis. -/
theorem hasRadius_succ_of_matching
    {X : Type u} {B : Type v} {window : Nat → X → X → Prop}
    {P : Nat → X → Prop} {f : X → B} {n R s : Nat}
    (equiv : ∀ r, Equivalence (window r))
    (shrink : ∀ ⦃r t : Nat⦄ ⦃x y : X⦄, r ≤ t → window t x y → window r x y)
    (nested : ∀ ⦃i j : Nat⦄ ⦃x : X⦄, i ≤ j → P i x → P j x)
    (oldRadius : HasRadius window (P n) f R)
    (nextRadius : HasRadius window (P (n + 1)) f s)
    (matching : ∀ x, P (n + 1) x → ∃ p, P n p ∧ window s x p) :
    HasRadius window (P (n + 1)) f R := by
  intro x y hx hy hxy
  by_cases hRs : R ≤ s
  · obtain ⟨p, hp, hxp⟩ := matching x hx
    obtain ⟨q, hq, hyq⟩ := matching y hy
    have hpq : window R p q :=
      (equiv R).trans ((equiv R).symm (shrink hRs hxp))
        ((equiv R).trans hxy (shrink hRs hyq))
    calc
      f x = f p := nextRadius hx (nested (Nat.le_succ n) hp) hxp
      _ = f q := oldRadius hp hq hpq
      _ = f y := (nextRadius hy (nested (Nat.le_succ n) hq) hyq).symm
  · have hsR : s ≤ R := by omega
    exact nextRadius hx hy (shrink hsR hxy)

/-- An eventual matching bound gives a single radius on the union of the
period-bounded sets. -/
theorem hasRadius_on_exhaustion_of_eventual_matching
    {X : Type u} {B : Type v} {window : Nat → X → X → Prop}
    {P : Nat → X → Prop} {f : X → B} (r : Nat → Nat) (N : Nat)
    (equiv : ∀ t, Equivalence (window t))
    (shrink : ∀ ⦃s t : Nat⦄ ⦃x y : X⦄, s ≤ t → window t x y → window s x y)
    (nested : ∀ ⦃i j : Nat⦄ ⦃x : X⦄, i ≤ j → P i x → P j x)
    (radius : ∀ n, HasRadius window (P n) f (r n))
    (matching : ∀ n, N ≤ n → ∀ x, P (n + 1) x →
      ∃ p, P n p ∧ window (r (n + 1)) x p) :
    HasRadius window (fun x => ∃ n, P n x) f (r N) := by
  have uniform : ∀ k, HasRadius window (P (N + k)) f (r N) := by
    intro k
    induction k with
    | zero => exact radius N
    | succ k ih =>
      exact hasRadius_succ_of_matching equiv shrink nested ih
        (radius (N + k + 1)) (matching (N + k) (by omega))
  intro x y hx hy hxy
  obtain ⟨i, hxi⟩ := hx
  obtain ⟨j, hyj⟩ := hy
  exact uniform (i + j) (nested (by omega) hxi) (nested (by omega) hyj) hxy

/-- A window of radius `r` in a space whose points have integer coordinates.
Using a coordinate map allows the point type to be a subtype of a full shift. -/
def IntWindow {X : Type u} {A : Type w} (coord : X → Int → A)
    (r : Nat) (x y : X) : Prop :=
  ∀ i : Int, -(r : Int) ≤ i → i ≤ (r : Int) → coord x i = coord y i

theorem intWindow_equivalence {X : Type u} {A : Type w}
    (coord : X → Int → A) (r : Nat) : Equivalence (IntWindow coord r) := by
  constructor
  · intro x i hleft hright
    rfl
  · intro x y h i hleft hright
    exact (h i hleft hright).symm
  · intro x y z hxy hyz i hleft hright
    exact (hxy i hleft hright).trans (hyz i hleft hright)

theorem intWindow_shrink {X : Type u} {A : Type w} {coord : X → Int → A}
    {r s : Nat} {x y : X} (hrs : r ≤ s) (h : IntWindow coord s x y) :
    IntWindow coord r x y := by
  intro i hleft hright
  exact h i (by omega) (by omega)

/-- If a radius-`s` word can be closed to a point of period at most
`2*s+1+C`, an eventual bound by `n` at the next radius gives a uniform radius
on all periodic points. In particular, the comparison uses no least radii. -/
theorem hasRadius_on_exhaustion_of_bounded_closing
    {X : Type u} {A : Type w} {B : Type v} {coord : X → Int → A}
    {P : Nat → X → Prop} {f : X → B} (r : Nat → Nat) (N C : Nat)
    (nested : ∀ ⦃i j : Nat⦄ ⦃x : X⦄, i ≤ j → P i x → P j x)
    (radius : ∀ n, HasRadius (IntWindow coord) (P n) f (r n))
    (closing : ∀ x s, ∃ p, P (2 * s + 1 + C) p ∧ IntWindow coord s x p)
    (budget : ∀ n, N ≤ n → 2 * r (n + 1) + 1 + C ≤ n) :
    HasRadius (IntWindow coord) (fun x => ∃ n, P n x) f (r N) := by
  apply hasRadius_on_exhaustion_of_eventual_matching r N
    (intWindow_equivalence coord) (fun ⦃_ _ _ _⦄ hrs h => intWindow_shrink hrs h)
    nested radius
  intro n hn x _
  obtain ⟨p, hp, hw⟩ := closing x (r (n + 1))
  exact ⟨p, nested (budget n hn) hp, hw⟩

end Rubin.PeriodicWindow
