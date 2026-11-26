import Rubin.PeriodicWindow

/-! The two finite-orbit steps of Brix–Bruce, Lemma 5.2. These lemmas do
not use the comparison of language growth with periodic-orbit growth or
the Boyle–Krieger criterion for the sign-preserving case. -/

namespace BrixBruceFlipCounting

open Rubin.PeriodicWindow

universe u v

variable {X : Type u} {A : Type v}

/-- A reversal preserving an orbit of odd period fixes a point of that
orbit. The choice `i = a * (m + 1)` solves `2 * i ≡ a` modulo `2*m+1`. -/
theorem exists_fixed_on_odd_orbit (shift : Int → X → X) (flip : X → X)
    (shift_add : ∀ i j x, shift (i + j) x = shift i (shift j x))
    (reverse : ∀ i x, flip (shift i x) = shift (-i) (flip x))
    (x : X) (m : Nat) (a : Int) (preserved : flip x = shift a x)
    (period : ∀ j, shift (j * (2 * (m : Int) + 1)) x = x) :
    ∃ i : Int, flip (shift i x) = shift i x := by
  let i := a * ((m : Int) + 1)
  have hi : i = a * (m : Int) + a := by
    simp [i, Int.mul_add]
  have hm : (-a) * (2 * (m : Int) + 1) = -(2 * (a * (m : Int))) + -a := by
    rw [Int.mul_add, Int.mul_one, Int.neg_mul, ← Int.mul_assoc, Int.mul_comm a 2,
      Int.mul_assoc]
  have hsum : -i + a = i + (-a) * (2 * (m : Int) + 1) := by omega
  refine ⟨i, ?_⟩
  rw [reverse, preserved, ← shift_add, hsum, shift_add, period]

/-- On the common fixed points of a reversal and an odd shift power, the
window `[-r,m+r]` determines the whole point. The radius hypothesis is
only about the zero coordinate of the reversing map. -/
theorem fixed_odds_eq_of_half_window (coord : X → Int → A)
    (coords_injective : Function.Injective coord)
    (shift : Int → X → X) (flip : X → X)
    (shift_coord : ∀ t x i, coord (shift t x) i = coord x (t + i))
    (reverse : ∀ t x, flip (shift t x) = shift (-t) (flip x))
    (m r : Nat)
    (radius : HasRadius (IntWindow coord) (fun _ => True) (fun x => coord (flip x) 0) r)
    (x y : X) (fixedX : flip x = x) (fixedY : flip y = y)
    (periodX : ∀ i j, coord x (i + j * (2 * (m : Int) + 1)) = coord x i)
    (periodY : ∀ i j, coord y (i + j * (2 * (m : Int) + 1)) = coord y i)
    (window : ∀ i : Int, -(r : Int) ≤ i → i ≤ (m : Int) + (r : Int) →
      coord x i = coord y i) :
    x = y := by
  have middle : ∀ i : Int, -(m : Int) ≤ i → i ≤ (m : Int) → coord x i = coord y i := by
    intro i hlo hhi
    by_cases hi : 0 ≤ i
    · exact window i (by omega) (by omega)
    · have hw : IntWindow coord r (shift (-i) x) (shift (-i) y) := by
        intro j hjlo hjhi
        rw [shift_coord, shift_coord]
        exact window (-i + j) (by omega) (by omega)
      have hz := radius trivial trivial hw
      change coord (flip (shift (-i) x)) 0 = coord (flip (shift (-i) y)) 0 at hz
      rw [reverse, reverse, fixedX, fixedY, shift_coord, shift_coord] at hz
      simpa using hz
  apply coords_injective
  funext i
  let p : Int := 2 * (m : Int) + 1
  have hp : 0 < p := by omega
  let j := (i + (m : Int)) % p - (m : Int)
  have hmod₀ := Int.emod_nonneg (i + (m : Int)) (by omega : p ≠ 0)
  have hmod₁ := Int.emod_lt_of_pos (i + (m : Int)) hp
  have hjlo : -(m : Int) ≤ j := by omega
  have hjhi : j ≤ (m : Int) := by omega
  have hdivision := Int.emod_add_ediv_mul (i + (m : Int)) p
  have hi : i = j + (i + (m : Int)) / p * p := by omega
  calc
    coord x i = coord x j := by
      calc
        coord x i = coord x (j + (i + (m : Int)) / p * p) := congrArg (coord x) hi
        _ = coord x j := periodX _ _
    _ = coord y j := middle j hjlo hjhi
    _ = coord y i := by
      calc
        coord y j = coord y (j + (i + (m : Int)) / p * p) := (periodY _ _).symm
        _ = coord y i := congrArg (coord y) hi.symm

end BrixBruceFlipCounting

#print axioms BrixBruceFlipCounting.exists_fixed_on_odd_orbit
#print axioms BrixBruceFlipCounting.fixed_odds_eq_of_half_window
