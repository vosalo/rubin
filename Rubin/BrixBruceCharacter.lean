import Std

/-! The character calculation in Brix–Bruce, §7.5. The spaces here are the
sets of points with nondense orbit. Marked uniqueness supplies the pointwise
defect identity, and faithfulness of the shift makes the exponent unique. -/

namespace BrixBruceCharacter

universe u v w

variable {G : Type u} {X : Type v} {Y : Type w}

/-- Compare the defect at `g * k` with the defects at `k` and at `g`, in
that order. No corrected homomorphism is used to prove the character law. -/
theorem exponent_add [Mul G] (actX : G → X → X) (actY : G → Y → Y)
    (shift : Int → Y → Y) (h : X → Y) (c : G → Int)
    (surjH : Function.Surjective h) (surjX : ∀ g, Function.Surjective (actX g))
    (mulX : ∀ g k x, actX (g * k) x = actX g (actX k x))
    (mulY : ∀ g k y, actY (g * k) y = actY g (actY k y))
    (shiftAdd : ∀ i j y, shift i (shift j y) = shift (i + j) y)
    (central : ∀ g j y, actY g (shift j y) = shift j (actY g y))
    (faith : ∀ i j, (∀ y, shift i y = shift j y) → i = j)
    (defect : ∀ g x, actY g (h x) = shift (c g) (h (actX g x))) :
    ∀ g k, c (g * k) = c g + c k := by
  intro g k
  apply faith
  intro y
  obtain ⟨z, rfl⟩ := surjH y
  obtain ⟨x, rfl⟩ := surjX (g * k) z
  calc
    shift (c (g * k)) (h (actX (g * k) x)) = actY (g * k) (h x) := (defect _ _).symm
    _ = actY g (actY k (h x)) := mulY _ _ _
    _ = actY g (shift (c k) (h (actX k x))) := congrArg (actY g) (defect _ _)
    _ = shift (c k) (actY g (h (actX k x))) := central _ _ _
    _ = shift (c k) (shift (c g) (h (actX g (actX k x)))) :=
      congrArg (shift (c k)) (defect _ _)
    _ = shift (c g + c k) (h (actX (g * k) x)) := by
      rw [shiftAdd, Int.add_comm (c k), ← mulX]

/-- Marked uniqueness gives a pointwise defect for each group element. The
defect identity already implies the additive character law. -/
theorem exists_character [Mul G] [One G] (actX : G → X → X) (actY : G → Y → Y)
    (shift : Int → Y → Y) (h : X → Y)
    (surjH : Function.Surjective h) (surjX : ∀ g, Function.Surjective (actX g))
    (oneX : ∀ x, actX 1 x = x) (oneY : ∀ y, actY 1 y = y)
    (mulX : ∀ g k x, actX (g * k) x = actX g (actX k x))
    (mulY : ∀ g k y, actY (g * k) y = actY g (actY k y))
    (shiftZero : ∀ y, shift 0 y = y)
    (shiftAdd : ∀ i j y, shift i (shift j y) = shift (i + j) y)
    (central : ∀ g j y, actY g (shift j y) = shift j (actY g y))
    (faith : ∀ i j, (∀ y, shift i y = shift j y) → i = j)
    (marked : ∀ g, ∃ j : Int, ∀ x, actY g (h x) = shift j (h (actX g x))) :
    ∃ c : G → Int, c 1 = 0 ∧ (∀ g k, c (g * k) = c g + c k) ∧
      ∀ g x, actY g (h x) = shift (c g) (h (actX g x)) := by
  let c (g : G) : Int := Classical.choose (marked g)
  have defect (g : G) (x : X) : actY g (h x) = shift (c g) (h (actX g x)) :=
    Classical.choose_spec (marked g) x
  refine ⟨c, ?_, exponent_add actX actY shift h c surjH surjX mulX mulY shiftAdd central faith
    defect, defect⟩
  apply faith
  intro y
  obtain ⟨x, rfl⟩ := surjH y
  have he := defect 1 x
  rw [oneY, oneX] at he
  rw [shiftZero]
  exact he.symm

/-- Two implementing maps that differ by a target shift have the same character.
In Theorem 7.11 that comparison of maps comes from Corollary 3.9 and Lemma 5.2. -/
theorem character_eq_of_postshift (actX : G → X → X) (actY : G → Y → Y)
    (shift : Int → Y → Y) (h h' : X → Y) (c c' : G → Int) (j : Int)
    (surjH : Function.Surjective h) (surjX : ∀ g, Function.Surjective (actX g))
    (shiftAdd : ∀ i k y, shift i (shift k y) = shift (i + k) y)
    (central : ∀ g k y, actY g (shift k y) = shift k (actY g y))
    (faith : ∀ i k, (∀ y, shift i y = shift k y) → i = k)
    (postshift : ∀ x, h' x = shift j (h x))
    (defect : ∀ g x, actY g (h x) = shift (c g) (h (actX g x)))
    (defect' : ∀ g x, actY g (h' x) = shift (c' g) (h' (actX g x))) :
    c = c' := by
  funext g
  have he : j + c g = c' g + j := by
    apply faith
    intro y
    obtain ⟨z, rfl⟩ := surjH y
    obtain ⟨x, rfl⟩ := surjX g z
    calc
      shift (j + c g) (h (actX g x)) = shift j (shift (c g) (h (actX g x))) :=
        (shiftAdd _ _ _).symm
      _ = shift j (actY g (h x)) := congrArg (shift j) (defect g x).symm
      _ = actY g (h' x) := by rw [postshift, central]
      _ = shift (c' g) (h' (actX g x)) := defect' g x
      _ = shift (c' g + j) (h (actX g x)) := by rw [postshift, shiftAdd]
  omega

/-- The sign likewise is unchanged under postcomposition by a shift. -/
theorem sign_eq_of_postshift (sx : X → X) (shift : Int → Y → Y)
    (h h' : X → Y) (ε ε' j : Int)
    (surjH : Function.Surjective h)
    (shiftAdd : ∀ i k y, shift i (shift k y) = shift (i + k) y)
    (faith : ∀ i k, (∀ y, shift i y = shift k y) → i = k)
    (postshift : ∀ x, h' x = shift j (h x))
    (flip : ∀ x, h (sx x) = shift ε (h x))
    (flip' : ∀ x, h' (sx x) = shift ε' (h' x)) :
    ε = ε' := by
  have he : j + ε = ε' + j := by
    apply faith
    intro y
    obtain ⟨x, rfl⟩ := surjH y
    calc
      shift (j + ε) (h x) = shift j (shift ε (h x)) := (shiftAdd _ _ _).symm
      _ = shift j (h (sx x)) := congrArg (shift j) (flip x).symm
      _ = h' (sx x) := (postshift _).symm
      _ = shift ε' (h' x) := flip' x
      _ = shift (ε' + j) (h x) := by rw [postshift, shiftAdd]
  omega

end BrixBruceCharacter

#print axioms BrixBruceCharacter.exponent_add
#print axioms BrixBruceCharacter.exists_character
#print axioms BrixBruceCharacter.character_eq_of_postshift
#print axioms BrixBruceCharacter.sign_eq_of_postshift
