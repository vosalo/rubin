import Rubin.BrixBruce
import Rubin.BrixBruceCharacter
import Rubin.BrixBruceFiniteIndex

open Set ShiftModel
namespace BrixBruceBridge
variable {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]

theorem orbit_image (X : Subshift A) (g : Aut X) (x : Point X) :
    (g.1 : Point X → Point X) '' Orbit X x = Orbit X (g.1 x) := by
  ext y
  constructor
  · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
    refine ⟨n, ?_⟩
    exact congrFun (congrArg DFunLike.coe (aut_commutes_translate X g n)) x |>.symm
  · rintro ⟨n, rfl⟩
    refine ⟨translate X n x, ⟨n, rfl⟩, ?_⟩
    exact congrFun (congrArg DFunLike.coe (aut_commutes_translate X g n)) x

theorem nondense_pres (X : Subshift A) (g : Aut X) (x : Nondense X) :
    g.1 x.1 ∈ Nondense X := by
  change ¬ Dense (Orbit X (g.1 x.1))
  rw [← orbit_image]
  exact fun hd => x.2 (g.1.isDenseEmbedding.dense_image.mp hd)

def act (X : Subshift A) (g : Aut X) (x : Nondense X) : Nondense X :=
  ⟨g.1 x.1, nondense_pres X g x⟩

theorem act_surj (X : Subshift A) (g : Aut X) : Function.Surjective (act X g) := by
  intro x
  refine ⟨act X g⁻¹ x, ?_⟩
  apply Subtype.ext
  simp [act]

theorem act_one (X : Subshift A) (x : Nondense X) : act X 1 x = x := by
  apply Subtype.ext
  rfl

theorem act_mul (X : Subshift A) (g k : Aut X) (x : Nondense X) :
    act X (g * k) x = act X g (act X k x) := by
  apply Subtype.ext
  rfl

def shift (X : Subshift A) (n : ℤ) : Nondense X → Nondense X :=
  act X ((shiftAut X) ^ n)

theorem shift_val (X : Subshift A) (n : ℤ) (x : Nondense X) :
    (shift X n x).1 = translate X n x.1 := by
  change (((shiftAut X) ^ n : Aut X) : Point X ≃ₜ Point X) x.1 = _
  rw [translate_eq_zpow]
  rfl

theorem shift_zero (X : Subshift A) (x : Nondense X) : shift X 0 x = x := by
  apply Subtype.ext
  simp [shift_val]

theorem shift_add (X : Subshift A) (i j : ℤ) (x : Nondense X) :
    shift X i (shift X j x) = shift X (i+j) x := by
  apply Subtype.ext
  simp only [shift_val, ShiftModel.translate_add, Homeomorph.mul_apply]

theorem act_shift (X : Subshift A) (g : Aut X) (j : ℤ) (x : Nondense X) :
    act X g (shift X j x) = shift X j (act X g x) := by
  apply Subtype.ext
  simp only [shift_val, act]
  exact congrFun (congrArg DFunLike.coe (aut_commutes_translate X g j)) x.1

theorem shift_faithful [T2Space A] (X : Subshift A) (hD : Dense (Nondense X))
    (hinf : ¬ IsOfFinOrder (sigma X)) (i j : ℤ)
    (he : ∀ x, shift X i x = shift X j x) : i = j := by
  apply BrixBruce.zpow_injective_of_infinite_order (sigma X) hinf
  change sigma X ^ i = sigma X ^ j
  have h : (shiftAut X) ^ i = (shiftAut X) ^ j := by
    apply aut_eq_of_dense X (Nondense X) hD
    intro x hx
    have ht := congrArg Subtype.val (he ⟨x,hx⟩)
    simp only [shift_val] at ht
    change (sigma X ^ i) x = (sigma X ^ j) x
    rw [translate_eq_zpow X i, translate_eq_zpow X j] at ht
    exact ht
  exact congrArg Subtype.val h

/-- Conditional marking defect; a single exponent works on all nondense points. -/
def MarkingDefect (X : Subshift A) (Y : Subshift B) (HX : Subgroup (Aut X))
    (HY : Subgroup (Aut Y)) (φ : HX ≃* HY) (h : Nondense X ≃ Nondense Y) : Prop :=
  ∀ g : HX, ∃ j : ℤ, ∀ x, act Y (φ g).1 (h x) = shift Y j (h (act X g.1 x))

theorem character_from_marking [T2Space B]
    (X : Subshift A) (Y : Subshift B) (HX : Subgroup (Aut X))
    (HY : Subgroup (Aut Y)) (φ : HX ≃* HY) (h : Nondense X ≃ Nondense Y)
    (hD : Dense (Nondense Y)) (hinf : ¬ IsOfFinOrder (sigma Y))
    (marked : MarkingDefect X Y HX HY φ h) :
    ∃ χ : HX →* Multiplicative ℤ, ∀ g x,
      act Y (φ g).1 (h x) = shift Y (χ g).toAdd (h (act X g.1 x)) := by
  obtain ⟨c, c1, cm, hc⟩ := BrixBruceCharacter.exists_character
    (fun g : HX => act X g.1) (fun g : HX => act Y (φ g).1)
    (shift Y) h h.surjective (fun g => act_surj X g.1)
    (act_one X) (by intro y; simpa using act_one Y y)
    (by intro g k x; exact act_mul X g.1 k.1 x)
    (by intro g k y; rw [map_mul]; exact act_mul Y (φ g).1 (φ k).1 y)
    (shift_zero Y) (shift_add Y)
    (fun g j y => act_shift Y (φ g).1 j y)
    (shift_faithful Y hD hinf) marked
  let χ : HX →* Multiplicative ℤ := {
    toFun := fun g => Multiplicative.ofAdd (c g)
    map_one' := congrArg Multiplicative.ofAdd c1
    map_mul' := fun g k => congrArg Multiplicative.ofAdd (cm g k) }
  exact ⟨χ, hc⟩


/-- Iterating the assumed one-step flip on nondense points. -/
theorem flip_nat (X : Subshift A) (Y : Subshift B)
    (h : Nondense X ≃ Nondense Y) (ε : ℤ)
    (flip : ∀ x, h (shift X 1 x) = shift Y ε (h x)) :
    ∀ (d : ℕ) (x : Nondense X), h (shift X (d : ℤ) x) =
      shift Y (ε * (d : ℤ)) (h x) := by
  intro d
  induction d with
  | zero => intro x; simp only [Nat.cast_zero, mul_zero, shift_zero]
  | succ d ih =>
    intro x
    rw [Nat.cast_succ, ← shift_add]
    rw [ih, flip, shift_add]
    congr 2; ring

theorem normalized_partial
    (X : Subshift A) (Y : Subshift B) (HX : Subgroup (Aut X))
    (HY : Subgroup (Aut Y)) (φ : HX ≃* HY) (h : Nondense X ≃ Nondense Y)
    (χ : HX →* Multiplicative ℤ)
    (defect : ∀ g x, act Y (φ g).1 (h x) =
      shift Y (χ g).toAdd (h (act X g.1 x))) :
    ∀ (g : HX) (x x' : Nondense X), x'.1 = g.1.1 x.1 →
      (h x').1 = (BrixBruce.normalizedHom (shiftAut Y)
        (cyclicShift_le_center Y (Subgroup.mem_zpowers _))
        (HY.subtype.comp φ.toMonoidHom) χ g).1 (h x).1 := by
  intro g x x' hx
  have hx' : x' = act X g.1 x := Subtype.ext hx
  subst x'
  have he := congrArg (shift Y (-(χ g).toAdd)) (defect g x)
  rw [shift_add] at he
  simp only [neg_add_cancel, shift_zero] at he
  have hv := congrArg Subtype.val he.symm
  rw [shift_val] at hv
  change (h (act X g.1 x)).1 =
    translate Y (-(χ g).toAdd) ((φ g).1.1 (h x).1) at hv
  change (h (act X g.1 x)).1 =
    (sigma Y ^ (-(χ g).toAdd)) ((φ g).1.1 (h x).1)
  rw [← translate_eq_zpow]
  exact hv


theorem signed_action [T2Space B]
    (X : Subshift A) (Y : Subshift B) (HX : Subgroup (Aut X))
    (h : Nondense X ≃ Nondense Y) (ε : ℤ)
    (flip : ∀ x, h (shift X 1 x) = shift Y ε (h x))
    (hD : Dense (Nondense Y)) (Ψ : HX →* Aut Y)
    (heq : ∀ (g : HX) (x x' : Nondense X), x'.1 = g.1.1 x.1 →
      (h x').1 = (Ψ g).1 (h x).1)
    (d : ℕ) (hd : (shiftAut X) ^ d ∈ HX) :
    Ψ ⟨(shiftAut X) ^ d, hd⟩ = (shiftAut Y) ^ (ε * (d : ℤ)) := by
  apply aut_eq_of_dense Y (Nondense Y) hD
  intro y hy
  let yy : Nondense Y := ⟨y, hy⟩
  let x : Nondense X := h.symm yy
  have hh : (h x).1 = y := congrArg Subtype.val (h.apply_symm_apply yy)
  have h1 := heq ⟨(shiftAut X) ^ d, hd⟩ x (shift X (d : ℤ) x) (by
    rw [shift_val, translate_eq_zpow, zpow_natCast]; rfl)
  have h2 := congrArg Subtype.val (flip_nat X Y h ε flip d x)
  rw [shift_val] at h2
  change (Ψ ⟨(shiftAut X) ^ d, hd⟩).1 y =
    (sigma Y ^ (ε * (d : ℤ))) y
  rw [← hh, ← h1, h2, translate_eq_zpow]

theorem conditional_existence [T2Space A] [T2Space B]
    (X : Subshift A) (Y : Subshift B) (HX : Subgroup (Aut X))
    (HY : Subgroup (Aut Y)) (φ : HX ≃* HY)
    (hX : HX.FiniteIndex) (hY : HY.FiniteIndex)
    (denseX : Dense (Nondense X)) (denseY : Dense (Nondense Y))
    (shiftInfiniteY : ¬ IsOfFinOrder (sigma Y))
    (h : Nondense X ≃ Nondense Y) (ε : ℤ) (sign : ε = 1 ∨ ε = -1)
    (flip : ∀ x, h (shift X 1 x) = shift Y ε (h x))
    (hcont : BrixBruce.ProperRestrictionsContinuous X Y h)
    (marked : MarkingDefect X Y HX HY φ h)
    (extension : BrixBruce.AmbientExtensionPrinciple X Y) :
    ∃ (F : Point X ≃ₜ Point Y) (χ : HX →* Multiplicative ℤ) (d : ℕ),
      0 < d ∧ d ≤ HX.index ∧ (shiftAut X) ^ d ∈ HX ∧
      (BrixBruce.normalizedHom (shiftAut Y)
        (cyclicShift_le_center Y (Subgroup.mem_zpowers _))
        (HY.subtype.comp φ.toMonoidHom) χ).range.FiniteIndex ∧
      (BrixBruce.normalizedHom (shiftAut Y)
        (cyclicShift_le_center Y (Subgroup.mem_zpowers _))
        (HY.subtype.comp φ.toMonoidHom) χ).range.index ≤ HY.index * d ∧
      FlipWithSign X Y F ε ∧
      (∀ x : Nondense X, F x.1 = (h x).1) ∧
      ∀ g : HX, (φ g).1.1 = translate Y (χ g).toAdd * conjugate F g.1.1 := by
  obtain ⟨χ, hc⟩ := character_from_marking X Y HX HY φ h denseY shiftInfiniteY marked
  let Ψ := BrixBruce.normalizedHom (shiftAut Y)
    (cyclicShift_le_center Y (Subgroup.mem_zpowers _))
    (HY.subtype.comp φ.toMonoidHom) χ
  have heq := normalized_partial X Y HX HY φ h χ hc
  have hinj : Function.Injective Ψ :=
    BrixBruce.normalized_injective_of_partial_equivariance X Y HX HY φ χ h denseX
      (fun g x => nondense_pres X g.1 x) heq
  let ψ := BrixBruce.normalizedEquivRange (shiftAut Y)
    (cyclicShift_le_center Y (Subgroup.mem_zpowers _))
    (HY.subtype.comp φ.toMonoidHom) χ hinj
  have hψ (g : HX) : (ψ g).1 = Ψ g := rfl
  let : HX.FiniteIndex := hX
  let : HY.FiniteIndex := hY
  obtain ⟨d, hd, hbound, hmem, hK, hKbound⟩ :=
    BrixBruceFiniteIndex.finite_index_step HX HY (shiftAut X) (shiftAut Y)
      (cyclicShift_le_center Y (Subgroup.mem_zpowers _)) φ χ Ψ (fun _ => rfl)
      ε sign (signed_action X Y HX h ε flip denseY Ψ heq)
  have hpartial : BrixBruce.PartialEquivariance X Y HX Ψ.range ψ h ε := by
    refine ⟨sign, ?_, ?_, ?_, ?_, ?_⟩
    · intro x; simpa only [shift_val] using (shift X 1 x).2
    · intro y; simpa only [shift_val] using (shift Y ε y).2
    · intro x x' hx'
      have he : x' = shift X 1 x := Subtype.ext (by simpa only [shift_val] using hx')
      subst x'
      simpa only [shift_val] using congrArg Subtype.val (flip x)
    · intro g x; exact nondense_pres X g.1 x
    · intro g x x' hx'; simpa only [hψ] using heq g x x' hx'
  obtain ⟨F, hFsign, hF⟩ := extension HX Ψ.range hX hK ψ h ε hcont hpartial
  have hconj := BrixBruce.extend_equivariance_by_density X Y HX Ψ.range ψ h ε
    hpartial denseX F hF
  have hnorm : ∀ g : HX, (Ψ g).1 = conjugate F g.1.1 := by
    intro g
    simpa only [hψ] using hconj g
  have himpl := BrixBruce.implement_from_normalized_equivariance X Y HX HY φ χ F hnorm
  exact ⟨F, χ, d, hd, hbound, hmem, hK, hKbound, hFsign, hF, himpl⟩

end BrixBruceBridge
