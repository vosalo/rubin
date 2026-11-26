import Rubin.ShiftModel
import Rubin.BrixBruceNormalization

/-! Partial, checked results toward Theorem 7.11.  This file does not assume
or prove the deep dynamical results. -/
open Set ShiftModel
namespace BrixBruce

variable {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]

/-- The precise conclusion, separately from the deep inputs. -/
def Conclusion (X : Subshift A) (Y : Subshift B)
    (HX : Subgroup (Aut X)) (HY : Subgroup (Aut Y)) (φ : HX ≃* HY) : Prop :=
  ∃ (F : Point X ≃ₜ Point Y) (ε : ℤ) (χ : HX →* Multiplicative ℤ),
    FlipWithSign X Y F ε ∧
    (∀ g : HX, (φ g).1.1 = translate Y (Multiplicative.toAdd (χ g)) *
      conjugate F g.1.1) ∧
    ∀ (F' : Point X ≃ₜ Point Y) (ε' : ℤ) (χ' : HX →* Multiplicative ℤ),
      FlipWithSign X Y F' ε' →
      (∀ g : HX, (φ g).1.1 = translate Y (Multiplicative.toAdd (χ' g)) *
        conjugate F' g.1.1) →
      ε' = ε ∧ χ' = χ ∧ ∃ n : ℤ, ∀ x, F' x = translate Y n (F x)


/-- Continuity of a nondense-set bijection on every proper subshift in both
 directions.  This is a hypothesis on the partial map, not ambient continuity. -/
def ProperRestrictionsContinuous (X : Subshift A) (Y : Subshift B)
    (h : Nondense X ≃ Nondense Y) : Prop :=
  (∀ V : Subshift A, ∀ hVX : Subsystem V X, ProperSubsystem V X →
    ∃ hmem : ∀ x : Point V, includePoint hVX x ∈ Nondense X,
      Continuous (fun x : Point V => ((h ⟨includePoint hVX x, hmem x⟩).1 : Point Y))) ∧
  (∀ W : Subshift B, ∀ hWY : Subsystem W Y, ProperSubsystem W Y →
    ∃ hmem : ∀ y : Point W, includePoint hWY y ∈ Nondense Y,
      Continuous (fun y : Point W => ((h.symm ⟨includePoint hWY y, hmem y⟩).1 : Point X)))

/-- The input of 7.1 is an arbitrary partial bijection, not an extension
assertion specialized to a chosen map.  The shift and group equivariance
are expressed on the ambient points, with witnesses for membership in the
nondense sets. -/
def PartialEquivariance (X : Subshift A) (Y : Subshift B)
    (H : Subgroup (Aut X)) (K : Subgroup (Aut Y)) (ψ : H ≃* K)
    (h : Nondense X ≃ Nondense Y) (ε : ℤ) : Prop :=
  (ε = 1 ∨ ε = -1) ∧
  (∀ x : Nondense X, sigma X x.1 ∈ Nondense X) ∧
  (∀ y : Nondense Y, translate Y ε y.1 ∈ Nondense Y) ∧
  (∀ x x' : Nondense X, x'.1 = sigma X x.1 →
    (h x').1 = translate Y ε (h x).1) ∧
  (∀ (g : H) (x : Nondense X), g.1.1 x.1 ∈ Nondense X) ∧
  (∀ (g : H) (x x' : Nondense X), x'.1 = g.1.1 x.1 →
    (h x').1 = (ψ g).1.1 (h x).1)

/-- Ambient extension principle in the form used from Theorem 7.1.  It is a
named prerequisite proposition, not a proof of that theorem. -/
def AmbientExtensionPrinciple (X : Subshift A) (Y : Subshift B) : Prop :=
  ∀ (H : Subgroup (Aut X)) (K : Subgroup (Aut Y)),
    H.FiniteIndex → K.FiniteIndex → ∀ (ψ : H ≃* K)
    (h : Nondense X ≃ Nondense Y) (ε : ℤ),
    ProperRestrictionsContinuous X Y h → PartialEquivariance X Y H K ψ h ε →
    ∃ F : Point X ≃ₜ Point Y, FlipWithSign X Y F ε ∧
      ∀ x : Nondense X, F x.1 = (h x).1

/-- Mixing of a Hausdorff system with at least two points excludes finite-order shift. -/
theorem shift_infinite_order [T2Space A] (X : Subshift A)
    (hm : Mixing X) (hn : Nontrivial X) : ¬ IsOfFinOrder (sigma X) := by
  intro hf
  obtain ⟨d, hd, hp⟩ := hf.exists_pow_eq_one
  obtain ⟨x, y, hxy⟩ := hn
  obtain ⟨U, V, hU, hV, hx, hy, hdis⟩ := t2_separation hxy
  obtain ⟨N, hN⟩ := hm U V hU hV ⟨x, hx⟩ ⟨y, hy⟩
  have hle : N ≤ d * (N + 1) := by nlinarith
  obtain ⟨z, hzU, hzV⟩ := hN (d * (N + 1)) hle
  have he : translate X ((d * (N + 1) : ℕ) : ℤ) = 1 := by
    rw [translate_eq_zpow, zpow_natCast, pow_mul, hp, one_pow]
  rw [he] at hzV
  exact (Set.disjoint_left.mp hdis) hzU hzV

/-- A finite-index subgroup contains a positive power of the shift. -/
theorem positive_shift_power_in_finite_index (X : Subshift A)
    (H : Subgroup (Aut X)) (hH : H.FiniteIndex) :
    ∃ d : ℕ, 0 < d ∧ (shiftAut X) ^ d ∈ H := by
  obtain ⟨d, hd, _, hm⟩ := H.exists_pow_mem_of_index_ne_zero hH.index_ne_zero (shiftAut X)
  exact ⟨d, hd, hm⟩



/-- Concrete version of the corrected-range finite-index argument.  The
hypothesis providing the nonzero power is the equation obtained by applying
the nondense bijection to a positive power in the source subgroup. -/
theorem corrected_range_finiteIndex (Y : Subshift B) {K : Type*} [Group K]
    (φ : K →* Aut Y) (hφ : φ.range.FiniteIndex)
    (χ : K →* Multiplicative ℤ) (d : ℤ) (hd : d ≠ 0)
    (hpower : (shiftAut Y) ^ d ∈
      (normalizedHom (shiftAut Y) (cyclicShift_le_center Y (Subgroup.mem_zpowers _)) φ χ).range) :
    (normalizedHom (shiftAut Y) (cyclicShift_le_center Y (Subgroup.mem_zpowers _)) φ χ).range.FiniteIndex := by
  exact normalized_range_finiteIndex _ _ φ hφ χ d hd hpower

/-- Equivariance on a dense nondense set extends to an equality on the whole
space.  This is the density step following the 7.1 extension. -/
theorem extend_equivariance_by_density [T2Space B]
    (X : Subshift A) (Y : Subshift B) (H : Subgroup (Aut X))
    (K : Subgroup (Aut Y)) (ψ : H ≃* K) (h : Nondense X ≃ Nondense Y)
    (ε : ℤ) (hh : PartialEquivariance X Y H K ψ h ε)
    (hD : Dense (Nondense X)) (F : Point X ≃ₜ Point Y)
    (hF : ∀ x : Nondense X, F x.1 = (h x).1) :
    ∀ g : H, (ψ g).1.1 = conjugate F g.1.1 := by
  intro g
  apply Homeomorph.ext
  intro y
  obtain ⟨x, rfl⟩ := F.surjective y
  have hc : IsClosed {x : Point X | (ψ g).1.1 (F x) = F (g.1.1 x)} :=
    isClosed_eq ((ψ g).1.1.continuous.comp F.continuous)
      (F.continuous.comp g.1.1.continuous)
  have hs : Nondense X ⊆ {x : Point X | (ψ g).1.1 (F x) = F (g.1.1 x)} := by
    intro x hx
    let p : Nondense X := ⟨x, hx⟩
    let q : Nondense X := ⟨g.1.1 x, hh.2.2.2.2.1 g p⟩
    have he := hh.2.2.2.2.2 g p q rfl
    change (ψ g).1.1 (F x) = F (g.1.1 x)
    rw [hF p, hF q]
    exact he.symm
  have hall := closure_minimal hs hc
  rw [hD.closure_eq] at hall
  have he := hall (Set.mem_univ x)
  simpa [conjugate] using he





/-- Faithfulness of the partial action makes the normalized homomorphism
injective.  This is independent of the particular character. -/
theorem normalized_injective_of_partial_equivariance [T2Space A]
    (X : Subshift A) (Y : Subshift B) (HX : Subgroup (Aut X))
    (HY : Subgroup (Aut Y)) (φ : HX ≃* HY) (χ : HX →* Multiplicative ℤ)
    (h : Nondense X ≃ Nondense Y) (hD : Dense (Nondense X))
    (hpres : ∀ (g : HX) (x : Nondense X), g.1.1 x.1 ∈ Nondense X)
    (heq : ∀ (g : HX) (x x' : Nondense X), x'.1 = g.1.1 x.1 →
      (h x').1 = (normalizedHom (shiftAut Y)
        (cyclicShift_le_center Y (Subgroup.mem_zpowers _))
        (HY.subtype.comp φ.toMonoidHom) χ g).1 (h x).1) :
    Function.Injective (normalizedHom (shiftAut Y)
      (cyclicShift_le_center Y (Subgroup.mem_zpowers _))
      (HY.subtype.comp φ.toMonoidHom) χ) := by
  intro g k hgk
  apply Subtype.ext
  apply ShiftModel.aut_eq_of_dense X (Nondense X) hD
  intro x hx
  let p : Nondense X := ⟨x, hx⟩
  let pg : Nondense X := ⟨g.1.1 x, hpres g p⟩
  let pk : Nondense X := ⟨k.1.1 x, hpres k p⟩
  have hg := heq g p pg rfl
  have hk := heq k p pk rfl
  have ha : (h pg).1 = (h pk).1 := by rw [hg, hk, hgk]
  have hs : h pg = h pk := Subtype.ext ha
  have hp := h.injective hs
  exact congrArg Subtype.val hp

/-- The shift-power equation in the corrected range follows directly from
partial equivariance and density, before invoking the ambient extension. -/
theorem shift_power_in_range_of_partial_equivariance [T2Space B]
    (X : Subshift A) (Y : Subshift B) (H : Subgroup (Aut X))
    (K : Subgroup (Aut Y)) (ψ : H ≃* K) (h : Nondense X ≃ Nondense Y)
    (ε d : ℤ)
    (hd : (shiftAut X) ^ d ∈ H) (hD : Dense (Nondense Y))
    (heq : ∀ x : Nondense X, ∀ x' : Nondense X,
      x'.1 = translate X d x.1 →
      (h x').1 = translate Y (ε * d) (h x).1)
    (hgroup : ∀ g : H, ∀ x x' : Nondense X, x'.1 = g.1.1 x.1 →
      (h x').1 = (ψ g).1.1 (h x).1)
    (hpres : ∀ x : Nondense X, translate X d x.1 ∈ Nondense X) :
    (shiftAut Y) ^ (ε * d) ∈ K := by
  let g : H := ⟨(shiftAut X) ^ d, hd⟩
  have he : (ψ g).1 = (shiftAut Y) ^ (ε * d) := by
    apply ShiftModel.aut_eq_of_dense Y (Nondense Y) hD
    intro y hy
    let y' : Nondense Y := ⟨y, hy⟩
    let x : Nondense X := h.symm y'
    let x' : Nondense X := ⟨translate X d x.1, hpres x⟩
    have ha := hgroup g x x' (by
      change translate X d x.1 = ((shiftAut X) ^ d : Aut X).1 x.1
      rw [translate_eq_zpow]
      rfl)
    have hb := heq x x' rfl
    have hy' : (h x).1 = y := congrArg Subtype.val (h.apply_symm_apply y')
    change (ψ g).1.1 y = ((shiftAut Y) ^ (ε * d) : Aut Y).1 y
    rw [← hy', ← ha, hb]
    rw [translate_eq_zpow]
    rfl
  rw [← he]
  exact (ψ g).2

/-- Partial 7.11: after a normalized equivariant partial map and a finite-index
target have been constructed, 7.1 gives the flip and the global identity.
Injectivity, the finite-index target, and the marked-map construction are not
hidden in this statement. -/
theorem existence_from_normalized_map [T2Space B]
    (X : Subshift A) (Y : Subshift B) (HX : Subgroup (Aut X))
    (HY : Subgroup (Aut Y)) (φ : HX ≃* HY) (χ : HX →* Multiplicative ℤ)
    (hX : HX.FiniteIndex)
    (hD : Dense (Nondense X)) (ext : AmbientExtensionPrinciple X Y)
    (h : Nondense X ≃ Nondense Y) (ε : ℤ)
    (ψ : HX ≃* (normalizedHom (shiftAut Y)
      (cyclicShift_le_center Y (Subgroup.mem_zpowers _))
      (HY.subtype.comp φ.toMonoidHom) χ).range)
    (hψ : ∀ g : HX, (ψ g).1 = normalizedHom (shiftAut Y)
      (cyclicShift_le_center Y (Subgroup.mem_zpowers _))
      (HY.subtype.comp φ.toMonoidHom) χ g)
    (hK : (normalizedHom (shiftAut Y)
      (cyclicShift_le_center Y (Subgroup.mem_zpowers _))
      (HY.subtype.comp φ.toMonoidHom) χ).range.FiniteIndex)
    (hcont : ProperRestrictionsContinuous X Y h)
    (heq : PartialEquivariance X Y HX _ ψ h ε) :
    ∃ F : Point X ≃ₜ Point Y, FlipWithSign X Y F ε ∧
      ∀ g : HX, (φ g).1.1 = translate Y (Multiplicative.toAdd (χ g)) *
        conjugate F g.1.1 := by
  obtain ⟨F, hf, hF⟩ := ext HX _ hX hK ψ h ε hcont heq
  have hconj := extend_equivariance_by_density X Y HX _ ψ h ε heq hD F hF
  refine ⟨F, hf, ?_⟩
  intro g
  have hc := hconj g
  rw [hψ g] at hc
  change ((shiftAut Y) ^ (-(Multiplicative.toAdd (χ g))) * (φ g).1 : Aut Y).1 =
      conjugate F g.1.1 at hc
  have hp : (((shiftAut Y) ^ (-(Multiplicative.toAdd (χ g))) : Aut Y) :
      Point Y ≃ₜ Point Y) = translate Y (-(Multiplicative.toAdd (χ g))) := by
    rw [translate_eq_zpow]
    rfl
  change (((shiftAut Y) ^ (-(Multiplicative.toAdd (χ g))) : Aut Y) : Point Y ≃ₜ Point Y) *
      (φ g).1.1 = _ at hc
  rw [hp, translate_neg] at hc
  exact inv_mul_eq_iff_eq_mul.mp hc

/-- Algebraic correction after the partial conjugacy has been extended. -/
theorem implement_from_normalized_equivariance
    (X : Subshift A) (Y : Subshift B) (HX : Subgroup (Aut X))
    (HY : Subgroup (Aut Y)) (φ : HX ≃* HY) (χ : HX →* Multiplicative ℤ)
    (F : Point X ≃ₜ Point Y)
    (hc : ∀ g : HX,
      ((normalizedHom (shiftAut Y)
        (cyclicShift_le_center Y (Subgroup.mem_zpowers _))
        (HY.subtype.comp φ.toMonoidHom) χ g : Aut Y) : Point Y ≃ₜ Point Y) =
          conjugate F g.1.1) :
    ∀ g : HX, (φ g).1.1 = translate Y (Multiplicative.toAdd (χ g)) *
      conjugate F g.1.1 := by
  intro g
  have he := hc g
  change ((shiftAut Y) ^ (-(Multiplicative.toAdd (χ g))) * (φ g).1 : Aut Y).1 =
    conjugate F g.1.1 at he
  have hp : (((shiftAut Y) ^ (-(Multiplicative.toAdd (χ g))) : Aut Y) :
      Point Y ≃ₜ Point Y) = translate Y (-(Multiplicative.toAdd (χ g))) := by
    rw [translate_eq_zpow]
    rfl
  change (((shiftAut Y) ^ (-(Multiplicative.toAdd (χ g))) : Aut Y) : Point Y ≃ₜ Point Y) *
      (φ g).1.1 = _ at he
  rw [hp, translate_neg] at he
  exact inv_mul_eq_iff_eq_mul.mp he

/-- A fixed flip conjugacy has a unique sign when the target shift has infinite order. -/
theorem sign_unique_of_infinite_order (X : Subshift A) (Y : Subshift B)
    (F : Point X ≃ₜ Point Y) (ε δ : ℤ)
    (hy : ¬ IsOfFinOrder (sigma Y))
    (hε : FlipWithSign X Y F ε) (hδ : FlipWithSign X Y F δ) : ε = δ := by
  apply zpow_injective_of_infinite_order (sigma Y) hy
  dsimp only
  rw [← translate_eq_zpow, ← translate_eq_zpow]
  apply Homeomorph.ext
  intro y
  obtain ⟨x, rfl⟩ := F.surjective y
  exact (hε.2 x).symm.trans (hδ.2 x)

/-- With a fixed implementing homeomorphism, the correction character is unique. -/
theorem character_unique_of_infinite_order (X : Subshift A) (Y : Subshift B)
    (HX : Subgroup (Aut X)) (HY : Subgroup (Aut Y)) (φ : HX ≃* HY)
    (F : Point X ≃ₜ Point Y) (χ ψ : HX →* Multiplicative ℤ)
    (hy : ¬ IsOfFinOrder (sigma Y))
    (hχ : ∀ g : HX, (φ g).1.1 = translate Y (Multiplicative.toAdd (χ g)) *
      conjugate F g.1.1)
    (hψ : ∀ g : HX, (φ g).1.1 = translate Y (Multiplicative.toAdd (ψ g)) *
      conjugate F g.1.1) : χ = ψ := by
  apply MonoidHom.ext
  intro g
  apply Multiplicative.toAdd.injective
  apply zpow_injective_of_infinite_order (sigma Y) hy
  dsimp only
  rw [← translate_eq_zpow, ← translate_eq_zpow]
  exact mul_right_cancel ((hχ g).symm.trans (hψ g))

end BrixBruce

#print axioms BrixBruce.shift_infinite_order
#print axioms BrixBruce.positive_shift_power_in_finite_index
#print axioms BrixBruce.corrected_range_finiteIndex
#print axioms BrixBruce.extend_equivariance_by_density
#print axioms BrixBruce.normalized_injective_of_partial_equivariance
#print axioms BrixBruce.shift_power_in_range_of_partial_equivariance
#print axioms BrixBruce.existence_from_normalized_map
#print axioms BrixBruce.implement_from_normalized_equivariance
#print axioms BrixBruce.sign_unique_of_infinite_order
#print axioms BrixBruce.character_unique_of_infinite_order
