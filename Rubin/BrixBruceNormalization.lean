import Mathlib

/-! Pure group-theoretic core of the finite-index normalization argument. -/
namespace BrixBruce
variable {G : Type*} [Group G]

/-- A subgroup and its saturation by a central cyclic group differ by finite
index as soon as the subgroup contains a nonzero power of the generator. -/
theorem finiteIndex_of_central_saturation
    (H : Subgroup G) (z : G) (hz : z ∈ Subgroup.center G)
    (d : ℤ) (hd : d ≠ 0) (hdmem : z ^ d ∈ H)
    (hsat : (H ⊔ Subgroup.zpowers z).FiniteIndex) : H.FiniteIndex := by
  let C : Subgroup G := Subgroup.zpowers z
  let S : Subgroup G := H ⊔ C
  have hCcenter : C ≤ Subgroup.center G := by
    exact Subgroup.zpowers_le.mpr hz
  have hnorm : S ≤ Subgroup.normalizer (H : Set G) := by
    apply sup_le Subgroup.le_normalizer
    exact hCcenter.trans (Subgroup.center_le_normalizer (H : Set G))
  let : (H.subgroupOf S).Normal := Subgroup.normal_subgroupOf_of_le_normalizer hnorm
  have hrel : H.relIndex S = H.relIndex C := by
    have hS : H ≤ S := le_sup_left
    have hCS : C ≤ S := le_sup_right
    calc
      H.relIndex S = (H.subgroupOf S).relIndex (S.subgroupOf S) :=
        (Subgroup.relIndex_subgroupOf (le_refl S)).symm
      _ = (H.subgroupOf S).relIndex ((H.subgroupOf S) ⊔ (C.subgroupOf S)) := by
        rw [← Subgroup.subgroupOf_sup hS hCS]
      _ = (H.subgroupOf S).relIndex (C.subgroupOf S) := Subgroup.relIndex_sup_left _ _
      _ = H.relIndex C := Subgroup.relIndex_subgroupOf hCS
  have hcyc : (Subgroup.zpowers (z ^ d)).IsFiniteRelIndex C := by
    rw [Subgroup.isFiniteRelIndex_iff_relIndex_ne_zero]
    dsimp [C]
    rw [Subgroup.relIndex_zpowers_zpow]
    exact fun h => hd ((Int.gcd_eq_zero_iff.mp h).1)
  have hle : Subgroup.zpowers (z ^ d) ≤ H := Subgroup.zpowers_le.mpr hdmem
  let : (Subgroup.zpowers (z ^ d)).IsFiniteRelIndex C := hcyc
  have hHrel : H.IsFiniteRelIndex C := Subgroup.isFiniteRelIndex_of_le_left C hle
  have hHrelS : H.IsFiniteRelIndex S := by
    rw [Subgroup.isFiniteRelIndex_iff_relIndex_ne_zero, hrel]
    exact hHrel.relIndex_ne_zero
  have hStop : S.IsFiniteRelIndex ⊤ := Subgroup.isFiniteRelIndex_top_iff.mpr hsat
  exact Subgroup.isFiniteRelIndex_top_iff.mp (hHrelS.trans hStop)


/-- Normalize a homomorphism by a central integer character. -/
def normalizedHom {K : Type*} [Group K] (z : G) (hz : z ∈ Subgroup.center G)
    (φ : K →* G) (χ : K →* Multiplicative ℤ) : K →* G where
  toFun g := z ^ (-(Multiplicative.toAdd (χ g))) * φ g
  map_one' := by simp
  map_mul' g h := by
    have hcomm : Commute (φ g) (z ^ (-(Multiplicative.toAdd (χ h)))) :=
      (show Commute (φ g) z from Subgroup.mem_center_iff.mp hz (φ g)).zpow_right _
    change z ^ (-(Multiplicative.toAdd (χ (g * h)))) * φ (g * h) = _
    rw [φ.map_mul, χ.map_mul]
    change z ^ (-(Multiplicative.toAdd (χ g) + Multiplicative.toAdd (χ h))) *
      (φ g * φ h) = _
    rw [neg_add, zpow_add]
    calc
      (z ^ (-Multiplicative.toAdd (χ g)) * z ^ (-Multiplicative.toAdd (χ h))) *
          (φ g * φ h) = z ^ (-Multiplicative.toAdd (χ g)) *
          (z ^ (-Multiplicative.toAdd (χ h)) * φ g) * φ h := by simp [mul_assoc]
      _ = z ^ (-Multiplicative.toAdd (χ g)) *
          (φ g * z ^ (-Multiplicative.toAdd (χ h))) * φ h := by rw [hcomm.eq]
      _ = _ := by simp [mul_assoc]

/-- A central shift correction does not change the cyclic saturation. -/
theorem corrected_range_same_saturation {K : Type*} [Group K]
    (z : G) (φ ψ : K →* G) (c : K → ℤ)
    (hc : ∀ g, ψ g = z ^ (-(c g)) * φ g) :
    ψ.range ⊔ Subgroup.zpowers z = φ.range ⊔ Subgroup.zpowers z := by
  apply le_antisymm
  · apply sup_le _ le_sup_right
    rintro _ ⟨g, rfl⟩
    rw [hc]
    apply Subgroup.mul_mem
    · apply (show Subgroup.zpowers z ≤ φ.range ⊔ Subgroup.zpowers z from le_sup_right)
      exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers z) _
    · apply (show φ.range ≤ φ.range ⊔ Subgroup.zpowers z from le_sup_left)
      exact ⟨g, rfl⟩
  · apply sup_le _ le_sup_right
    rintro _ ⟨g, rfl⟩
    have he : φ g = z ^ c g * ψ g := by
      rw [hc, ← mul_assoc, ← zpow_add]
      simp
    rw [he]
    apply Subgroup.mul_mem
    · apply (show Subgroup.zpowers z ≤ ψ.range ⊔ Subgroup.zpowers z from le_sup_right)
      exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers z) _
    · apply (show ψ.range ≤ ψ.range ⊔ Subgroup.zpowers z from le_sup_left)
      exact ⟨g, rfl⟩

/-- The same normalization preserves finite index when a nonzero shift power
is in the corrected range. -/
theorem normalized_range_finiteIndex {K : Type*} [Group K]
    (z : G) (hz : z ∈ Subgroup.center G) (φ : K →* G)
    (hφ : φ.range.FiniteIndex) (χ : K →* Multiplicative ℤ)
    (d : ℤ) (hd : d ≠ 0) (hdmem : z ^ d ∈ (normalizedHom z hz φ χ).range) :
    (normalizedHom z hz φ χ).range.FiniteIndex := by
  have hs : ((normalizedHom z hz φ χ).range ⊔ Subgroup.zpowers z).FiniteIndex := by
    rw [corrected_range_same_saturation z φ (normalizedHom z hz φ χ)
      (fun g => Multiplicative.toAdd (χ g)) (fun _ => rfl)]
    let : φ.range.FiniteIndex := hφ
    exact Subgroup.finiteIndex_of_le le_sup_left
  exact finiteIndex_of_central_saturation _ z hz d hd hdmem hs


/-- Once normalization is faithful, it canonically identifies the source
with the corrected range. -/
noncomputable def normalizedEquivRange {K : Type*} [Group K]
    (z : G) (hz : z ∈ Subgroup.center G) (φ : K →* G)
    (χ : K →* Multiplicative ℤ)
    (hinj : Function.Injective (normalizedHom z hz φ χ)) :
    K ≃* (normalizedHom z hz φ χ).range :=
  MulEquiv.ofBijective (normalizedHom z hz φ χ).rangeRestrict
    ⟨fun _ _ hab => hinj (congrArg Subtype.val hab),
      fun x => ⟨x.2.choose, Subtype.ext x.2.choose_spec⟩⟩

/-- The exponents of an infinite-order element are unique. -/
theorem zpow_injective_of_infinite_order (z : G) (hz : ¬ IsOfFinOrder z) :
    Function.Injective (fun n : ℤ => z ^ n) := by
  intro m n h
  have ho : orderOf z = 0 := orderOf_eq_zero_iff.mpr hz
  have hm := zpow_eq_zpow_iff_modEq.mp h
  simpa [ho, Int.modEq_zero_iff] using hm

/-- A pointwise central correction of two homomorphisms has additive exponents. -/
theorem correction_character {K : Type*} [Group K] (z : G)
    (hz : z ∈ Subgroup.center G) (hzi : ¬ IsOfFinOrder z)
    (φ ψ : K →* G) (c : K → ℤ)
    (hc : ∀ g, φ g = z ^ c g * ψ g) :
    ∃ χ : K →* Multiplicative ℤ, ∀ g, Multiplicative.toAdd (χ g) = c g := by
  have hinj := zpow_injective_of_infinite_order z hzi
  have cz : c 1 = 0 := by
    apply hinj
    have hh := hc 1
    simpa using hh.symm
  have cm : ∀ g h, c (g * h) = c g + c h := by
    intro g h
    apply hinj
    have hh := hc (g * h)
    rw [map_mul, map_mul, hc g, hc h] at hh
    have hcomm : Commute (ψ g) (z ^ c h) :=
      (show Commute (ψ g) z from Subgroup.mem_center_iff.mp hz (ψ g)).zpow_right _
    have he : (z ^ (c g + c h)) * (ψ g * ψ h) =
        z ^ c (g * h) * (ψ g * ψ h) := by
      calc
        z ^ (c g + c h) * (ψ g * ψ h) =
            (z ^ c g * ψ g) * (z ^ c h * ψ h) := by
              rw [zpow_add]
              calc
                (z ^ c g * z ^ c h) * (ψ g * ψ h) =
                    z ^ c g * (z ^ c h * ψ g) * ψ h := by simp [mul_assoc]
                _ = z ^ c g * (ψ g * z ^ c h) * ψ h := by rw [hcomm.eq]
                _ = (z ^ c g * ψ g) * (z ^ c h * ψ h) := by simp [mul_assoc]
        _ = _ := hh
    exact (mul_right_cancel he).symm

  refine ⟨{ toFun := fun g => Multiplicative.ofAdd (c g)
            map_one' := ?_
            map_mul' := ?_ }, ?_⟩
  · exact congrArg Multiplicative.ofAdd cz
  · intro g h
    exact congrArg Multiplicative.ofAdd (cm g h)
  · intro g
    rfl

end BrixBruce

#print axioms BrixBruce.finiteIndex_of_central_saturation
#print axioms BrixBruce.normalizedHom
#print axioms BrixBruce.corrected_range_same_saturation
#print axioms BrixBruce.normalized_range_finiteIndex
#print axioms BrixBruce.normalizedEquivRange
#print axioms BrixBruce.zpow_injective_of_infinite_order
#print axioms BrixBruce.correction_character
