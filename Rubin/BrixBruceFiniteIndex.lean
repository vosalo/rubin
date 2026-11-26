import Mathlib

/-! Finite-index step for central shift normalizations. -/

namespace BrixBruceFiniteIndex

variable {G K : Type*} [Group G] [Group K]

/-- A finite-index subgroup contains a positive power no larger than its index. -/
theorem exists_shift_power (H : Subgroup G) [H.FiniteIndex] (sx : G) :
    ∃ d : ℕ, 0 < d ∧ d ≤ H.index ∧ sx ^ d ∈ H :=
  Subgroup.exists_pow_mem_of_index_ne_zero Subgroup.FiniteIndex.index_ne_zero sx

/-- Normalization by a central shift does not change the shift-saturation of the image. -/
theorem saturation_eq (HX : Subgroup G) (HY : Subgroup K)
    (φ : HX ≃* HY) (χ : HX →* Multiplicative ℤ) (sy : K) (Ψ : HX →* K)
    (hΨ : ∀ g, Ψ g = sy ^ (-(χ g).toAdd) * (φ g : K)) :
    Ψ.range ⊔ Subgroup.zpowers sy = HY ⊔ Subgroup.zpowers sy := by
  apply le_antisymm
  · apply sup_le _ le_sup_right
    rintro _ ⟨g, rfl⟩
    rw [hΨ]
    exact (HY ⊔ Subgroup.zpowers sy).mul_mem
      ((show Subgroup.zpowers sy ≤ HY ⊔ Subgroup.zpowers sy from le_sup_right) (Subgroup.zpow_mem (Subgroup.zpowers sy) (Subgroup.mem_zpowers sy) _))
      ((show HY ≤ HY ⊔ Subgroup.zpowers sy from le_sup_left) (φ g).property)
  · apply sup_le _ le_sup_right
    intro y hy
    obtain ⟨g, hg⟩ := φ.surjective ⟨y, hy⟩
    have hφ : (φ g : K) = y := congrArg Subtype.val hg
    have hg' : Ψ g ∈ Ψ.range ⊔ Subgroup.zpowers sy := (show Ψ.range ≤ Ψ.range ⊔ Subgroup.zpowers sy from le_sup_left) ⟨g, rfl⟩
    have hz : sy ^ (χ g).toAdd ∈ Ψ.range ⊔ Subgroup.zpowers sy :=
      (show Subgroup.zpowers sy ≤ Ψ.range ⊔ Subgroup.zpowers sy from le_sup_right) (Subgroup.zpow_mem (Subgroup.zpowers sy) (Subgroup.mem_zpowers sy) _)
    have hm := (Ψ.range ⊔ Subgroup.zpowers sy).mul_mem hz hg'
    rw [hΨ, ← mul_assoc, ← zpow_add] at hm
    simpa [hφ] using hm

/-- Explicit representatives for the quotient of the cyclic shift subgroup: every
coset is represented by `sy ^ i` with `0 ≤ i < d`. -/
theorem cyclic_coset_representatives (A : Subgroup K) (sy : K)
    (d : ℕ) (hd : 0 < d) (hpow : sy ^ d ∈ A) :
    ∀ q : (Subgroup.zpowers sy) ⧸ A.subgroupOf (Subgroup.zpowers sy),
      ∃ i : Fin d, q = (⟨sy ^ (i : ℕ),
        (Subgroup.zpowers sy).pow_mem (Subgroup.mem_zpowers sy) i⟩ : Subgroup.zpowers sy) := by
  intro q
  induction q using Quotient.inductionOn' with
  | _ x =>
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp x.property
    have hd' : (0 : ℤ) < d := by exact_mod_cast hd
    have hr0 : 0 ≤ n % (d : ℤ) := Int.emod_nonneg _ (by omega)
    have hrlt : n % (d : ℤ) < d := Int.emod_lt_of_pos _ hd'
    let i : Fin d := ⟨(n % (d : ℤ)).toNat, (Int.toNat_lt hr0).2 hrlt⟩
    refine ⟨i, ?_⟩
    apply QuotientGroup.eq.mpr
    change (x : K)⁻¹ * sy ^ (i : ℕ) ∈ A
    rw [← hn, ← zpow_natCast, ← zpow_neg, ← zpow_add]
    have hi : ((i : ℕ) : ℤ) = n % (d : ℤ) := Int.toNat_of_nonneg hr0
    rw [hi]
    have he : -n + n % (d : ℤ) = (d : ℤ) * (-(n / (d : ℤ))) := by
      have := Int.mul_ediv_add_emod n (d : ℤ)
      rw [mul_neg]; omega
    rw [he, zpow_mul, zpow_natCast]
    exact A.zpow_mem hpow _

/-- If a central cyclic shift has its d-th power in A, the relative index of A in its
shift-saturation is at most d.  The cyclic relative index counts representatives
with exponents 0,...,d-1 (and may be smaller if the shift is torsion). -/
theorem saturation_relIndex_le (A : Subgroup K) (sy : K)
    (hcentral : sy ∈ Subgroup.center K) (d : ℕ) (hd : 0 < d)
    (hpow : sy ^ d ∈ A) :
    (A.relIndex (A ⊔ Subgroup.zpowers sy) ≠ 0) ∧
      A.relIndex (A ⊔ Subgroup.zpowers sy) ≤ d := by
  let Z := Subgroup.zpowers sy
  have hZ : Z ≤ Subgroup.normalizer A :=
    (Subgroup.zpowers_le.mpr hcentral).trans (Subgroup.center_le_normalizer (A : Set K))
  have hcard : A.relIndex (Z ⊔ A) = A.relIndex Z := by
    let _ := Subgroup.normal_subgroupOf_of_le_normalizer hZ
    let _ := Subgroup.normal_subgroupOf_sup_of_le_normalizer hZ
    let e := QuotientGroup.quotientInfEquivProdNormalizerQuotient Z A hZ
    change Nat.card (↥(Z ⊔ A) ⧸ A.subgroupOf (Z ⊔ A)) =
      Nat.card (↥Z ⧸ A.subgroupOf Z)
    exact (Nat.card_congr e.toEquiv).symm
  let f : Fin d → ↥Z ⧸ A.subgroupOf Z := fun i =>
    (⟨sy ^ (i : ℕ), Z.pow_mem (Subgroup.mem_zpowers sy) i⟩ : Z)
  have hf : Function.Surjective f := by
    intro q
    obtain ⟨i, hi⟩ := cyclic_coset_representatives A sy d hd hpow q
    exact ⟨i, hi.symm⟩
  let _ : Finite (↥Z ⧸ A.subgroupOf Z) := Finite.of_surjective f hf
  have hAnz : A.relIndex Z ≠ 0 := by
    change Nat.card (↥Z ⧸ A.subgroupOf Z) ≠ 0
    exact Nat.card_pos.ne'
  have hAle : A.relIndex Z ≤ d := by
    change Nat.card (↥Z ⧸ A.subgroupOf Z) ≤ d
    simpa using Nat.card_le_card_of_surjective f hf
  rw [sup_comm, hcard]
  exact ⟨hAnz, hAle⟩

/-- The finite-index conclusion from a saturation equality, independently of normalization. -/
theorem finite_index_of_saturation (A B : Subgroup K) [B.FiniteIndex] (sy : K)
    (hcentral : sy ∈ Subgroup.center K) (d : ℕ) (hd : 0 < d)
    (hpow : sy ^ d ∈ A)
    (hsat : A ⊔ Subgroup.zpowers sy = B ⊔ Subgroup.zpowers sy) :
    A.FiniteIndex ∧ A.index ≤ B.index * d := by
  let S := A ⊔ Subgroup.zpowers sy
  have hS : B ≤ S := by
    rw [show S = B ⊔ Subgroup.zpowers sy from hsat]
    exact le_sup_left
  let _ : S.FiniteIndex := Subgroup.finiteIndex_of_le hS
  have hSind : S.index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  have hSle : S.index ≤ B.index := by
    apply Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero)
    exact Subgroup.index_dvd_of_le hS
  have hrel : A.relIndex S ≠ 0 ∧ A.relIndex S ≤ d :=
    saturation_relIndex_le A sy hcentral d hd hpow
  have hmul : A.relIndex S * S.index = A.index :=
    Subgroup.relIndex_mul_index le_sup_left
  constructor
  · apply Subgroup.finiteIndex_iff.mpr
    rw [← hmul]
    exact mul_ne_zero hrel.1 hSind
  · rw [← hmul]
    calc
      A.relIndex S * S.index ≤ d * B.index := Nat.mul_le_mul hrel.2 hSle
      _ = B.index * d := Nat.mul_comm _ _

/-- Given a positive shift power in the normalized range, the range is finite index,
with the bound relative to the original target subgroup. -/
theorem normalized_range_finite_index (HX : Subgroup G) (HY : Subgroup K)
    [HY.FiniteIndex] (φ : HX ≃* HY) (χ : HX →* Multiplicative ℤ) (sy : K)
    (hcentral : sy ∈ Subgroup.center K) (Ψ : HX →* K)
    (hΨ : ∀ g, Ψ g = sy ^ (-(χ g).toAdd) * (φ g : K))
    (d : ℕ) (hd : 0 < d) (hpow : sy ^ d ∈ Ψ.range) :
    Ψ.range.FiniteIndex ∧ Ψ.range.index ≤ HY.index * d :=
  finite_index_of_saturation Ψ.range HY sy hcentral d hd hpow
    (saturation_eq HX HY φ χ sy Ψ hΨ)

/-- The signed normalized shift identity supplies the positive target shift power. -/
theorem shift_power_mem_range (HX : Subgroup G) (sx : G) (sy : K) (Ψ : HX →* K)
    (d : ℕ) (hmem : sx ^ d ∈ HX) (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (haction : Ψ ⟨sx ^ d, hmem⟩ = sy ^ (ε * (d : ℤ))) :
    sy ^ d ∈ Ψ.range := by
  rcases hε with rfl | rfl
  · apply MonoidHom.mem_range.mpr
    refine ⟨⟨sx ^ d, hmem⟩, ?_⟩
    simpa using haction
  · have hneg : (sy ^ d)⁻¹ ∈ Ψ.range := by
      apply MonoidHom.mem_range.mpr
      refine ⟨⟨sx ^ d, hmem⟩, ?_⟩
      simpa using haction
    simpa using Ψ.range.inv_mem hneg

/-- Signed-action version for a chosen positive source power.  Only the normalized action
at this one element is needed. -/
theorem normalized_range_finite_index_of_signed_action
    (HX : Subgroup G) (HY : Subgroup K) [HY.FiniteIndex]
    (sx : G) (sy : K) (hcentral : sy ∈ Subgroup.center K)
    (φ : HX ≃* HY) (χ : HX →* Multiplicative ℤ) (Ψ : HX →* K)
    (hΨ : ∀ g, Ψ g = sy ^ (-(χ g).toAdd) * (φ g : K))
    (d : ℕ) (hd : 0 < d) (hmem : sx ^ d ∈ HX)
    (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (haction : Ψ ⟨sx ^ d, hmem⟩ = sy ^ (ε * (d : ℤ))) :
    Ψ.range.FiniteIndex ∧ Ψ.range.index ≤ HY.index * d :=
  normalized_range_finite_index HX HY φ χ sy hcentral Ψ hΨ d hd
    (shift_power_mem_range HX sx sy Ψ d hmem ε hε haction)

/-- Brix–Bruce finite-index step: choose a bounded positive source power and use the
signed normalized action identity at that power. -/
theorem finite_index_step (HX : Subgroup G) (HY : Subgroup K)
    [HX.FiniteIndex] [HY.FiniteIndex] (sx : G) (sy : K)
    (hcentral : sy ∈ Subgroup.center K) (φ : HX ≃* HY)
    (χ : HX →* Multiplicative ℤ) (Ψ : HX →* K)
    (hΨ : ∀ g, Ψ g = sy ^ (-(χ g).toAdd) * (φ g : K))
    (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (haction : ∀ (d : ℕ) (hmem : sx ^ d ∈ HX),
      Ψ ⟨sx ^ d, hmem⟩ = sy ^ (ε * (d : ℤ))) :
    ∃ d : ℕ, 0 < d ∧ d ≤ HX.index ∧ sx ^ d ∈ HX ∧
      Ψ.range.FiniteIndex ∧ Ψ.range.index ≤ HY.index * d := by
  obtain ⟨d, hd, hbound, hmem⟩ := exists_shift_power HX sx
  have hpow := shift_power_mem_range HX sx sy Ψ d hmem ε hε (haction d hmem)
  exact ⟨d, hd, hbound, hmem,
    normalized_range_finite_index HX HY φ χ sy hcentral Ψ hΨ d hd hpow⟩

#print axioms exists_shift_power
#print axioms saturation_eq
#print axioms cyclic_coset_representatives
#print axioms saturation_relIndex_le
#print axioms finite_index_of_saturation
#print axioms normalized_range_finite_index
#print axioms shift_power_mem_range
#print axioms normalized_range_finite_index_of_signed_action
#print axioms finite_index_step

end BrixBruceFiniteIndex
