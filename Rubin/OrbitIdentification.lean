import Mathlib
import Rubin.OrbitRecognition

open Subgroup
namespace OrbitIdentification

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- An alternating quotient of a permutation subgroup forces the source degree
at least the target degree. No alternating subgroup in the source is needed. -/
theorem degree_le_of_alternating_quotient
    (h5 : 5 ≤ Nat.card α) (D : Subgroup (Equiv.Perm β))
    (f : D →* Equiv.Perm α) (hA : alternatingGroup α ≤ f.range) :
    Nat.card α ≤ Nat.card β := by
  classical
  let A : Subgroup D := (alternatingGroup α).comap f
  let φ : A →* alternatingGroup α := (f.comp A.subtype).codRestrict _ (fun x => x.property)
  have hs : Function.Surjective φ := by
    intro a
    obtain ⟨d, hd⟩ := hA a.property
    exact ⟨⟨d, by change f d ∈ alternatingGroup α; rw [hd]; exact a.property⟩, Subtype.ext hd⟩
  have hcard : Nat.card (alternatingGroup α) ≤ Nat.card (Equiv.Perm β) :=
    (Nat.card_le_card_of_surjective φ hs).trans
      ((Nat.card_le_card_of_injective A.subtype Subtype.val_injective).trans
        (Nat.card_le_card_of_injective D.subtype Subtype.val_injective))
  haveI : Nontrivial α := (Fintype.one_lt_card_iff_nontrivial).mp (by
    rw [← Nat.card_eq_fintype_card]; omega)
  have hfac : (Nat.card α).factorial ≤ 2 * (Nat.card β).factorial := by
    have h := two_mul_nat_card_alternatingGroup (α := α)
    rw [Nat.card_perm] at hcard h
    omega
  by_contra hn
  have hlt : Nat.card β < Nat.card α := by omega
  have hb : (Nat.card β).factorial ≤ (Nat.card α - 1).factorial :=
    Nat.factorial_le (by omega)
  have heq : (Nat.card α).factorial = Nat.card α * (Nat.card α - 1).factorial := by
    conv_lhs => rw [show Nat.card α = (Nat.card α - 1) + 1 by omega]
    rw [Nat.factorial_succ]
    congr 1 <;> omega
  have hp := Nat.factorial_pos (Nat.card α - 1)
  rw [heq] at hfac
  nlinarith

/-- The perfect alternating quotient is already the image of the source's
natural alternating part, regardless of whether that part lies in all of D. -/
theorem alternating_target_le_image_alternating_part
    (h5 : 5 ≤ Nat.card α) (D : Subgroup (Equiv.Perm β))
    (f : D →* Equiv.Perm α) (hA : alternatingGroup α ≤ f.range) :
    alternatingGroup α ≤ ((alternatingGroup β).subgroupOf D).map f := by
  let B : Subgroup D := (alternatingGroup β).subgroupOf D
  have hc : _root_.commutator D ≤ B := by
    intro x hx
    have hm : (x : Equiv.Perm β) ∈ ⁅D, D⁆ := by
      rw [← Subgroup.map_subtype_commutator]
      exact ⟨x, hx, rfl⟩
    have hle : ⁅D, D⁆ ≤ ⁅(⊤ : Subgroup (Equiv.Perm β)), ⊤⁆ :=
      commutator_mono le_top le_top
    exact alternatingGroup.commutator_perm_le (hle hm)
  haveI : Group.IsPerfect (alternatingGroup α) := ⟨commutator_alternatingGroup_eq_top h5⟩
  calc
    alternatingGroup α = ⁅alternatingGroup α, alternatingGroup α⁆ := Subgroup.commutator_eq_self.symm
    _ ≤ ⁅f.range, f.range⁆ := commutator_mono hA hA
    _ = (_root_.commutator D).map f := by
      change ⁅f.range, f.range⁆ = (Subgroup.map f ⁅(⊤ : Subgroup D), (⊤ : Subgroup D)⁆)
      rw [Subgroup.map_commutator, Subgroup.map_top]
    _ ≤ B.map f := map_mono hc

/-- At equal degree, the alternating quotient forces the source image to contain
its full natural alternating subgroup. -/
theorem alternating_source_le_of_equal_degree
    (h5 : 5 ≤ Nat.card α) (D : Subgroup (Equiv.Perm β))
    (f : D →* Equiv.Perm α) (hA : alternatingGroup α ≤ f.range)
    (heq : Nat.card α = Nat.card β) : alternatingGroup β ≤ D := by
  classical
  let B : Subgroup D := (alternatingGroup β).subgroupOf D
  let C : Subgroup B := (alternatingGroup α).comap (f.comp B.subtype)
  let φ : C →* alternatingGroup α := ((f.comp B.subtype).comp C.subtype).codRestrict _
    (fun x => x.property)
  have hs : Function.Surjective φ := by
    intro a
    obtain ⟨d, hd, hf⟩ := alternating_target_le_image_alternating_part h5 D f hA a.property
    exact ⟨⟨⟨d, hd⟩, by change f d ∈ alternatingGroup α; rw [hf]; exact a.property⟩,
      Subtype.ext hf⟩
  have hcard : Nat.card (alternatingGroup α) ≤ Nat.card (B.map D.subtype) := by
    have hc := Nat.card_le_card_of_surjective φ hs
    have hi : Function.Injective (fun c : C => (⟨(c.val.val : Equiv.Perm β),
        ⟨c.val.val, c.val.property, rfl⟩⟩ : B.map D.subtype)) := by
      intro x y h
      apply Subtype.ext
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun z : B.map D.subtype => (z : Equiv.Perm β)) h
    exact hc.trans (Nat.card_le_card_of_injective _ hi)
  have hle : B.map D.subtype ≤ alternatingGroup β := by
    rintro x ⟨d, hd, rfl⟩
    exact hd
  have hcards : Nat.card (alternatingGroup α) = Nat.card (alternatingGroup β) := by
    let e : α ≃ β := Fintype.equivOfCardEq (by simpa only [Fintype.card_eq_nat_card] using heq)
    exact Nat.card_congr e.altCongrHom.toEquiv
  have hB : B.map D.subtype = alternatingGroup β :=
    Subgroup.eq_of_le_of_card_ge hle (by omega)
  intro x hx
  have hx' : x ∈ B.map D.subtype := by rwa [hB]
  obtain ⟨d, _, rfl⟩ := hx'
  exact d.property

/-- Once the source contains its natural alternating group, perfectness sends
that group into the target alternating group. -/
theorem alternating_part_maps_into
    (h5β : 5 ≤ Nat.card β) (D : Subgroup (Equiv.Perm β))
    (hBD : alternatingGroup β ≤ D) (f : D →* Equiv.Perm α) :
    ((alternatingGroup β).subgroupOf D).map f ≤ alternatingGroup α := by
  let B : Subgroup D := (alternatingGroup β).subgroupOf D
  haveI : Group.IsPerfect (alternatingGroup β) := ⟨commutator_alternatingGroup_eq_top h5β⟩
  haveI : Group.IsPerfect B := Group.IsPerfect.ofSurjective (f := (subgroupOfEquivOfLe hBD).symm.toMonoidHom) (subgroupOfEquivOfLe hBD).symm.surjective
  calc
    B.map f = ⁅B.map f, B.map f⁆ := by rw [← Subgroup.map_commutator, Subgroup.commutator_eq_self]
    _ ≤ ⁅(⊤ : Subgroup (Equiv.Perm α)), ⊤⁆ := commutator_mono le_top le_top
    _ ≤ alternatingGroup α := alternatingGroup.commutator_perm_le

/-- The restriction of the factor map is an isomorphism between the two
natural alternating groups when the degrees are equal. -/
theorem restriction_isomorphism
    (h5 : 5 ≤ Nat.card α) (D : Subgroup (Equiv.Perm β))
    (f : D →* Equiv.Perm α) (hA : alternatingGroup α ≤ f.range)
    (heq : Nat.card α = Nat.card β) :
    ∃ hBD : alternatingGroup β ≤ D, ∃ e : alternatingGroup β ≃* alternatingGroup α,
      ∀ a, (e a : Equiv.Perm α) = f ⟨a, hBD a.property⟩ := by
  classical
  have hBD := alternating_source_le_of_equal_degree h5 D f hA heq
  have h5β : 5 ≤ Nat.card β := by omega
  let inc : alternatingGroup β →* D := ((alternatingGroup β).subgroupOf D).subtype.comp (subgroupOfEquivOfLe hBD).symm.toMonoidHom
  have hin : ∀ a, f (inc a) ∈ alternatingGroup α := by
    intro a
    apply alternating_part_maps_into h5β D hBD f
    exact ⟨inc a, (subgroupOfEquivOfLe hBD).symm a |>.property, rfl⟩
  let ψ : alternatingGroup β →* alternatingGroup α := (f.comp inc).codRestrict _ hin
  have hs : Function.Surjective ψ := by
    intro a
    obtain ⟨d, hd, hf⟩ := alternating_target_le_image_alternating_part h5 D f hA a.property
    refine ⟨⟨d, hd⟩, ?_⟩
    apply Subtype.ext
    exact hf
  have hcard : Fintype.card (alternatingGroup β) = Fintype.card (alternatingGroup α) := by
    let e : α ≃ β := Fintype.equivOfCardEq (by simpa only [Fintype.card_eq_nat_card] using heq)
    exact Fintype.card_congr e.altCongrHom.symm.toEquiv
  let e := MulEquiv.ofBijective ψ ((Fintype.bijective_iff_surjective_and_card ψ).mpr ⟨hs, hcard⟩)
  exact ⟨hBD, e, fun _ => rfl⟩

/-- Explicit finite alternating automorphism theorem, stated only for the
particular isomorphism under consideration. It is not postulated globally. -/
def Spatial (e : alternatingGroup β ≃* alternatingGroup α) : Prop :=
  ∃ k : β ≃ α, ∀ a, (e a : Equiv.Perm α) = k.permCongr a

/-- Agreement on the alternating group extends to the whole intermediate
permutation group, by the quantitative trivial-centralizer theorem. -/
theorem extension_by_trivial_centralizer
    (h5 : 5 ≤ Nat.card α) (D : Subgroup (Equiv.Perm β))
    (hBD : alternatingGroup β ≤ D) (f : D →* Equiv.Perm α)
    (k : β ≃ α)
    (hrest : ∀ a : alternatingGroup β, f ⟨a, hBD a.property⟩ = k.permCongr a) :
    ∀ d : D, f d = k.permCongr d := by
  intro d
  let t : Equiv.Perm α := k.permCongr d
  let c : Equiv.Perm α := t⁻¹ * f d
  have hc : c ∈ centralizer (alternatingGroup α : Set (Equiv.Perm α)) := by
    rw [Subgroup.mem_centralizer_iff]
    intro a ha
    let b : alternatingGroup β := k.symm.altCongrHom ⟨a, ha⟩
    have hb : k.permCongr b = a := by
      change (k.altCongrHom (k.symm.altCongrHom ⟨a, ha⟩) : Equiv.Perm α) = a
      exact congrArg Subtype.val (k.altCongrHom.apply_symm_apply ⟨a, ha⟩)
    have hbmem : (d : Equiv.Perm β) * (b : Equiv.Perm β) * (d : Equiv.Perm β)⁻¹ ∈ alternatingGroup β :=
      (alternatingGroup.normal (α := β)).conj_mem (b : Equiv.Perm β) b.property (d : Equiv.Perm β)
    let b' : alternatingGroup β := ⟨(d : Equiv.Perm β) * b * (d : Equiv.Perm β)⁻¹, hbmem⟩
    have hconj : f d * a * (f d)⁻¹ = t * a * t⁻¹ := by
      have h := hrest b'
      have hd : (⟨b', hBD b'.property⟩ : D) = d * ⟨b, hBD b.property⟩ * d⁻¹ := by
        apply Subtype.ext
        rfl
      rw [hd, map_mul, map_mul, map_inv, hrest b] at h
      have hp : k.permCongr (b' : Equiv.Perm β) = t * a * t⁻¹ := by
        change k.permCongr ((d : Equiv.Perm β) * b * (d : Equiv.Perm β)⁻¹) = _
        rw [k.permCongr_mul, k.permCongr_mul]
        change (k.permCongrHom d * k.permCongrHom b * k.permCongrHom (d : Equiv.Perm β)⁻¹) = _
        rw [map_inv]
        simp only [Equiv.permCongrHom_coe, hb, t]
      rw [hp, hb] at h
      exact h
    have hconj' : f d * a = t * a * t⁻¹ * f d := by
      calc
        f d * a = (f d * a * (f d)⁻¹) * f d := by simp [mul_assoc]
        _ = (t * a * t⁻¹) * f d := by rw [hconj]
    change a * (t⁻¹ * f d) = (t⁻¹ * f d) * a
    calc
      a * (t⁻¹ * f d) = t⁻¹ * (t * a * t⁻¹ * f d) := by simp [mul_assoc]
      _ = t⁻¹ * (f d * a) := by rw [hconj']
      _ = (t⁻¹ * f d) * a := by simp [mul_assoc]
  rw [OrbitRecognition.alternating_centralizer_bot h5, Subgroup.mem_bot] at hc
  have hc' : t⁻¹ * f d = 1 := hc
  calc
    f d = t * (t⁻¹ * f d) := by simp [mul_assoc]
    _ = t := by rw [hc']; simp

/-- The weakest spatiality input is for the actual restriction, allowing
special cases even in the exceptional degree six. -/
theorem factor_map_spatial_of_restriction
    (h5 : 5 ≤ Nat.card α) (D : Subgroup (Equiv.Perm β))
    (f : D →* Equiv.Perm α) (hBD : alternatingGroup β ≤ D)
    (e : alternatingGroup β ≃* alternatingGroup α)
    (he : ∀ a, (e a : Equiv.Perm α) = f ⟨a, hBD a.property⟩)
    (hspatial : Spatial e) :
    ∃ k : β ≃ α, ∀ d : D, f d = k.permCongr d := by
  obtain ⟨k, hk⟩ := hspatial
  exact ⟨k, extension_by_trivial_centralizer h5 D hBD f k
    (fun a => (he a).symm.trans (hk a))⟩

/-- Equal degree plus the spatiality of the resulting alternating isomorphism
identifies the entire factor map, not just its restriction. -/
theorem factor_map_spatial
    (h5 : 5 ≤ Nat.card α) (D : Subgroup (Equiv.Perm β))
    (f : D →* Equiv.Perm α) (hA : alternatingGroup α ≤ f.range)
    (heq : Nat.card α = Nat.card β)
    (hspatial : ∀ e : alternatingGroup β ≃* alternatingGroup α, Spatial e) :
    ∃ k : β ≃ α, ∀ d : D, f d = k.permCongr d := by
  obtain ⟨hBD, e, he⟩ := restriction_isomorphism h5 D f hA heq
  obtain ⟨k, hk⟩ := hspatial e
  refine ⟨k, extension_by_trivial_centralizer h5 D hBD f k ?_⟩
  intro a
  exact (he a).symm.trans (hk a)

section Representations
variable {G X : Type*} [Group G]

/-- The identification through the alternating restriction needs no
spatial-automorphism theorem. The upper bound is an independent hypothesis. -/
theorem restriction_of_killed_kernel
    (h5 : 5 ≤ Nat.card α) (ρ : G →* Equiv.Perm α)
    (π : G →* Equiv.Perm β) (hA : alternatingGroup α ≤ ρ.range)
    (hker : π.ker ≤ ρ.ker) (hupper : Nat.card β ≤ Nat.card α) :
    Nat.card β = Nat.card α ∧
    ∃ f : π.range →* Equiv.Perm α, (∀ g, f (π.rangeRestrict g) = ρ g) ∧
      ∃ hBD : alternatingGroup β ≤ π.range,
        ∃ e : alternatingGroup β ≃* alternatingGroup α,
          ∀ a, (e a : Equiv.Perm α) = f ⟨a, hBD a.property⟩ := by
  obtain ⟨f, hf⟩ := OrbitRecognition.factors_through_range π ρ hker
  have hr : alternatingGroup α ≤ f.range := by
    intro a ha
    obtain ⟨g, hg⟩ := hA ha
    exact ⟨π.rangeRestrict g, (hf g).trans hg⟩
  have hl := degree_le_of_alternating_quotient h5 π.range f hr
  have heq : Nat.card α = Nat.card β := by omega
  exact ⟨heq.symm, f, hf, restriction_isomorphism h5 π.range f hr heq⟩

/-- Identification using spatiality only of a restriction that actually
occurs, rather than a theorem about every alternating isomorphism. -/
theorem identify_of_spatial_restriction
    (h5 : 5 ≤ Nat.card α) (ρ : G →* Equiv.Perm α)
    (π : G →* Equiv.Perm β)
    (f : π.range →* Equiv.Perm α) (hf : ∀ g, f (π.rangeRestrict g) = ρ g)
    (hBD : alternatingGroup β ≤ π.range)
    (e : alternatingGroup β ≃* alternatingGroup α)
    (he : ∀ a, (e a : Equiv.Perm α) = f ⟨a, hBD a.property⟩)
    (hspatial : Spatial e) :
    ∃ k : β ≃ α, ∀ g, ρ g = k.permCongr (π g) := by
  obtain ⟨k, hk⟩ := factor_map_spatial_of_restriction h5 π.range f hBD e he hspatial
  exact ⟨k, fun g => (hf g).symm.trans (hk (π.rangeRestrict g))⟩

/-- The BB 3.5 conclusion for actual permutation representations: the orbit
kernel inclusion, an independent upper-degree bound, and spatiality imply
both degree equality and conjugacy of the full actions. -/
theorem identify_of_killed_kernel
    (h5 : 5 ≤ Nat.card α) (ρ : G →* Equiv.Perm α)
    (π : G →* Equiv.Perm β) (hA : alternatingGroup α ≤ ρ.range)
    (hker : π.ker ≤ ρ.ker) (hupper : Nat.card β ≤ Nat.card α)
    (hspatial : ∀ e : alternatingGroup β ≃* alternatingGroup α, Spatial e) :
    Nat.card β = Nat.card α ∧
      (∃ e : alternatingGroup β ≃* alternatingGroup α, Spatial e) ∧
      ∃ k : β ≃ α, ∀ g, ρ g = k.permCongr (π g) := by
  obtain ⟨f, hf⟩ := OrbitRecognition.factors_through_range π ρ hker
  have hr : alternatingGroup α ≤ f.range := by
    intro a ha
    obtain ⟨g, hg⟩ := hA ha
    exact ⟨π.rangeRestrict g, (hf g).trans hg⟩
  have hl := degree_le_of_alternating_quotient h5 π.range f hr
  have heq : Nat.card α = Nat.card β := by omega
  obtain ⟨_, e, _⟩ := restriction_isomorphism h5 π.range f hr heq
  obtain ⟨k, hk⟩ := factor_map_spatial h5 π.range f hr heq hspatial
  refine ⟨heq.symm, ⟨e, hspatial e⟩, k, ?_⟩
  intro g
  rw [← hf g]
  exact hk (π.rangeRestrict g)

/-- Survival-exclusion is a separate input: some invariant-subsystem
pointwise stabilizer has image not containing the alternating section.
The BB 3.6--3.8 dynamics must establish an instance of this assertion. -/
def SurvivalExclusion (act : G →* Equiv.Perm X) (ρ : G →* Equiv.Perm α) : Prop :=
  ∃ W : Set X, ¬ alternatingGroup α ≤ (OrbitRecognition.pointwise act W).map ρ

/-- Abstract end-to-end recognizer. Dynamics is isolated in the explicit
survival-exclusion and extension inputs, and orbit geometry in classifiers. -/
theorem classified_recognizer
    (act : G →* Equiv.Perm X)
    (h5 : 5 ≤ Nat.card α) (ρ : G →* Equiv.Perm α)
    (s : alternatingGroup α →* G) (hs : ∀ a, ρ (s a) = a)
    (P : Finset X) (σ : Equiv.Perm X)
    (hinv : ∀ g x, x ∈ P → act g x ∈ P)
    (hexclusion : SurvivalExclusion act ρ)
    (hext : ∀ W : Set X, ¬ alternatingGroup α ≤ (OrbitRecognition.pointwise act W).map ρ →
      OrbitRecognition.ExtensionOn act ρ W P)
    (Orb : ℕ → Type*) [∀ j, Fintype (Orb j)] [∀ j, DecidableEq (Orb j)]
    (π : ∀ j, G →* Equiv.Perm (Orb j)) (T : ℕ)
    (hshift : ∀ g, Commute (act g) σ)
    (orbit : ∀ j, X → Option (Orb j))
    (equivariant : ∀ j g x, orbit j (act g x) = (orbit j x).map (π j g))
    (cover : ∀ x ∈ P, ∃ j ∈ Finset.Icc 1 T, orbit j x ≠ none)
    (classifies : ∀ j x, orbit j x ≠ none → ∀ y,
      orbit j y = orbit j x → ∃ k : ℤ, y = (σ ^ k) x)
    (hupper : ∀ j ∈ Finset.Icc 1 T, Nat.card (Orb j) ≤ Nat.card α)
    (hspatial : ∀ j ∈ Finset.Icc 1 T,
      ∀ e : alternatingGroup (Orb j) ≃* alternatingGroup α, Spatial e) :
    ∃ j ∈ Finset.Icc 1 T, (π j).ker ≤ ρ.ker ∧
      Nat.card (Orb j) = Nat.card α ∧
      ∃ k : Orb j ≃ α, ∀ g, ρ g = k.permCongr (π j g) := by
  obtain ⟨W, hsmall⟩ := hexclusion
  obtain ⟨j, hj, hk⟩ := OrbitRecognition.split_action_kills_classified_orbit_kernel
    act h5 ρ s hs W P σ hinv (hext W hsmall) hsmall Orb π T hshift
    orbit equivariant cover classifies
  have hA := OrbitRecognition.alternating_le_range_of_split ρ s hs
  obtain ⟨heq, _, hconj⟩ := identify_of_killed_kernel h5 ρ (π j) hA hk
    (hupper j hj) (hspatial j hj)
  exact ⟨j, hj, hk, heq, hconj⟩

end Representations

section SurvivalLink
variable {G A : Type*} [Group G] [Fintype A] [DecidableEq A]
  [TopologicalSpace A] [DiscreteTopology A]

/-- Negation of survival yields a genuine closed proper shift-invariant
subsystem whose stabilizer image fails to contain the alternating group. -/
theorem witness_of_not_survival (X : Set (ℤ → A))
    (act : G →* Equiv.Perm X) (ρ : G →* Equiv.Perm α)
    (h : ¬ OrbitRecognition.Survival X act ρ) :
    ∃ W : Set X, IsClosed W ∧ W ≠ Set.univ ∧
      (∀ (x : X) (n : ℤ) (hx : (fun k => x.val (k + n)) ∈ X),
        x ∈ W → (⟨fun k => x.val (k + n), hx⟩ : X) ∈ W) ∧
      ¬ alternatingGroup α ≤ (OrbitRecognition.pointwise act W).map ρ := by
  classical
  unfold OrbitRecognition.Survival at h
  push_neg at h
  exact h

/-- A proof excluding the actual closed shift-invariant survival condition
supplies the abstract survival-exclusion input, with no dynamical content
silently inserted into the latter. -/
theorem exclusion_of_not_survival (X : Set (ℤ → A))
    (act : G →* Equiv.Perm X) (ρ : G →* Equiv.Perm α)
    (h : ¬ OrbitRecognition.Survival X act ρ) : SurvivalExclusion act ρ := by
  classical
  by_contra hn
  apply h
  intro W _ _ _
  by_contra hw
  exact hn ⟨W, hw⟩

end SurvivalLink
end OrbitIdentification
