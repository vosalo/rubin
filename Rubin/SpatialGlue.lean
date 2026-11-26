import Mathlib

/-!
# Spatial normalization and assembly

An alphabet-free algebraic interface for the normalization in §§4.3–6.
The two action spaces represent the invariant nondense-orbit sets.  Marked-map
existence, transport, and uniqueness are independent dynamical inputs.  The
quantitative/topological extension to the ambient spaces is not assumed here.
-/

namespace SpatialGlue

section Normalization
variable {G H Q R X Y : Type*} [Group G] [Group H] [Group Q] [Group R]
  [MulAction G X] [MulAction H Y]
variable (qx : G →* Q) (qy : H →* R) (phi : Q ≃* R)
variable (sx : G) (sy : H)
variable (h : X ≃ Y) (Mark : (X → Y) → Prop)

/-- Explicit marked-map obligations; none asserts the sought group isomorphism. -/
structure MarkedInputs : Prop where
  marked : Mark h
  transport : ∀ (g : G) (k : H), qy k = phi (qx g) →
    Mark (fun x => k • h (g⁻¹ • x))
  unique_shift : ∀ f, Mark f → ∃! j : ℤ, f = fun x => (sy ^ j) • h x

variable (I : MarkedInputs qx qy phi sy h Mark)
variable (surjY : Function.Surjective qy)
variable (kerY : qy.ker = Subgroup.zpowers sy)
variable (faithX : ∀ a b : G, (∀ x : X, a • x = b • x) → a = b)
variable (faithY : ∀ a b : H, (∀ y : Y, a • y = b • y) → a = b)

include I

/-- Every image representative can be corrected by a shift. -/
theorem corrected_exists (g : G) (k : H) (hk : qy k = phi (qx g)) :
    ∃ j : ℤ, ∀ x, ((sy ^ (-j)) * k) • h x = h (g • x) := by
  obtain ⟨j, hj, _⟩ := I.unique_shift _ (I.transport g k hk)
  refine ⟨j, ?_⟩
  intro x
  have hx := congrFun hj (g • x)
  simp only [inv_smul_smul] at hx
  rw [mul_smul, hx, ← mul_smul, ← zpow_add]
  simp

omit I
include faithY

/-- Uniqueness of the corrected representative follows from faithful restriction. -/
theorem corrected_unique (g : G) (a b : H)
    (ha : ∀ x, a • h x = h (g • x))
    (hb : ∀ x, b • h x = h (g • x)) : a = b := by
  apply faithY
  intro y
  obtain ⟨x, rfl⟩ := h.surjective y
  exact (ha x).trans (hb x).symm

include I surjY kerY

/-- Marked uniqueness gives the corrected element, with its quotient class. -/
theorem corrected_rep (g : G) : ∃! a : H,
    qy a = phi (qx g) ∧ ∀ x, a • h x = h (g • x) := by
  obtain ⟨k, hk⟩ := surjY (phi (qx g))
  obtain ⟨j, hj⟩ := corrected_exists qx qy phi sy h Mark I g k hk
  have hshift : qy sy = 1 := by
    apply MonoidHom.mem_ker.mp
    rw [kerY]
    exact Subgroup.mem_zpowers_iff.mpr ⟨1, by simp⟩
  refine ⟨sy ^ (-j) * k, ⟨?_, hj⟩, ?_⟩
  · simp [hk, hshift]
  · intro b hb
    exact corrected_unique h faithY g b _ hb.2 hj

noncomputable def corrected (g : G) : H :=
  Classical.choose (ExistsUnique.exists (corrected_rep qx qy phi sy h Mark I surjY kerY faithY g))

theorem corrected_spec (g : G) :
    qy (corrected qx qy phi sy h Mark I surjY kerY faithY g) = phi (qx g) ∧
    ∀ x, corrected qx qy phi sy h Mark I surjY kerY faithY g • h x = h (g • x) :=
  Classical.choose_spec (ExistsUnique.exists (corrected_rep qx qy phi sy h Mark I surjY kerY faithY g))

/-- Exact intertwining forces the choice to be a homomorphism. -/
noncomputable def normalizedHom : G →* H where
  toFun := corrected qx qy phi sy h Mark I surjY kerY faithY
  map_one' := by
    apply faithY
    intro y
    obtain ⟨x, rfl⟩ := h.surjective y
    simpa using (corrected_spec qx qy phi sy h Mark I surjY kerY faithY 1).2 x
  map_mul' := by
    intro a b
    apply faithY
    intro y
    obtain ⟨x, rfl⟩ := h.surjective y
    simp only [mul_smul]
    rw [(corrected_spec qx qy phi sy h Mark I surjY kerY faithY (a*b)).2,
      (corrected_spec qx qy phi sy h Mark I surjY kerY faithY b).2,
      (corrected_spec qx qy phi sy h Mark I surjY kerY faithY a).2, mul_smul]

variable (eps : ℤ) (flip : eps = 1 ∨ eps = -1)
variable (shift_h : ∀ x, h (sx • x) = (sy ^ eps) • h x)

include shift_h

theorem normalized_shift : normalizedHom qx qy phi sy h Mark I surjY kerY faithY sx = sy ^ eps := by
  apply faithY
  intro y
  obtain ⟨x, rfl⟩ := h.surjective y
  change corrected qx qy phi sy h Mark I surjY kerY faithY sx • h x = _
  rw [(corrected_spec qx qy phi sy h Mark I surjY kerY faithY sx).2, shift_h]

omit shift_h
include faithX

theorem normalized_injective : Function.Injective (normalizedHom qx qy phi sy h Mark I surjY kerY faithY) := by
  intro a b hab
  change corrected qx qy phi sy h Mark I surjY kerY faithY a = corrected qx qy phi sy h Mark I surjY kerY faithY b at hab
  apply faithX
  intro x
  apply h.injective
  rw [← (corrected_spec qx qy phi sy h Mark I surjY kerY faithY a).2,
      ← (corrected_spec qx qy phi sy h Mark I surjY kerY faithY b).2, hab]

omit faithX
variable (surjX : Function.Surjective qx)
include surjX flip shift_h

theorem normalized_surjective : Function.Surjective (normalizedHom qx qy phi sy h Mark I surjY kerY faithY) := by
  let ψ := normalizedHom qx qy phi sy h Mark I surjY kerY faithY
  have hs : sy ∈ ψ.range := by
    rcases flip with rfl | rfl
    · exact ⟨sx, by simpa using normalized_shift qx qy phi sx sy h Mark I surjY kerY faithY 1 shift_h⟩
    · refine ⟨sx⁻¹, ?_⟩
      change (normalizedHom qx qy phi sy h Mark I surjY kerY faithY sx⁻¹) = sy
      rw [map_inv, normalized_shift qx qy phi sx sy h Mark I surjY kerY faithY (-1) shift_h]
      simp
  intro k
  obtain ⟨g, hg⟩ := (phi.surjective (qy k))
  obtain ⟨a, ha⟩ := surjX g
  have hclass : qy (ψ a) = qy k := by
    change qy (corrected qx qy phi sy h Mark I surjY kerY faithY a) = qy k
    rw [(corrected_spec qx qy phi sy h Mark I surjY kerY faithY a).1, ha, hg]
  have hd : k * (ψ a)⁻¹ ∈ Subgroup.zpowers sy := by
    rw [← kerY, MonoidHom.mem_ker]
    simp [hclass]
  have hpow : k * (ψ a)⁻¹ ∈ ψ.range :=
    Subgroup.zpowers_le.mpr hs hd
  have hmem : k ∈ ψ.range := by
    have := ψ.range.mul_mem hpow (MonoidHom.mem_range.mpr ⟨a, rfl⟩)
    simpa using this
  exact MonoidHom.mem_range.mp hmem

/-- The assembly is an isomorphism, and its quotient map is the given one. -/
noncomputable def normalizedEquiv : G ≃* H :=
  MulEquiv.ofBijective (normalizedHom qx qy phi sy h Mark I surjY kerY faithY)
    ⟨normalized_injective qx qy phi sy h Mark I surjY kerY faithX faithY,
      normalized_surjective qx qy phi sx sy h Mark I surjY kerY faithY eps flip shift_h surjX⟩

include faithX

theorem normalizedEquiv_spec (g : G) :
    qy (normalizedEquiv qx qy phi sx sy h Mark I surjY kerY faithX faithY eps flip shift_h surjX g) = phi (qx g) ∧
    ∀ x, normalizedEquiv qx qy phi sx sy h Mark I surjY kerY faithX faithY eps flip shift_h surjX g • h x = h (g • x) :=
  corrected_spec qx qy phi sy h Mark I surjY kerY faithY g

omit I surjY kerY faithX flip shift_h surjX in
/-- The shift sign is unique if the target shift has infinite order. -/
theorem sign_unique (eps₁ eps₂ : ℤ)
    (shift_inj : Function.Injective (fun j : ℤ => sy ^ j))
    (h₁ : ∀ x, h (sx • x) = sy ^ eps₁ • h x)
    (h₂ : ∀ x, h (sx • x) = sy ^ eps₂ • h x) : eps₁ = eps₂ := by
  apply shift_inj
  apply faithY
  intro y
  obtain ⟨x, rfl⟩ := h.surjective y
  exact (h₁ x).symm.trans (h₂ x)

omit faithX flip shift_h surjX

/-- Correcting any representative yields the same normalized element. -/
theorem corrected_independent (g : G) (k : H) (j : ℤ)
    (hj : ∀ x, ((sy ^ (-j)) * k) • h x = h (g • x)) :
    sy ^ (-j) * k = normalizedHom qx qy phi sy h Mark I surjY kerY faithY g := by
  apply corrected_unique h faithY g _ _ hj
  exact (corrected_spec qx qy phi sy h Mark I surjY kerY faithY g).2

omit surjY kerY

omit faithY in
/-- Any two marked maps differ by a unique power of the target shift. -/
theorem marked_maps_unique (f : X → Y) (hf : Mark f) :
    ∃! j : ℤ, f = fun x => sy ^ j • h x :=
  I.unique_shift f hf

/-- The integer correction itself is unique when the shift has infinite order. -/
theorem correction_exponent_unique (g : G) (k : H) (hk : qy k = phi (qx g))
    (shift_inj : Function.Injective (fun j : ℤ => sy ^ j)) :
    ∃! j : ℤ, ∀ x, ((sy ^ (-j)) * k) • h x = h (g • x) := by
  obtain ⟨j, hj⟩ := corrected_exists qx qy phi sy h Mark I g k hk
  refine ⟨j, hj, ?_⟩
  intro l hl
  have he : sy ^ (-l) * k = sy ^ (-j) * k := corrected_unique h faithY g _ _ hl hj
  have hp : sy ^ (-l) = sy ^ (-j) := mul_right_cancel he
  have := shift_inj hp
  omega

omit I faithY
include kerY

/-- Equal quotient classes give the same shift orbit on every point. -/
theorem equal_class_same_orbit (a b : H) (hab : qy a = qy b) (y : Y) :
    ∃ j : ℤ, b • y = (sy ^ j) • (a • y) := by
  have hm : b * a⁻¹ ∈ Subgroup.zpowers sy := by
    rw [← kerY, MonoidHom.mem_ker]
    simp [← hab]
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hm
  refine ⟨j, ?_⟩
  have he : b = sy ^ j * a := by rw [hj]; simp
  rw [he, mul_smul]

end Normalization

section OrbitActions
variable {G X Q : Type*} [Group G] [Group Q] [MulAction G X]

/-- Shift orbits, and preservation by group elements commuting with the shift. -/
theorem shiftOrbit_preserved (s : G) (central : ∀ g : G, Commute g s)
    (g : G) {x y : X} (hxy : (MulAction.orbitRel (Subgroup.zpowers s) X) x y) : (MulAction.orbitRel (Subgroup.zpowers s) X) (g • x) (g • y) := by
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at hxy ⊢
  obtain ⟨⟨a, ha⟩, he⟩ := hxy
  obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
  refine ⟨⟨s ^ j, Subgroup.mem_zpowers_iff.mpr ⟨j, rfl⟩⟩, ?_⟩
  simp only [Subgroup.smul_def] at he ⊢
  rw [← mul_smul, ← ((central g).zpow_right j).eq, mul_smul, he]

theorem shiftOrbit_kernel_fixes (s : G) (q : G →* Q)
    (ker : q.ker = Subgroup.zpowers s) :
    ∀ g ∈ q.ker, ∀ x : X, (MulAction.orbitRel (Subgroup.zpowers s) X) (g • x) x := by
  intro g hg x
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  exact ⟨⟨g, ker ▸ hg⟩, rfl⟩

/-- The point-orbit action, under the sole hypothesis that the subgroup
    preserves the chosen orbit relation. -/
def actionOnOrbits (r : Setoid X)
    (pres : ∀ g : G, ∀ ⦃x y⦄, r x y → r (g • x) (g • y)) :
    G →* Equiv.Perm (Quotient r) where
  toFun g :=
    { toFun := Quotient.map (fun x => g • x) (pres g)
      invFun := Quotient.map (fun x => g⁻¹ • x) (pres g⁻¹)
      left_inv := by intro z; induction z using Quotient.inductionOn with | _ x => simp
      right_inv := by intro z; induction z using Quotient.inductionOn with | _ x => simp }
  map_one' := by ext z; induction z using Quotient.inductionOn with | _ x => simp
  map_mul' := by intro a b; ext z; induction z using Quotient.inductionOn with | _ x => simp [mul_smul]

/-- A quotient group acts on shift orbits whenever its kernel fixes each
    orbit. This is derived rather than assumed as an action. -/
noncomputable def quotientOrbitAction (q : G →* Q) (surj : Function.Surjective q)
    (r : Setoid X) (pres : ∀ g : G, ∀ ⦃x y⦄, r x y → r (g • x) (g • y))
    (kernel_fixes : ∀ g ∈ q.ker, ∀ x, r (g • x) x) :
    Q →* Equiv.Perm (Quotient r) :=
  q.liftOfSurjective surj ⟨actionOnOrbits r pres, by
    intro g hg
    apply MonoidHom.mem_ker.mpr
    ext z
    induction z using Quotient.inductionOn with
    | _ x => exact Quotient.sound (kernel_fixes g hg x)⟩

theorem quotientOrbitAction_apply (q : G →* Q) (surj : Function.Surjective q)
    (r : Setoid X) (pres : ∀ g : G, ∀ ⦃x y⦄, r x y → r (g • x) (g • y))
    (kernel_fixes : ∀ g ∈ q.ker, ∀ x, r (g • x) x) (g : G) (x : X) :
    quotientOrbitAction q surj r pres kernel_fixes (q g) (Quotient.mk r x) =
      Quotient.mk r (g • x) := by
  have he := MonoidHom.liftOfRightInverse_comp_apply q (Function.surjInv surj)
    (Function.rightInverse_surjInv surj)
    ⟨actionOnOrbits r pres, by
      intro a ha
      apply MonoidHom.mem_ker.mpr
      ext z
      induction z using Quotient.inductionOn with
      | _ y => exact Quotient.sound (kernel_fixes a ha y)⟩ g
  change quotientOrbitAction q surj r pres kernel_fixes (q g) = actionOnOrbits r pres g at he
  rw [he]
  rfl

/-- Conjugacy on points induces equivariance of the quotient-group actions
    on orbit spaces. -/
theorem orbit_action_equivariant
    {H R Y : Type*} [Group H] [Group R] [MulAction H Y]
    (qx : G →* Q) (qy : H →* R) (sx : Function.Surjective qx)
    (sy : Function.Surjective qy) (phi : Q →* R) (psi : G →* H)
    (class_eq : ∀ g, qy (psi g) = phi (qx g))
    (rx : Setoid X) (ry : Setoid Y)
    (px : ∀ g : G, ∀ ⦃x y⦄, rx x y → rx (g • x) (g • y))
    (py : ∀ g : H, ∀ ⦃x y⦄, ry x y → ry (g • x) (g • y))
    (kx : ∀ g ∈ qx.ker, ∀ x, rx (g • x) x)
    (ky : ∀ g ∈ qy.ker, ∀ y, ry (g • y) y)
    (h : X → Y) (respects : ∀ ⦃x y⦄, rx x y → ry (h x) (h y))
    (intertwine : ∀ g x, h (g • x) = psi g • h x)
    (q : Q) (z : Quotient rx) :
    Quotient.map h respects (quotientOrbitAction qx sx rx px kx q z) =
      quotientOrbitAction qy sy ry py ky (phi q) (Quotient.map h respects z) := by
  obtain ⟨g, rfl⟩ := sx q
  induction z using Quotient.inductionOn with
  | _ x =>
    rw [quotientOrbitAction_apply, Quotient.map_mk, Quotient.map_mk,
      ← class_eq g, quotientOrbitAction_apply, intertwine]

/-- A flip-intertwining bijection takes shift orbits to shift orbits. -/
theorem flip_respects_shift_orbits
    {H Y : Type*} [Group H] [MulAction H Y]
    (sx : G) (sy : H) (eps : ℤ) (h : X → Y)
    (flip : ∀ x, h (sx • x) = sy ^ eps • h x) :
    ∀ ⦃x y⦄, (MulAction.orbitRel (Subgroup.zpowers sx) X) x y →
      (MulAction.orbitRel (Subgroup.zpowers sy) Y) (h x) (h y) := by
  have power : ∀ n : ℤ, ∀ x, h (sx ^ n • x) = (sy ^ eps) ^ n • h x := by
    intro n
    induction n using Int.induction_on with
    | zero => intro x; simp
    | succ n hn =>
      intro x
      rw [zpow_add, zpow_one, mul_smul, hn, flip, zpow_add, zpow_one, mul_smul]
    | pred n hn =>
      intro x
      have f_inv : ∀ x, h (sx⁻¹ • x) = (sy ^ eps)⁻¹ • h x := by
        intro x
        have hh := flip (sx⁻¹ • x)
        simp only [smul_inv_smul] at hh
        have hh' := congrArg (fun y => (sy ^ eps)⁻¹ • y) hh
        simpa using hh'.symm
      rw [zpow_sub, zpow_one, mul_smul, hn, f_inv, zpow_sub, zpow_one, mul_smul]
  intro x y hxy
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at hxy ⊢
  obtain ⟨⟨a, ha⟩, he⟩ := hxy
  obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
  simp only [Subgroup.smul_def] at he
  refine ⟨⟨(sy ^ eps) ^ j, ?_⟩, ?_⟩
  · exact Subgroup.zpow_mem (Subgroup.zpowers sy)
      (Subgroup.mem_zpowers_iff.mpr ⟨eps, rfl⟩) j
  · simp only [Subgroup.smul_def]
    rw [← power, he]

end OrbitActions

section Derived
variable {G A : Type*} [Group G]

/-- A character that is injective on the shift subgroup makes that subgroup
    disjoint from the ambient commutator group. -/
theorem commutator_disjoint_of_character {C : Subgroup G} [CommGroup A]
    (chi : G →* A) (hC : ∀ c ∈ C, chi c = 1 → c = 1) :
    Disjoint (commutator G) C := by
  apply Subgroup.disjoint_def.mpr
  intro g hg hc
  apply hC g hc
  exact MonoidHom.mem_ker.mp (Abelianization.commutator_subset_ker chi hg)

/-- Positive derived levels lie inside the first derived group. -/
theorem derived_disjoint_of_character {C : Subgroup G} [CommGroup A]
    (chi : G →* A) (hC : ∀ c ∈ C, chi c = 1 → c = 1) (n : ℕ) :
    Disjoint (derivedSeries G (n + 1)) C := by
  apply Disjoint.mono_left _ (commutator_disjoint_of_character chi hC)
  rw [← derivedSeries_one]
  exact derivedSeries_antitone G (show 1 ≤ n + 1 by omega)

/-- A positive derived subgroup of any subgroup of the ambient group maps
    into the ambient commutator. This covers derived levels of finite-index
    subgroups without confusing their internal and ambient derived series. -/
theorem subgroup_derived_le_ambient_commutator (H : Subgroup G) (n : ℕ) :
    (derivedSeries H (n + 1)).map H.subtype ≤ commutator G := by
  have hle : derivedSeries H (n + 1) ≤ commutator H := by
    rw [← derivedSeries_one]
    exact derivedSeries_antitone H (show 1 ≤ n + 1 by omega)
  calc
    (derivedSeries H (n + 1)).map H.subtype ≤ (commutator H).map H.subtype := Subgroup.map_mono hle
    _ = ⁅H, H⁆ := Subgroup.map_subtype_commutator H
    _ ≤ ⁅(⊤ : Subgroup G), ⊤⁆ := Subgroup.commutator_mono le_top le_top
    _ = commutator G := (commutator_def G).symm

/-- Agreement modulo a central subgroup is exact on any subgroup disjoint
    from it. This is the derived-subgroup corollary's algebraic step. -/
theorem exact_of_equal_class [Group A] (q : G →* A) (K : Subgroup G)
    (disj : Disjoint K q.ker) {a b : G} (ha : a ∈ K) (hb : b ∈ K)
    (hab : q a = q b) : a = b := by
  have hd : a * b⁻¹ ∈ q.ker := by
    apply MonoidHom.mem_ker.mpr
    simp [hab]
  have h1 : a * b⁻¹ = 1 := Subgroup.disjoint_def.mp disj (K.mul_mem ha (K.inv_mem hb)) hd
  exact mul_inv_eq_one.mp h1

/-- The canonical first-isomorphism identification of a subgroup quotient
    with its image in the ambient quotient; no center-disjointness is needed. -/
noncomputable def subgroupQuotientEquivImage [Group A] (q : G →* A)
    (K : Subgroup G) : K ⧸ (q.comp K.subtype).ker ≃* (q.comp K.subtype).range :=
  QuotientGroup.quotientKerEquivRange (q.comp K.subtype)

/-- Its kernel consists exactly of the subgroup's intersection with the
    ambient shift kernel. -/
theorem subgroup_restriction_kernel [Group A] (q : G →* A) (K : Subgroup G)
    (k : K) : k ∈ (q.comp K.subtype).ker ↔ (k : G) ∈ q.ker := by
  simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.subtype_apply]

/-- A subgroup disjoint from the shift kernel embeds in the quotient, with
    image exactly the subgroup image. -/
noncomputable def subgroupImageEquiv [Group A] (q : G →* A) (K : Subgroup G)
    (disj : Disjoint K q.ker) : K ≃* K.map q := by
  let f : K →* K.map q := (q.comp K.subtype).codRestrict (K.map q)
    (fun k => Subgroup.mem_map_of_mem q k.property)
  apply MulEquiv.ofBijective f
  constructor
  · intro a b he
    apply Subtype.ext
    exact exact_of_equal_class q K disj a.property b.property (congrArg Subtype.val he)
  · intro z
    obtain ⟨x, hx, he⟩ := Subgroup.mem_map.mp z.property
    refine ⟨⟨x, hx⟩, ?_⟩
    apply Subtype.ext
    exact he

/-- If a homeomorphism conjugates the ambient groups and two derived
    subgroup elements have the same quotient class, the equality is exact. -/
theorem exact_conjugacy_of_derived [Group A] (q : G →* A)
    (C : Subgroup G) (ker : q.ker = C) (disj : Disjoint (commutator G) C)
    {a b : G} (ha : a ∈ commutator G) (hb : b ∈ commutator G)
    (classes : q a = q b) : a = b := by
  apply exact_of_equal_class q (commutator G) ?_ ha hb classes
  simpa [ker] using disj

end Derived

section DenseExtension
variable {X Y G : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [T2Space Y]

/-- If an independently constructed ambient homeomorphism agrees with the
    marked bijection on the invariant subsets, exact intertwining extends
    globally by density. `ambientF` and its agreement are the separate
    quantitative/topological extension obligation. -/
theorem assembled_global_intertwining [Group G] {H : Type*} [Group H]
    (Xnd : Set X) (Ynd : Set Y) (dense : Dense Xnd)
    (ρx : G →* Homeomorph X X) (ρy : H →* Homeomorph Y Y)
    (invX : ∀ g x, x ∈ Xnd → ρx g x ∈ Xnd)
    (h : Xnd ≃ Ynd) (F : X ≃ₜ Y)
    (agrees : ∀ x : Xnd, F x.val = (h x).val)
    (ψ : G →* H)
    (exact_nd : ∀ g (x : Xnd),
      (h ⟨ρx g x.val, invX g x.val x.property⟩).val = ρy (ψ g) (h x).val) :
    ∀ g x, F (ρx g x) = ρy (ψ g) (F x) := by
  intro g
  have he : ((F : X → Y) ∘ (ρx g : X → X)) =
      ((ρy (ψ g) : Y → Y) ∘ (F : X → Y)) :=
    (denseRange_subtype_val.mpr dense).equalizer
      (F.continuous_toFun.comp (ρx g).continuous_toFun)
      ((ρy (ψ g)).continuous_toFun.comp F.continuous_toFun) (by
        funext x
        change F (ρx g x.val) = ρy (ψ g) (F x.val)
        rw [agrees ⟨ρx g x.val, invX g x.val x.property⟩, agrees x]
        exact exact_nd g x)
  exact fun x => congrFun he x

/-- Continuous maps into a Hausdorff space agreeing on a dense subset agree
    everywhere. This is the only topological step needed after an ambient
    extension has independently been constructed. -/
theorem extend_intertwining (S : Set X) (dense : Dense S)
    (F : X → Y) (g : X → X) (k : Y → Y)
    (cF : Continuous F) (cg : Continuous g) (ck : Continuous k)
    (onS : ∀ x ∈ S, F (g x) = k (F x)) :
    ∀ x, F (g x) = k (F x) := by
  have he : (F ∘ g) = (k ∘ F) :=
    (denseRange_subtype_val.mpr dense).equalizer (cF.comp cg) (ck.comp cF) (by
      funext x
      exact onS x.val x.property)
  exact fun x => congrFun he x

/-- Restriction to a dense invariant subset is faithful for any faithfully
    represented group of homeomorphisms. -/
theorem faithful_of_dense [Group G] (ρ : G →* Homeomorph X X) [T2Space X]
    (inj : Function.Injective ρ) (S : Set X) (dense : Dense S) :
    ∀ a b, (∀ x ∈ S, ρ a x = ρ b x) → a = b := by
  intro a b hab
  apply inj
  apply Homeomorph.ext
  intro x
  have he : (ρ a : X → X) = ρ b :=
    (denseRange_subtype_val.mpr dense).equalizer (ρ a).continuous_toFun
      (ρ b).continuous_toFun (by funext z; exact hab z.val z.property)
  exact congrFun he x

end DenseExtension
#print axioms SpatialGlue.corrected_rep
#print axioms SpatialGlue.correction_exponent_unique
#print axioms SpatialGlue.normalizedEquiv
#print axioms SpatialGlue.normalizedEquiv_spec
#print axioms SpatialGlue.shiftOrbit_preserved
#print axioms SpatialGlue.flip_respects_shift_orbits
#print axioms SpatialGlue.orbit_action_equivariant
#print axioms SpatialGlue.subgroup_derived_le_ambient_commutator
#print axioms SpatialGlue.commutator_disjoint_of_character
#print axioms SpatialGlue.subgroupQuotientEquivImage
#print axioms SpatialGlue.subgroup_restriction_kernel
#print axioms SpatialGlue.subgroupImageEquiv
#print axioms SpatialGlue.exact_conjugacy_of_derived
#print axioms SpatialGlue.faithful_of_dense
#print axioms SpatialGlue.assembled_global_intertwining

end SpatialGlue
