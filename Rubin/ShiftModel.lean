import Mathlib

/-! A concrete two-sided symbolic model. BB refers to K. A. Brix and C. Bruce,
*Automorphism groups of mixing shifts of finite type*, arXiv:2611.30772v1. -/

open Set
open SymbolicDynamics
open SymbolicDynamics.FullShift

namespace ShiftModel

variable {A : Type*} [TopologicalSpace A]

abbrev Subshift (A : Type*) [TopologicalSpace A] := SymbolicDynamics.FullShift.Subshift A ℤ
abbrev Point (X : Subshift A) := X.carrier

/-- A closed subshift over a finite discrete alphabet is compact. -/
theorem point_compact [Finite A] [DiscreteTopology A] (X : Subshift A) :
    CompactSpace (Point X) := by
  exact isCompact_iff_compactSpace.mp X.isClosed.isCompact

/-- Translation by any integer, restricted to a two-sided subshift. -/
def translate (X : Subshift A) (n : ℤ) : Point X ≃ₜ Point X where
  toFun x := ⟨shift n x.1, X.mapsTo n x.2⟩
  invFun x := ⟨shift (-n) x.1, X.mapsTo (-n) x.2⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    simp [shift]
  right_inv x := by
    apply Subtype.ext
    funext i
    simp [shift]
  continuous_toFun := (continuous_shift n).comp continuous_subtype_val |>.subtype_mk _
  continuous_invFun := (continuous_shift (-n)).comp continuous_subtype_val |>.subtype_mk _

@[simp] theorem translate_apply (X : Subshift A) (n i : ℤ) (x : Point X) :
    (translate X n x).1 i = x.1 (n + i) := rfl

@[simp] theorem translate_zero (X : Subshift A) : translate X 0 = 1 := by
  ext x i
  simp

@[simp] theorem translate_neg (X : Subshift A) (n : ℤ) :
    translate X (-n) = (translate X n)⁻¹ := by
  ext x i
  rfl

@[simp] theorem translate_add (X : Subshift A) (m n : ℤ) :
    translate X (m + n) = translate X m * translate X n := by
  ext x i
  simp [add_comm, add_left_comm]

abbrev sigma (X : Subshift A) := translate X 1

/-- Topological mixing for positive iterates. -/
def Mixing (X : Subshift A) : Prop :=
  ∀ U V : Set (Point X), IsOpen U → IsOpen V → U.Nonempty → V.Nonempty →
    ∃ N : ℕ, ∀ n ≥ N, ∃ x ∈ U, (translate X (n : ℤ)) x ∈ V

/-- Finite forbidden patterns on arbitrary finite supports. -/
def FiniteType (X : Subshift A) [Inhabited A] [DiscreteTopology A] : Prop :=
  ∃ F : Set (Pattern A ℤ), F.Finite ∧ X = SymbolicDynamics.FullShift.Subshift.ofForbidden F

def Nontrivial (X : Subshift A) : Prop := ∃ x y : Point X, x ≠ y

def Orbit (X : Subshift A) (x : Point X) : Set (Point X) :=
  Set.range (fun n : ℤ => translate X n x)

def Nondense (X : Subshift A) : Set (Point X) := {x | ¬ Dense (Orbit X x)}

def Periodic (X : Subshift A) (x : Point X) : Prop :=
  ∃ n : ℕ, 0 < n ∧ translate X (n : ℤ) x = x

def LeastPeriod (X : Subshift A) (x : Point X) (n : ℕ) : Prop :=
  0 < n ∧ translate X (n : ℤ) x = x ∧
    ∀ m : ℕ, 0 < m → m < n → translate X (m : ℤ) x ≠ x

def PeriodAtMost (X : Subshift A) (T : ℕ) : Set (Point X) :=
  {x | ∃ n, n ≤ T ∧ LeastPeriod X x n}

def OrbitsOfPeriod (X : Subshift A) (n : ℕ) : Set (Set (Point X)) :=
  {o | ∃ x, LeastPeriod X x n ∧ o = Orbit X x}

noncomputable def orbitCount (X : Subshift A) (n : ℕ) : ℕ :=
  Nat.card (OrbitsOfPeriod X n)

/-- The automorphism group, as the centralizer in the group of homeomorphisms. -/
def Aut (X : Subshift A) : Subgroup (Point X ≃ₜ Point X) :=
  Subgroup.centralizer {sigma X}



theorem translate_eq_zpow (X : Subshift A) (n : ℤ) :
    translate X n = sigma X ^ n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [translate_add, ih, zpow_add, zpow_one]
  | pred n ih =>
    have h : - (n : ℤ) - 1 = - (n : ℤ) + (-1) := by omega
    rw [h, translate_add, ih, zpow_add]
    simp [translate_neg, sigma]

def shiftAut (X : Subshift A) : Aut X :=
  ⟨sigma X, Subgroup.mem_centralizer_singleton_iff.mpr rfl⟩

def CyclicShift (X : Subshift A) : Subgroup (Aut X) := Subgroup.zpowers (shiftAut X)

theorem aut_commutes_translate (X : Subshift A) (g : Aut X) (n : ℤ) :
    (g : Point X ≃ₜ Point X) * translate X n =
      translate X n * (g : Point X ≃ₜ Point X) := by
  rw [translate_eq_zpow]
  exact (Commute.zpow_right (Subgroup.mem_centralizer_singleton_iff.mp g.2) n)

theorem aut_translate_apply (X : Subshift A) (g : Aut X) (n : ℤ) (x : Point X) :
    g.1 (translate X n x) = translate X n (g.1 x) := by
  exact DFunLike.congr_fun (aut_commutes_translate X g n) x

theorem cyclicShift_le_center (X : Subshift A) :
    CyclicShift X ≤ Subgroup.center (Aut X) := by
  intro z hz
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
  apply Subgroup.mem_center_iff.mpr
  intro g
  apply Subtype.ext
  change g.1 * ((sigma X) ^ n) = ((sigma X) ^ n) * g.1
  rw [← translate_eq_zpow]
  exact aut_commutes_translate X g n

instance cyclicShift_normal (X : Subshift A) : (CyclicShift X).Normal :=
  Subgroup.normal_of_le_center (cyclicShift_le_center X)

/-- Saturation by all shift powers, whose central quotient is the group in the statement. -/
def Saturation (X : Subshift A) (G : Subgroup (Aut X)) : Subgroup (Aut X) :=
  G ⊔ CyclicShift X

abbrev CentralQuotient (X : Subshift A) := Aut X ⧸ CyclicShift X

def Bar (X : Subshift A) (G : Subgroup (Aut X)) : Subgroup (CentralQuotient X) :=
  G.map (QuotientGroup.mk' (CyclicShift X))

/-- The canonical first-isomorphism theorem identifies G/(G ∩ C) with its image. -/
noncomputable def barEquivQuotient (X : Subshift A) (G : Subgroup (Aut X)) :
    G ⧸ (CyclicShift X).subgroupOf G ≃* Bar X G := by
  let f := (QuotientGroup.mk' (CyclicShift X)).comp G.subtype
  have hk : f.ker = (CyclicShift X).subgroupOf G := by
    ext g
    change QuotientGroup.mk' (CyclicShift X) g.1 = 1 ↔ g.1 ∈ CyclicShift X
    exact QuotientGroup.eq_one_iff (N := CyclicShift X) g.1
  have hr : f.range = Bar X G := by
    simp [f, MonoidHom.range_comp, Bar]
  exact (QuotientGroup.quotientMulEquivOfEq hk.symm).trans
    ((QuotientGroup.quotientKerEquivRange f).trans (MulEquiv.subgroupCongr hr))

/-- Agreement on a dense set suffices for equality of automorphisms. -/
theorem aut_eq_of_dense [T2Space A] (X : Subshift A) (D : Set (Point X))
    (hD : Dense D) (g h : Aut X) (hgh : ∀ x ∈ D, g.1 x = h.1 x) : g = h := by
  apply Subtype.ext
  apply Homeomorph.ext
  intro x
  have hc : IsClosed {x | g.1 x = h.1 x} :=
    isClosed_eq g.1.continuous h.1.continuous
  have hs : D ⊆ {x | g.1 x = h.1 x} := hgh
  have := closure_minimal hs hc
  rw [hD.closure_eq] at this
  exact this (Set.mem_univ x)

/-- Every translate of a dense-orbit point also has dense orbit. -/
theorem orbit_translate (X : Subshift A) (x : Point X) (k : ℤ) :
    Orbit X (translate X k x) = Orbit X x := by
  ext y
  constructor
  · rintro ⟨n, rfl⟩
    refine ⟨n + k, ?_⟩
    change translate X (n + k) x = translate X n (translate X k x)
    rw [translate_add, Homeomorph.mul_apply]
  · rintro ⟨n, rfl⟩
    refine ⟨n - k, ?_⟩
    change translate X (n - k) (translate X k x) = translate X n x
    have heq := DFunLike.congr_fun (translate_add X (n - k) k) x
    simp only [Homeomorph.mul_apply] at heq
    have : n - k + k = n := by omega
    simpa [this] using heq.symm

/-- One dense orbit implies a dense set of dense-orbit points. -/
theorem dense_denseOrbit_of_exists (X : Subshift A)
    (x : Point X) (hx : Dense (Orbit X x)) :
    Dense {y : Point X | Dense (Orbit X y)} := by
  apply Dense.mono _ hx
  rintro y ⟨n, rfl⟩
  simpa [orbit_translate] using hx

/-- If a commuting homeomorphism fixes a dense-orbit point, it is the identity. -/
theorem aut_eq_one_of_dense_orbit_fixed [T2Space A] (X : Subshift A)
    (g : Aut X) (x : Point X) (hd : Dense (Orbit X x)) (hx : g.1 x = x) : g = 1 := by
  apply aut_eq_of_dense X (Orbit X x) hd g 1
  rintro y ⟨n, rfl⟩
  change g.1 (translate X n x) = translate X n x
  rw [aut_translate_apply, hx]

/-- A dense set of dense-orbit points forbids nontrivial local movement. -/
theorem aut_eq_one_of_fixes_open [T2Space A] (X : Subshift A)
    (hd : Dense {x : Point X | Dense (Orbit X x)}) (g : Aut X)
    (U : Set (Point X)) (hU : IsOpen U) (hne : U.Nonempty)
    (hfix : ∀ x ∈ U, g.1 x = x) : g = 1 := by
  obtain ⟨x, hxU, hxd⟩ := hd.inter_open_nonempty U hU hne
  exact aut_eq_one_of_dense_orbit_fixed X g x hxd (hfix x hxU)


section Statements
variable {B : Type*} [TopologicalSpace B]

def Subsystem (V X : Subshift A) : Prop := V.carrier ⊆ X.carrier

def ProperSubsystem (V X : Subshift A) : Prop :=
  Subsystem V X ∧ V.carrier ≠ X.carrier

def includePoint {V X : Subshift A} (h : Subsystem V X) (x : Point V) : Point X :=
  ⟨x.1, h x.2⟩

/-- A symbolic embedding: continuous, injective, and shift commuting. -/
structure Embedding (V : Subshift A) (X : Subshift B) where
  toFun : Point V → Point X
  continuous : Continuous toFun
  injective : Function.Injective toFun
  commutes : ∀ x, toFun (sigma V x) = sigma X (toFun x)

/-- Condition (A), quantifying over all embeddings of the finite alternating groups. -/
def ContainsLargeAlternating (X : Subshift A) (G : Subgroup (Aut X)) : Prop :=
  ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ f : alternatingGroup (Fin m) →* Aut X,
    Function.Injective f → ∀ a, f a ∈ G

/-- Condition (E), including finite-index subgroups of G, not just G itself. -/
def ExtensionProperty (X : Subshift A) (G : Subgroup (Aut X)) : Prop :=
  ∀ L : Subgroup G, L.FiniteIndex → ∀ W : Subshift A, ProperSubsystem W X →
    ∃ T : ℕ, ∀ V : Subshift A, ∀ hVX : Subsystem V X,
      Subsystem V W → ∀ f : Embedding V X,
      (∀ x : Point V, includePoint hVX x ∈ PeriodAtMost X T →
        f.toFun x = includePoint hVX x) →
      ∃ g : L, ∀ x : Point V, (g.1.1).1 (includePoint hVX x) = f.toFun x

/-- The normalizer can exceed the flip group if the shift has finite order. -/
def ShiftNormalizer (X : Subshift A) : Subgroup (Point X ≃ₜ Point X) :=
  Subgroup.normalizer (Subgroup.zpowers (sigma X) : Set (Point X ≃ₜ Point X))

/-- The group of homeomorphisms conjugating the shift to itself or its inverse. -/
def FlipGroup (X : Subshift A) : Subgroup (Point X ≃ₜ Point X) where
  carrier := {f | f * sigma X = sigma X * f ∨ f * sigma X = (sigma X)⁻¹ * f}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · left
      calc
        (a * b) * sigma X = a * (b * sigma X) := by simp [mul_assoc]
        _ = a * (sigma X * b) := by rw [hb]
        _ = (a * sigma X) * b := by simp [mul_assoc]
        _ = sigma X * (a * b) := by rw [ha]; simp [mul_assoc]
    · right
      have ha' : a * (sigma X)⁻¹ = (sigma X)⁻¹ * a := (show Commute a (sigma X) from ha).inv_right
      calc
        (a * b) * sigma X = a * (b * sigma X) := by simp [mul_assoc]
        _ = a * ((sigma X)⁻¹ * b) := by rw [hb]
        _ = (a * (sigma X)⁻¹) * b := by simp [mul_assoc]
        _ = (sigma X)⁻¹ * (a * b) := by rw [ha']; simp [mul_assoc]
    · right
      calc
        (a * b) * sigma X = a * (b * sigma X) := by simp [mul_assoc]
        _ = a * (sigma X * b) := by rw [hb]
        _ = (a * sigma X) * b := by simp [mul_assoc]
        _ = (sigma X)⁻¹ * (a * b) := by rw [ha]; simp [mul_assoc]
    · left
      have ha' : a * (sigma X)⁻¹ = sigma X * a := by
        have hc := congrArg (fun z : Point X ≃ₜ Point X => (sigma X) * z * (sigma X)⁻¹) ha
        simpa [mul_assoc] using hc.symm
      calc
        (a * b) * sigma X = a * (b * sigma X) := by simp [mul_assoc]
        _ = a * ((sigma X)⁻¹ * b) := by rw [hb]
        _ = (a * (sigma X)⁻¹) * b := by simp [mul_assoc]
        _ = sigma X * (a * b) := by rw [ha']; simp [mul_assoc]
  inv_mem' := by
    intro a ha
    rcases ha with ha | ha
    · left
      exact (show Commute a (sigma X) from ha).inv_left
    · right
      have hc := congrArg (fun z : Point X ≃ₜ Point X => z⁻¹) ha
      simpa only [mul_inv_rev, inv_inv] using hc.symm


/-- An explicit sign, not an arbitrary integral shift power. -/
def FlipWithSign (X : Subshift A) (Y : Subshift B)
    (F : Point X ≃ₜ Point Y) (ε : ℤ) : Prop :=
  (ε = 1 ∨ ε = -1) ∧ ∀ x, F (sigma X x) = translate Y ε (F x)

def IsFlip (X : Subshift A) (Y : Subshift B) (F : Point X ≃ₜ Point Y) : Prop :=
  ∃ ε, FlipWithSign X Y F ε

theorem mem_flipGroup_iff (X : Subshift A) (F : Point X ≃ₜ Point X) :
    F ∈ FlipGroup X ↔ IsFlip X X F := by
  constructor
  · intro h
    change F * sigma X = sigma X * F ∨ F * sigma X = (sigma X)⁻¹ * F at h
    rcases h with h | h
    · refine ⟨1, Or.inl rfl, ?_⟩
      intro x
      exact DFunLike.congr_fun h x
    · refine ⟨-1, Or.inr rfl, ?_⟩
      intro x
      simpa [sigma, translate_neg] using DFunLike.congr_fun h x
  · rintro ⟨ε, hε, hf⟩
    change F * sigma X = sigma X * F ∨ F * sigma X = (sigma X)⁻¹ * F
    rcases hε with rfl | rfl
    · left
      apply Homeomorph.ext
      intro x
      exact hf x
    · right
      apply Homeomorph.ext
      intro x
      simpa [sigma, translate_neg] using hf x

/-- Conjugation of a self-homeomorphism by F, represented in the target. -/
def conjugate {X : Subshift A} {Y : Subshift B} (F : Point X ≃ₜ Point Y) (g : Point X ≃ₜ Point X) : Point Y ≃ₜ Point Y :=
  F.symm.trans (g.trans F)

/-- This is the desired quotient implementation relation, not an assumed theorem. -/
def Implements (X : Subshift A) (Y : Subshift B)
    (GX : Subgroup (Aut X)) (GY : Subgroup (Aut Y))
    (φ : Bar X GX ≃* Bar Y GY) (F : Point X ≃ₜ Point Y) : Prop :=
  (∀ g : Aut X, g ∈ Saturation X GX ↔
    ∃ k : Aut Y, k ∈ Saturation Y GY ∧ k.1 = conjugate F g.1) ∧
  (∀ k : Aut Y, k ∈ Saturation Y GY →
    ∃ g : Aut X, g ∈ Saturation X GX ∧ k.1 = conjugate F g.1) ∧
  (∀ g : Aut X, g ∈ Saturation X GX →
    ∀ k : Aut Y, k.1 = conjugate F g.1 →
    ∀ p : Bar X GX, ∀ q : Bar Y GY,
      p.1 = QuotientGroup.mk' (CyclicShift X) g →
      q.1 = QuotientGroup.mk' (CyclicShift Y) k → φ p = q)

/-- Full main statement as a proposition. No reconstruction result is postulated. -/
def MainStatement (X : Subshift A) (Y : Subshift B)
    (GX : Subgroup (Aut X)) (GY : Subgroup (Aut Y)) : Prop :=
  ∀ φ : Bar X GX ≃* Bar Y GY,
    ∃ F : Point X ≃ₜ Point Y,
      IsFlip X Y F ∧ Implements X Y GX GY φ F ∧
      (∀ ε δ, FlipWithSign X Y F ε → FlipWithSign X Y F δ → ε = δ) ∧
      (∀ F' : Point X ≃ₜ Point Y,
        IsFlip X Y F' → Implements X Y GX GY φ F' →
        ∃ n : ℤ, ∀ x, F' x = translate Y n (F x))

/-- Implementation on finite-index quotient subgroups, with both existence directions. -/
def ImplementsQuotient (X : Subshift A) (Y : Subshift B)
    (GX : Subgroup (CentralQuotient X)) (GY : Subgroup (CentralQuotient Y))
    (φ : GX ≃* GY) (F : Point X ≃ₜ Point Y) : Prop :=
  (∀ g : Aut X, ∀ p : GX, p.1 = QuotientGroup.mk' (CyclicShift X) g →
    ∃ k : Aut Y, ∃ q : GY, k.1 = conjugate F g.1 ∧
      q.1 = QuotientGroup.mk' (CyclicShift Y) k ∧ φ p = q) ∧
  (∀ k : Aut Y, ∀ q : GY, q.1 = QuotientGroup.mk' (CyclicShift Y) k →
    ∃ g : Aut X, ∃ p : GX, k.1 = conjugate F g.1 ∧
      p.1 = QuotientGroup.mk' (CyclicShift X) g ∧ φ p = q)

/-- Corollary (1), expressed directly for finite-index subgroups of central quotients. -/
def QuotientCommensuratorConclusion (X : Subshift A) (Y : Subshift B) : Prop :=
  ∀ GX : Subgroup (CentralQuotient X), GX.FiniteIndex →
  ∀ GY : Subgroup (CentralQuotient Y), GY.FiniteIndex →
  ∀ φ : GX ≃* GY, ∃ F : Point X ≃ₜ Point Y,
    IsFlip X Y F ∧ ImplementsQuotient X Y GX GY φ F ∧
    (∀ F' : Point X ≃ₜ Point Y, IsFlip X Y F' →
      ImplementsQuotient X Y GX GY φ F' →
      ∃ n : ℤ, ∀ x, F' x = translate Y n (F x))

/-- Corollary (2), with the derived series taken inside each finite-index H. -/
def DerivedCommensuratorConclusion (X : Subshift A) (Y : Subshift B) : Prop :=
  ∀ HX : Subgroup (Aut X), HX.FiniteIndex →
  ∀ HY : Subgroup (Aut Y), HY.FiniteIndex →
  ∀ r s : ℕ, 1 ≤ r → 1 ≤ s →
  ∀ KX : Subgroup (derivedSeries HX r), KX.FiniteIndex →
  ∀ KY : Subgroup (derivedSeries HY s), KY.FiniteIndex →
  ∀ φ : KX ≃* KY, ∃ F : Point X ≃ₜ Point Y,
    IsFlip X Y F ∧
    (∀ k : KX, (φ k).1.1.1.1 = conjugate F k.1.1.1.1) ∧
    (∀ F' : Point X ≃ₜ Point Y, IsFlip X Y F' →
      (∀ k : KX, (φ k).1.1.1.1 = conjugate F' k.1.1.1.1) →
      ∃ n : ℤ, ∀ x, F' x = translate Y n (F x))

/-- The conclusion of the requested theorem, stated as an implication. -/
def ReconstructionConjecture [Finite A] [Inhabited A] [DiscreteTopology A]
    [Finite B] [Inhabited B] [DiscreteTopology B]
    (X : Subshift A) (Y : Subshift B) (GX : Subgroup (Aut X))
    (GY : Subgroup (Aut Y)) : Prop :=
  Mixing X → Mixing Y → FiniteType X → FiniteType Y → Nontrivial X → Nontrivial Y →
  ContainsLargeAlternating X GX → ContainsLargeAlternating Y GY →
  ExtensionProperty X GX → ExtensionProperty Y GY → MainStatement X Y GX GY


theorem aut_preserves_leastPeriod (X : Subshift A) (g : Aut X)
    (x : Point X) (n : ℕ) (h : LeastPeriod X x n) :
    LeastPeriod X (g.1 x) n := by
  refine ⟨h.1, ?_, ?_⟩
  · rw [← aut_translate_apply, h.2.1]
  · intro m hm hmn hfix
    apply h.2.2 m hm hmn
    apply g.1.injective
    rw [aut_translate_apply, hfix]

theorem aut_maps_orbit (X : Subshift A) (g : Aut X) (x : Point X) :
    g.1 '' Orbit X x = Orbit X (g.1 x) := by
  ext y
  constructor
  · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
    exact ⟨n, (aut_translate_apply X g n x).symm⟩
  · rintro ⟨n, rfl⟩
    exact ⟨translate X n x, ⟨n, rfl⟩, aut_translate_apply X g n x⟩

/-- A periodic point has a finite two-sided orbit. -/
theorem orbit_finite_of_periodic (X : Subshift A) (x : Point X)
    (hx : Periodic X x) : (Orbit X x).Finite := by
  obtain ⟨n, hn, hfix⟩ := hx
  have hnz : (n : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hpos : (0 : ℤ) < n := by exact_mod_cast hn
  have hmul : ∀ k : ℤ, translate X ((n : ℤ) * k) x = x := by
    intro k
    induction k using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [mul_add, mul_one, translate_add, Homeomorph.mul_apply, hfix]
      exact ih
    | pred k ih =>
      have hs : (n : ℤ) * (- (k : ℤ) - 1) = (n : ℤ) * (- (k : ℤ)) + -(n : ℤ) := by ring
      rw [hs, translate_add, Homeomorph.mul_apply]
      have hneg : translate X (-(n : ℤ)) x = x := by
        rw [translate_neg]
        exact (Homeomorph.symm_apply_eq (translate X (n : ℤ))).2 hfix.symm
      rw [hneg]
      exact ih
  let f : Fin n → Point X := fun i => translate X (i.val : ℤ) x
  apply (Set.finite_range f).subset
  rintro y ⟨j, rfl⟩
  let r := j % (n : ℤ)
  have hr0 : 0 ≤ r := Int.emod_nonneg j hnz
  have hrn : r < n := Int.emod_lt_of_pos j hpos
  let i : Fin n := ⟨r.toNat, by have := Int.toNat_of_nonneg hr0; omega⟩
  refine ⟨i, ?_⟩
  have hi : (i.val : ℤ) = r := Int.toNat_of_nonneg hr0
  change translate X (i.val : ℤ) x = translate X j x
  rw [hi]
  have hj : j = r + (n : ℤ) * (j / (n : ℤ)) := by
    dsimp [r]
    have := Int.mul_ediv_add_emod j (n : ℤ)
    omega
  rw [hj, translate_add, Homeomorph.mul_apply, hmul]

/-- On an infinite system periodic points have nondense orbits. -/
theorem periodic_nondense [T2Space A] (X : Subshift A) [Infinite (Point X)]
    (x : Point X) (hx : Periodic X x) : x ∈ Nondense X := by
  intro hd
  have hf := orbit_finite_of_periodic X x hx
  have hc := hf.isClosed
  have heq : Orbit X x = Set.univ := hc.closure_eq.symm.trans hd.closure_eq
  have : (Set.univ : Set (Point X)).Finite := heq ▸ hf
  exact Set.infinite_univ this

/-- Dense periodic points give a faithful action once periodic orbits are known nondense. -/
theorem nondense_action_faithful_of_periodic_dense [T2Space A] (X : Subshift A)
    (hper : Dense {x | Periodic X x})
    (hnd : ∀ x, Periodic X x → x ∈ Nondense X)
    (g h : Aut X) (heq : ∀ x ∈ Nondense X, g.1 x = h.1 x) : g = h := by
  apply aut_eq_of_dense X {x | Periodic X x} hper
  intro x hx
  exact heq x (hnd x hx)

/-- Faithfulness on nondense points follows from periodic density and infinitude. -/
theorem nondense_action_faithful [T2Space A] (X : Subshift A) [Infinite (Point X)]
    (hper : Dense {x | Periodic X x}) (g h : Aut X)
    (heq : ∀ x ∈ Nondense X, g.1 x = h.1 x) : g = h :=
  nondense_action_faithful_of_periodic_dense X hper (periodic_nondense X) g h heq

/-- BB Lemma 2.3: an irreducible SFT has a dense orbit.  This is the
mixing specialization, presented as an explicit unproved proposition. -/
def BBDenseOrbit [Finite A] [Inhabited A] [DiscreteTopology A] (X : Subshift A) : Prop :=
  Mixing X → FiniteType X → Nonempty (Point X) → ∃ x : Point X, Dense (Orbit X x)

/-- BB's dense-orbit input yields the no-local-movement statement. -/
theorem no_local_movement_of_BB [Finite A] [Inhabited A] [DiscreteTopology A]
    (X : Subshift A) (hb : BBDenseOrbit X) (hm : Mixing X) (hf : FiniteType X)
    (hn : Nonempty (Point X)) (g : Aut X) (U : Set (Point X))
    (hU : IsOpen U) (hne : U.Nonempty) (hfix : ∀ x ∈ U, g.1 x = x) : g = 1 := by
  obtain ⟨x, hx⟩ := hb hm hf hn
  exact aut_eq_one_of_fixes_open X (dense_denseOrbit_of_exists X x hx) g U hU hne hfix

/-- BB Lemma 2.3, only the periodic-density conclusion specialized to mixing SFTs.
This is a proposition to be proved or passed explicitly, not an axiom. -/
def BBPeriodicDensity [Finite A] [Inhabited A] [DiscreteTopology A] (X : Subshift A) : Prop :=
  Mixing X → FiniteType X → Dense {x | Periodic X x}

/-- BB Theorem 2.7 (Boyle–Krieger): long orbit preservation implies a shift power. -/
def BBLongOrbitCriterion [Finite A] [Inhabited A] [DiscreteTopology A]
    (X : Subshift A) : Prop :=
  Mixing X → FiniteType X → ∀ g : Aut X,
    (∃ N : ℕ, ∀ n ≥ N, ∀ x : Point X, LeastPeriod X x n →
      g.1 '' Orbit X x = Orbit X x) → g ∈ CyclicShift X

/-- BB Lemma 5.2: a flip preserving every sufficiently long periodic orbit is a shift power. -/
def BBLongOrbitFlipCriterion [Finite A] [Inhabited A] [DiscreteTopology A]
    (X : Subshift A) : Prop :=
  Mixing X → FiniteType X → Nontrivial X → ∀ F : Point X ≃ₜ Point X,
    IsFlip X X F →
    (∃ N : ℕ, ∀ n ≥ N, ∀ x : Point X, LeastPeriod X x n →
      F '' Orbit X x = Orbit X x) → ∃ j : ℤ, F = translate X j

/-- BB Lemma 2.11: the stronger finite-index extension interface, allowing any
short-point restriction already realized by an element of H. -/
def BBUniformExtension [Finite A] [Inhabited A] [DiscreteTopology A]
    (X : Subshift A) : Prop :=
  Mixing X → FiniteType X → Nontrivial X →
  ∀ H : Subgroup (Aut X), H.FiniteIndex →
  ∀ W : Subshift A, ProperSubsystem W X →
  ∃ T : ℕ, 1 ≤ T ∧ ∀ V : Subshift A, ∀ hVX : Subsystem V X,
    Subsystem V W → ∀ f : Embedding V X,
    (∃ k : H, ∀ x : Point V, includePoint hVX x ∈ PeriodAtMost X T →
      f.toFun x = k.1.1 (includePoint hVX x)) →
    ∃ k : H, ∀ x : Point V, k.1.1 (includePoint hVX x) = f.toFun x

/-- BB's finite-index extension interface implies (E) for the full group. -/
theorem extension_of_BB [Finite A] [Inhabited A] [DiscreteTopology A]
    (X : Subshift A) (hb : BBUniformExtension X) (hm : Mixing X)
    (hf : FiniteType X) (hn : Nontrivial X) : ExtensionProperty X ⊤ := by
  intro L hL W hW
  let H : Subgroup (Aut X) := L.map (Subgroup.subtype (⊤ : Subgroup (Aut X)))
  have hindex : H.FiniteIndex := by
    let : L.FiniteIndex := hL
    dsimp [H]
    apply Subgroup.FiniteIndex.map_of_surjective
    intro a
    exact ⟨⟨a, trivial⟩, rfl⟩
  obtain ⟨T, _, hT⟩ := hb hm hf hn H hindex W hW
  refine ⟨T, ?_⟩
  intro V hVX hVW f hfix
  have hshort : ∃ k : H, ∀ x : Point V, includePoint hVX x ∈ PeriodAtMost X T →
      f.toFun x = k.1.1 (includePoint hVX x) := by
    refine ⟨1, ?_⟩
    intro x hx
    exact hfix x hx
  obtain ⟨k, hk⟩ := hT V hVX hVW f hshort
  obtain ⟨l, hl, heq⟩ := k.2
  refine ⟨⟨l, hl⟩, ?_⟩
  intro x
  exact (congrArg (fun a : Aut X => a.1 (includePoint hVX x)) heq).trans (hk x)


/-- The zero-position avoidance condition for a finite family of forbidden patterns. -/
def WindowAvoid [Inhabited A] (F : Set (Pattern A ℤ)) : Set (ℤ → A) :=
  {x | ∀ p ∈ F, ¬ p.occursInAt x 0}

/-- A finite pattern family gives a clopen condition depending on finitely many
coordinates, whose shift-invariant core is the associated SFT. -/
theorem finiteType_clopen_window [Inhabited A] [DiscreteTopology A]
    (V : Subshift A) (hV : FiniteType V) :
    ∃ (U : Set (ℤ → A)) (S : Finset ℤ), IsClopen U ∧
      (∀ x y : ℤ → A, (∀ i ∈ S, x i = y i) → (x ∈ U ↔ y ∈ U)) ∧
      (∀ x : ℤ → A, x ∈ V.carrier ↔ ∀ n : ℤ, shift n x ∈ U) := by
  classical
  obtain ⟨F, hF, hVF⟩ := hV
  let U := WindowAvoid F
  let S : Finset ℤ := hF.toFinset.biUnion (fun p => p.support)
  refine ⟨U, S, ?_, ?_, ?_⟩
  · constructor
    · change IsClosed (WindowAvoid F)
      have heq : WindowAvoid F = ⋂ p ∈ F, {x : ℤ → A | ¬ p.occursInAt x 0} := by
        ext x
        simp [WindowAvoid]
      rw [heq]
      exact isClosed_biInter (fun p _ => (isOpen_occursInAt p 0).isClosed_compl)
    · change IsOpen (WindowAvoid F)
      have heq : WindowAvoid F = ⋂ p ∈ F, {x : ℤ → A | ¬ p.occursInAt x 0} := by
        ext x
        simp [WindowAvoid]
      rw [heq]
      exact hF.isOpen_biInter (fun p _ => (isClosed_occursInAt p 0).isOpen_compl)
  · intro x y hxy
    change (∀ p ∈ F, ¬ p.occursInAt x 0) ↔ ∀ p ∈ F, ¬ p.occursInAt y 0
    have heq : ∀ p ∈ F, p.occursInAt x 0 ↔ p.occursInAt y 0 := by
      intro p hp
      unfold Pattern.occursInAt
      constructor <;> intro h i hi
      · have hs : i ∈ S := Finset.mem_biUnion.mpr ⟨p, hF.mem_toFinset.mpr hp, hi⟩
        simpa using (hxy i hs).symm.trans (by simpa using h i hi)
      · have hs : i ∈ S := Finset.mem_biUnion.mpr ⟨p, hF.mem_toFinset.mpr hp, hi⟩
        simpa using (hxy i hs).trans (by simpa using h i hi)
    constructor <;> intro h p hp
    · exact fun hy => h p hp ((heq p hp).mpr hy)
    · exact fun hx => h p hp ((heq p hp).mp hx)
  · intro x
    rw [hVF]
    change (∀ p ∈ F, ∀ n : ℤ, ¬ p.occursInAt x n) ↔
      ∀ n : ℤ, ∀ p ∈ F, ¬ p.occursInAt (shift n x) 0
    simp only [Pattern.occursInAt_shift, add_zero]
    exact ⟨fun h n p hp => h p hp n, fun h p hp n => h n p hp⟩

/-- BB Lemma 2.2, dual finite-type compactness. This proof is independent of
meet-density and finite meet-closure. The index type may be empty. -/
theorem finiteType_finite_intersection [Finite A] [Inhabited A] [DiscreteTopology A]
    {ι : Type*} (V : Subshift A) (hV : FiniteType V) (Z : ι → Subshift A)
    (h : (⋂ i, (Z i).carrier) ⊆ V.carrier) :
    ∃ I : Finset ι, (⋂ i ∈ I, (Z i).carrier) ⊆ V.carrier := by
  classical
  obtain ⟨U, S, hU, hlocal, hcore⟩ := finiteType_clopen_window V hV
  have hc : IsCompact Uᶜ := hU.2.isClosed_compl.isCompact
  have hdis : Disjoint Uᶜ (⋂ i, (Z i).carrier) := by
    apply Set.disjoint_left.mpr
    intro x hx hZ
    have hv := hcore x |>.mp (h hZ) 0
    exact hx (by simpa using hv)
  obtain ⟨I, hI⟩ := hc.elim_finite_subfamily_closed (fun i => (Z i).carrier)
    (fun i => (Z i).isClosed) hdis
  refine ⟨I, ?_⟩
  intro x hx
  apply (hcore x).mpr
  intro n
  have hx' : shift n x ∈ ⋂ i ∈ I, (Z i).carrier := by
    simp only [Set.mem_iInter] at hx ⊢
    intro i hi
    exact (Z i).mapsTo n (hx i hi)
  by_contra hn
  exact (Set.disjoint_left.mp hI) hn hx'

end Statements

end ShiftModel

#print axioms ShiftModel.point_compact
#print axioms ShiftModel.translate_add
#print axioms ShiftModel.translate_neg
#print axioms ShiftModel.translate_eq_zpow
#print axioms ShiftModel.cyclicShift_le_center
#print axioms ShiftModel.barEquivQuotient
#print axioms ShiftModel.mem_flipGroup_iff
#print axioms ShiftModel.aut_eq_of_dense
#print axioms ShiftModel.dense_denseOrbit_of_exists
#print axioms ShiftModel.aut_eq_one_of_fixes_open
#print axioms ShiftModel.no_local_movement_of_BB
#print axioms ShiftModel.aut_preserves_leastPeriod
#print axioms ShiftModel.aut_maps_orbit
#print axioms ShiftModel.orbit_finite_of_periodic
#print axioms ShiftModel.periodic_nondense
#print axioms ShiftModel.nondense_action_faithful
#print axioms ShiftModel.extension_of_BB

#print axioms ShiftModel.finiteType_clopen_window
#print axioms ShiftModel.finiteType_finite_intersection
