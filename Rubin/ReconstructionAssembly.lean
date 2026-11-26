import Rubin.ShiftModel
import Rubin.SpatialGlue
import Rubin.PeriodicClosing

open Set
namespace ReconstructionAssembly
open ShiftModel

variable {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]

/-- The central quotient sees exactly the saturation. -/
theorem saturation_class_iff (X : Subshift A) (K : Subgroup (Aut X)) (g : Aut X) :
    g ∈ Saturation X K ↔ (QuotientGroup.mk' (CyclicShift X)) g ∈ Bar X K := by
  let q := QuotientGroup.mk' (CyclicShift X)
  have hmap : (Saturation X K).map q = Bar X K := by
    rw [Saturation, Subgroup.map_sup]
    have hz : (CyclicShift X).map q = ⊥ := by
      apply (Subgroup.map_eq_bot_iff _).mpr
      rw [QuotientGroup.ker_mk']
    rw [hz, sup_bot_eq]
    rfl
  constructor
  · intro hg
    rw [← hmap]
    exact Subgroup.mem_map_of_mem q hg
  · intro hg
    rw [← hmap] at hg
    obtain ⟨a, ha, he⟩ := Subgroup.mem_map.mp hg
    have hk : a⁻¹ * g ∈ CyclicShift X := by
      rw [← QuotientGroup.ker_mk' (CyclicShift X), MonoidHom.mem_ker]
      change q (a⁻¹ * g) = 1
      change q a = q g at he
      rw [map_mul, map_inv, he]
      simp
    have : a⁻¹ * g ∈ Saturation X K := (le_sup_right : CyclicShift X ≤ Saturation X K) hk
    have := (Saturation X K).mul_mem ha this
    simpa using this

abbrev Sat (X : Subshift A) (K : Subgroup (Aut X)) := Saturation X K

def satShift (X : Subshift A) (K : Subgroup (Aut X)) : Sat X K :=
  ⟨shiftAut X, (le_sup_right : CyclicShift X ≤ Saturation X K) (Subgroup.mem_zpowers_iff.mpr ⟨1, by simp⟩)⟩

def satQuotient (X : Subshift A) (K : Subgroup (Aut X)) : Sat X K →* Bar X K :=
  ((QuotientGroup.mk' (CyclicShift X)).comp (Sat X K).subtype).codRestrict (Bar X K)
    (fun g => (saturation_class_iff X K g.1).mp g.2)

theorem satQuotient_surjective (X : Subshift A) (K : Subgroup (Aut X)) :
    Function.Surjective (satQuotient X K) := by
  intro p
  obtain ⟨g, hg, hq⟩ := Subgroup.mem_map.mp p.2
  refine ⟨⟨g, (le_sup_left : K ≤ Saturation X K) hg⟩, ?_⟩
  apply Subtype.ext
  exact hq

theorem satQuotient_kernel (X : Subshift A) (K : Subgroup (Aut X)) :
    (satQuotient X K).ker = Subgroup.zpowers (satShift X K) := by
  ext g
  rw [MonoidHom.mem_ker, Subgroup.mem_zpowers_iff]
  have heq : (satQuotient X K) g = 1 ↔ (QuotientGroup.mk' (CyclicShift X)) g.1 = 1 := by
    constructor
    · intro h; exact congrArg Subtype.val h
    · intro h; apply Subtype.ext; exact h
  rw [heq]
  rw [show (QuotientGroup.mk' (CyclicShift X)) g.1 = 1 ↔ g.1 ∈ CyclicShift X from QuotientGroup.eq_one_iff g.1]
  constructor
  · intro hg
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hg
    refine ⟨n, ?_⟩
    apply Subtype.ext
    exact hn
  · rintro ⟨n, hn⟩
    exact Subgroup.mem_zpowers_iff.mpr ⟨n, congrArg Subtype.val hn⟩

theorem aut_nondense (X : Subshift A) (g : Aut X) (x : Point X)
    (hx : x ∈ Nondense X) : g.1 x ∈ Nondense X := by
  intro hd
  apply hx
  have him : Dense (g.1.symm '' Orbit X (g.1 x)) :=
    g.1.symm.surjective.denseRange.dense_image g.1.symm.continuous hd
  have he : g.1.symm '' Orbit X (g.1 x) = Orbit X x := by
    rw [← aut_maps_orbit, Set.image_image]
    convert Set.image_id (Orbit X x) using 1 <;> ext z <;> simp
  rwa [he] at him

instance satNondenseAction (X : Subshift A) (K : Subgroup (Aut X)) :
    MulAction (Sat X K) (Nondense X) where
  smul g x := ⟨g.1.1 x.1, aut_nondense X g.1 x.1 x.2⟩
  one_smul x := by apply Subtype.ext; rfl
  mul_smul g h x := by apply Subtype.ext; rfl

theorem sat_action_faithful [T2Space A] (X : Subshift A) (K : Subgroup (Aut X))
    (periodic_dense : Dense {x | Periodic X x})
    (periodic_nondense : ∀ x, Periodic X x → x ∈ Nondense X) :
    ∀ g h : Sat X K, (∀ x : Nondense X, g • x = h • x) → g = h := by
  intro g h he
  apply Subtype.ext
  apply nondense_action_faithful_of_periodic_dense X periodic_dense periodic_nondense
  intro x hx
  exact congrArg Subtype.val (he ⟨x, hx⟩)

section Assembly
variable [T2Space A] [T2Space B]
variable (X : Subshift A) (Y : Subshift B)
variable (GX : Subgroup (Aut X)) (GY : Subgroup (Aut Y))
variable (phi : Bar X GX ≃* Bar Y GY)

theorem implementation_of_equiv
    (F : Point X ≃ₜ Point Y) (psi : Sat X GX ≃* Sat Y GY)
    (classes : ∀ g, satQuotient Y GY (psi g) = phi (satQuotient X GX g))
    (intertwine : ∀ g x, (psi g).1.1 (F x) = F (g.1.1 x)) :
    Implements X Y GX GY phi F := by
  have conjugates : ∀ g : Sat X GX, (psi g).1.1 = conjugate F g.1.1 := by
    intro g
    apply Homeomorph.ext
    intro y
    obtain ⟨x, rfl⟩ := F.surjective y
    simpa [conjugate] using intertwine g x
  have conjugate_inj : ∀ (g : Sat X GX) (k : Aut Y),
      k.1 = conjugate F g.1.1 → k = (psi g).1 := by
    intro g k hk
    apply Subtype.ext
    exact hk.trans (conjugates g).symm
  refine ⟨?_, ?_, ?_⟩
  · intro g
    constructor
    · intro hg
      exact ⟨(psi ⟨g, hg⟩).1, (psi ⟨g, hg⟩).2, conjugates ⟨g, hg⟩⟩
    · rintro ⟨k, hk, he⟩
      obtain ⟨a, ha⟩ := psi.surjective ⟨k, hk⟩
      have eqg : g = a.1 := by
        apply Subtype.ext
        apply Homeomorph.ext
        intro x
        apply F.injective
        have hc := congrArg (fun t : Point Y ≃ₜ Point Y => t (F x)) he
        have hd := intertwine a x
        have hka : k = (psi a).1 := by rw [ha]
        rw [hka] at hc
        simpa [conjugate] using (hd.symm.trans hc).symm
      rw [eqg]
      exact a.2
  · intro k hk
    obtain ⟨g, hg⟩ := psi.surjective ⟨k, hk⟩
    refine ⟨g.1, g.2, ?_⟩
    have h := conjugates g
    rw [hg] at h
    exact h
  · intro g hg k hk p q hp hq
    have hk' := conjugate_inj ⟨g, hg⟩ k hk
    apply Subtype.ext
    have hc := congrArg Subtype.val (classes ⟨g, hg⟩)
    have hp' : satQuotient X GX ⟨g, hg⟩ = p := Subtype.ext hp.symm
    rw [hp'] at hc
    change (QuotientGroup.mk' (CyclicShift Y)) (psi ⟨g, hg⟩).1 = (phi p).1 at hc
    rw [← hk', ← hq] at hc
    exact hc.symm

theorem corrected_on_nondense
    (h : Nondense X ≃ Nondense Y) (Mark : (Nondense X → Nondense Y) → Prop)
    (I : SpatialGlue.MarkedInputs (satQuotient X GX) (satQuotient Y GY) phi
      (satShift Y GY) h Mark)
    (denseY : Dense {y | Periodic Y y})
    (ndY : ∀ y, Periodic Y y → y ∈ Nondense Y) (g : Sat X GX) :
    ∃! k : Sat Y GY, satQuotient Y GY k = phi (satQuotient X GX g) ∧
      ∀ x, k • h x = h (g • x) :=
  SpatialGlue.corrected_rep _ _ _ _ _ _ I (satQuotient_surjective Y GY)
    (satQuotient_kernel Y GY) (sat_action_faithful Y GY denseY ndY) g

theorem conditional_reconstruction
    (h : Nondense X ≃ Nondense Y) (Mark : (Nondense X → Nondense Y) → Prop)
    (I : SpatialGlue.MarkedInputs (satQuotient X GX) (satQuotient Y GY) phi
      (satShift Y GY) h Mark)
    (denseX : Dense {x | Periodic X x}) (denseY : Dense {y | Periodic Y y})
    (ndX : ∀ x, Periodic X x → x ∈ Nondense X)
    (ndY : ∀ y, Periodic Y y → y ∈ Nondense Y)
    (eps : ℤ) (sign : eps = 1 ∨ eps = -1)
    (shift_h : ∀ x, h (satShift X GX • x) = satShift Y GY ^ eps • h x)
    (F : Point X ≃ₜ Point Y) (extension : ∀ x : Nondense X, F x.1 = (h x).1) :
    ∃ psi : Sat X GX ≃* Sat Y GY,
      (∀ g, satQuotient Y GY (psi g) = phi (satQuotient X GX g)) ∧
      (∀ g x, (psi g).1.1 (F x) = F (g.1.1 x)) ∧
      IsFlip X Y F ∧ Implements X Y GX GY phi F := by
  letI : MulAction (Sat X GX) (Nondense X) := satNondenseAction X GX
  letI : MulAction (Sat Y GY) (Nondense Y) := satNondenseAction Y GY
  let fx := sat_action_faithful X GX denseX ndX
  let fy := sat_action_faithful Y GY denseY ndY
  let psi := SpatialGlue.normalizedEquiv (satQuotient X GX) (satQuotient Y GY) phi
    (satShift X GX) (satShift Y GY) h Mark I (satQuotient_surjective Y GY)
    (satQuotient_kernel Y GY) fx fy eps sign shift_h (satQuotient_surjective X GX)
  have spec : ∀ g, satQuotient Y GY (psi g) = phi (satQuotient X GX g) ∧
      ∀ x, psi g • h x = h (g • x) := by
    intro g
    exact SpatialGlue.normalizedEquiv_spec _ _ _ _ _ _ _ I _ _ fx fy eps sign shift_h _ g
  have denseND : Dense (Nondense X) := denseX.mono (fun x hx => ndX x hx)
  have global : ∀ g x, (psi g).1.1 (F x) = F (g.1.1 x) := by
    intro g
    have he : ((psi g).1.1 : Point Y → Point Y) ∘ (F : Point X → Point Y) =
        (F : Point X → Point Y) ∘ (g.1.1 : Point X → Point X) :=
      (denseRange_subtype_val.mpr denseND).equalizer
        ((psi g).1.1.continuous.comp F.continuous)
        (F.continuous.comp g.1.1.continuous) (by
          funext x
          change (psi g).1.1 (F x.1) = F (g.1.1 x.1)
          rw [extension x]
          let z : Nondense X := ⟨g.1.1 x.1, aut_nondense X g.1 x.1 x.2⟩
          have ex : F (g.1.1 x.1) = (h z).1 := extension z
          rw [ex]
          exact congrArg Subtype.val ((spec g).2 x))
    exact fun x => congrFun he x
  have flipF : IsFlip X Y F := by
    refine ⟨eps, sign, ?_⟩
    intro x
    have hs : psi (satShift X GX) = satShift Y GY ^ eps :=
      SpatialGlue.normalized_shift _ _ _ _ _ _ _ I (satQuotient_surjective Y GY) (satQuotient_kernel Y GY) fy eps shift_h
    have hh := global (satShift X GX) x
    rw [hs] at hh
    change ((satShift Y GY ^ eps).1.1) (F x) = F (sigma X x) at hh
    rw [← hh, translate_eq_zpow]
    rfl
  exact ⟨psi, fun g => (spec g).1, global, flipF,
    implementation_of_equiv X Y GX GY phi F psi (fun g => (spec g).1) global⟩

/-- Uniqueness among ambient maps whose nondense restrictions satisfy the marking. -/
theorem uniqueness_from_marking
    (h h' : Nondense X ≃ Nondense Y) (Mark : (Nondense X → Nondense Y) → Prop)
    (I : SpatialGlue.MarkedInputs (satQuotient X GX) (satQuotient Y GY) phi
      (satShift Y GY) h Mark)
    (marked' : Mark h') (denseX : Dense {x | Periodic X x})
    (ndX : ∀ x, Periodic X x → x ∈ Nondense X)
    (F F' : Point X ≃ₜ Point Y)
    (ext : ∀ x : Nondense X, F x.1 = (h x).1)
    (ext' : ∀ x : Nondense X, F' x.1 = (h' x).1) :
    ∃ j : ℤ, ∀ x, F' x = translate Y j (F x) := by
  obtain ⟨j, hj, _⟩ := I.unique_shift h' marked'
  refine ⟨j, ?_⟩
  have denseND : Dense (Nondense X) := denseX.mono (fun x hx => ndX x hx)
  have he : (F' : Point X → Point Y) = (translate Y j : Point Y → Point Y) ∘ F :=
    (denseRange_subtype_val.mpr denseND).equalizer F'.continuous
      ((translate Y j).continuous.comp F.continuous) (by
        funext x
        change F' x.1 = translate Y j (F x.1)
        rw [ext' x, ext x, translate_eq_zpow]
        have hh := congrArg Subtype.val (congrFun hj x)
        exact hh)
  exact fun x => congrFun he x

/-- BB's flip criterion turns long-orbit marking of the relative map into uniqueness. -/
theorem uniqueness_from_BB
    [Finite B] [Inhabited B] [DiscreteTopology B]
    (hb : BBLongOrbitFlipCriterion Y) (mix : Mixing Y) (ft : FiniteType Y)
    (nontrivial : Nontrivial Y) (F F' : Point X ≃ₜ Point Y)
    (relative_flip : IsFlip Y Y (F.symm.trans F'))
    (long_orbit_marking : ∃ N : ℕ, ∀ n ≥ N, ∀ y : Point Y, LeastPeriod Y y n →
      (F.symm.trans F') '' Orbit Y y = Orbit Y y) :
    ∃ j : ℤ, ∀ x, F' x = translate Y j (F x) := by
  obtain ⟨j, hj⟩ := hb mix ft nontrivial (F.symm.trans F') relative_flip long_orbit_marking
  refine ⟨j, ?_⟩
  intro x
  have he := congrArg (fun H : Point Y ≃ₜ Point Y => H (F x)) hj
  simpa using he

end Assembly

section MixingSFT
variable [Finite A] [Inhabited A] [DiscreteTopology A]
  [Finite B] [Inhabited B] [DiscreteTopology B]
variable (X : Subshift A) (Y : Subshift B)
variable (GX : Subgroup (Aut X)) (GY : Subgroup (Aut Y))
variable (phi : Bar X GX ≃* Bar Y GY)

/-- Mixing SFT specialization: periodic density is supplied by bounded closing. -/
theorem conditional_reconstruction_mixing_sft
    (mixX : Mixing X) (mixY : Mixing Y) (ftX : FiniteType X) (ftY : FiniteType Y)
    (h : Nondense X ≃ Nondense Y) (Mark : (Nondense X → Nondense Y) → Prop)
    (I : SpatialGlue.MarkedInputs (satQuotient X GX) (satQuotient Y GY) phi
      (satShift Y GY) h Mark)
    (ndX : ∀ x, Periodic X x → x ∈ Nondense X)
    (ndY : ∀ y, Periodic Y y → y ∈ Nondense Y)
    (eps : ℤ) (sign : eps = 1 ∨ eps = -1)
    (shift_h : ∀ x, h (satShift X GX • x) = satShift Y GY ^ eps • h x)
    (F : Point X ≃ₜ Point Y) (extension : ∀ x : Nondense X, F x.1 = (h x).1) :
    ∃ psi : Sat X GX ≃* Sat Y GY,
      (∀ g, satQuotient Y GY (psi g) = phi (satQuotient X GX g)) ∧
      (∀ g x, (psi g).1.1 (F x) = F (g.1.1 x)) ∧
      IsFlip X Y F ∧ Implements X Y GX GY phi F :=
  conditional_reconstruction X Y GX GY phi h Mark I
    (bbPeriodicDensity X mixX ftX) (bbPeriodicDensity Y mixY ftY)
    ndX ndY eps sign shift_h F extension

/-- For infinite phase spaces, periodic nondensity is also automatic. -/
theorem conditional_reconstruction_mixing_sft_infinite
    [Infinite (Point X)] [Infinite (Point Y)]
    (mixX : Mixing X) (mixY : Mixing Y) (ftX : FiniteType X) (ftY : FiniteType Y)
    (h : Nondense X ≃ Nondense Y) (Mark : (Nondense X → Nondense Y) → Prop)
    (I : SpatialGlue.MarkedInputs (satQuotient X GX) (satQuotient Y GY) phi
      (satShift Y GY) h Mark)
    (eps : ℤ) (sign : eps = 1 ∨ eps = -1)
    (shift_h : ∀ x, h (satShift X GX • x) = satShift Y GY ^ eps • h x)
    (F : Point X ≃ₜ Point Y) (extension : ∀ x : Nondense X, F x.1 = (h x).1) :
    ∃ psi : Sat X GX ≃* Sat Y GY,
      (∀ g, satQuotient Y GY (psi g) = phi (satQuotient X GX g)) ∧
      (∀ g x, (psi g).1.1 (F x) = F (g.1.1 x)) ∧
      IsFlip X Y F ∧ Implements X Y GX GY phi F :=
  conditional_reconstruction_mixing_sft X Y GX GY phi mixX mixY ftX ftY h Mark I
    (periodic_nondense X) (periodic_nondense Y) eps sign shift_h F extension

/-- Marked extensions are unique up to a shift, with density derived from closing. -/
theorem uniqueness_from_marking_mixing_sft
    (mixX : Mixing X) (ftX : FiniteType X)
    (h h' : Nondense X ≃ Nondense Y) (Mark : (Nondense X → Nondense Y) → Prop)
    (I : SpatialGlue.MarkedInputs (satQuotient X GX) (satQuotient Y GY) phi
      (satShift Y GY) h Mark)
    (marked' : Mark h') (ndX : ∀ x, Periodic X x → x ∈ Nondense X)
    (F F' : Point X ≃ₜ Point Y)
    (ext : ∀ x : Nondense X, F x.1 = (h x).1)
    (ext' : ∀ x : Nondense X, F' x.1 = (h' x).1) :
    ∃ j : ℤ, ∀ x, F' x = translate Y j (F x) :=
  uniqueness_from_marking X Y GX GY phi h h' Mark I marked'
    (bbPeriodicDensity X mixX ftX) ndX F F' ext ext'

end MixingSFT
end ReconstructionAssembly
