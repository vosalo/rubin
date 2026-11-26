import Mathlib

/-! Group-theoretic core of the relative copy-extension argument.
The dynamics/embedding theorems are not assumed or proved here. -/

namespace DerivedCopyExtension

open Subgroup

variable {A Q : Type*} [Group A] [Group Q]

/-- A surjective image of a finite-index subgroup has no larger index. -/
theorem index_map_le (f : A →* Q) (hf : Function.Surjective f)
    (K : Subgroup A) [K.FiniteIndex] : (K.map f).index ≤ K.index :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := K))) (K.index_map_dvd hf)

/-- Pulling a finite-index subgroup back along any homomorphism cannot increase its index. -/
theorem index_comap_le (f : A →* Q) (K : Subgroup Q) [K.FiniteIndex] :
    (K.comap f).index ≤ K.index := by
  rw [K.index_comap f, ← K.relIndex_top_right]
  exact K.relIndex_le_of_le_right le_top (by simpa using (Subgroup.FiniteIndex.index_ne_zero (H := K)))

/-- A finite simple group too large to act faithfully on the cosets of a subgroup
has no proper subgroup of that index. This is the coset-action size argument. -/
theorem simple_eq_top_of_factorial_lt {P : Type*} [Group P] [Finite P] [IsSimpleGroup P]
    (K : Subgroup P) (hsize : K.index.factorial < Nat.card P) : K = ⊤ := by
  have hcore : K.normalCore = ⊥ ∨ K.normalCore = ⊤ :=
    K.normalCore_normal.eq_bot_or_eq_top
  rcases hcore with h | h
  · have hi := K.index_normalCore_le_factorial_index
    rw [h, Subgroup.index_bot] at hi
    omega
  · exact top_le_iff.mp (h ▸ K.normalCore_le)

/-- Any subgroup of a group intersected with a finite-index subgroup has index
at most that of the latter. -/
theorem subgroup_intersection_index_le (P K : Subgroup A) [K.FiniteIndex] :
    (K.comap P.subtype).index ≤ K.index := index_comap_le P.subtype K

/-- A simple subgroup with order larger than the factorial of the ambient index
is contained in the finite-index subgroup. -/
theorem simple_le_of_factorial_lt (P K : Subgroup A) [Finite P] [IsSimpleGroup P]
    [K.FiniteIndex] (hsize : K.index.factorial < Nat.card P) : P ≤ K := by
  have hindex := subgroup_intersection_index_le P K
  have hsize' : (K.comap P.subtype).index.factorial < Nat.card P :=
    lt_of_le_of_lt (Nat.factorial_le hindex) hsize
  have htop := simple_eq_top_of_factorial_lt (K.comap P.subtype) hsize'
  intro p hp
  have : (⟨p, hp⟩ : P) ∈ K.comap P.subtype := by rw [htop]; exact Subgroup.mem_top _
  exact this

end DerivedCopyExtension

namespace DerivedCopyExtension
open Subgroup

/-- The factorial inequality used for the alternating-group order estimate. -/
theorem factorial_lt_card_alternating (t k : ℕ) (ht : 5 ≤ t) (hk : k < t) :
    k.factorial < Nat.card (alternatingGroup (Fin t)) := by
  let : Nontrivial (Fin t) := (Finite.one_lt_card_iff_nontrivial.mp (by simp; omega))
  have hcard := two_mul_nat_card_alternatingGroup (α := Fin t)
  rw [Nat.card_perm, Nat.card_fin] at hcard
  have hk' : k ≤ t - 1 := by omega
  have hfact := Nat.factorial_le hk'
  have htf : t.factorial = t * (t - 1).factorial := by
    conv_lhs => rw [show t = (t - 1) + 1 by omega, Nat.factorial_succ]
    simp only [Nat.sub_add_cancel (by omega : 1 ≤ t)]
  have hp : 0 < (t - 1).factorial := Nat.factorial_pos _
  nlinarith

/-- A subgroup of index less than `t` contains a simple embedded copy of Alt(t). -/
theorem alternating_le_of_index_lt {A : Type*} [Group A]
    (P K : Subgroup A) [K.FiniteIndex] (t : ℕ) (ht : 5 ≤ t)
    (hk : K.index < t) (e : P ≃* alternatingGroup (Fin t)) : P ≤ K := by
  let : Finite P := Finite.of_injective e e.injective
  let : IsSimpleGroup (alternatingGroup (Fin t)) :=
    alternatingGroup.isSimpleGroup (by simpa using ht)
  let : IsSimpleGroup P := e.isSimpleGroup
  apply simple_le_of_factorial_lt P K
  rw [Nat.card_congr e.toEquiv]
  exact factorial_lt_card_alternating t K.index ht hk

end DerivedCopyExtension

namespace DerivedCopyExtension
open Subgroup

variable {A Q : Type*} [Group A] [Group Q]

/-- The derived series of a subgroup, viewed in its ambient group. -/
def derivedIn (H : Subgroup A) (r : ℕ) : Subgroup A :=
  (derivedSeries H r).map H.subtype

@[simp] theorem derivedIn_zero (H : Subgroup A) : derivedIn H 0 = H := by
  simp [derivedIn, Subgroup.map_top, Subgroup.range_subtype]

@[simp] theorem derivedIn_succ (H : Subgroup A) (r : ℕ) :
    derivedIn H (r + 1) = ⁅derivedIn H r, derivedIn H r⁆ := by
  simp only [derivedIn, derivedSeries_succ, Subgroup.map_commutator]

/-- Derived terms are monotone in the original subgroup. -/
theorem derivedIn_mono {H K : Subgroup A} (h : H ≤ K) (r : ℕ) :
    derivedIn H r ≤ derivedIn K r := by
  induction r with
  | zero => simpa using h
  | succ r ih => simpa only [derivedIn_succ] using commutator_mono ih ih

/-- A perfect subgroup lying in an image survives every finite derived term. -/
theorem perfect_le_image_derivedIn (f : A →* Q) (H : Subgroup A)
    (P : Subgroup Q) [Group.IsPerfect P] (hP : P ≤ H.map f) (r : ℕ) :
    P ≤ (derivedIn H r).map f := by
  induction r with
  | zero => simpa using hP
  | succ r ih =>
    rw [derivedIn_succ, Subgroup.map_commutator]
    rw [← Subgroup.commutator_eq_self (H := P)]
    exact commutator_mono ih ih

/-- The alternating subgroup of a symmetric group is perfect for at least five letters. -/
theorem alternating_perfect (t : ℕ) (ht : 5 ≤ t) :
    Group.IsPerfect (alternatingGroup (Fin t)) :=
  ⟨commutator_alternatingGroup_eq_top (by simpa using ht)⟩

/-- The image of a finite-index subgroup of a symmetric group contains the alternating
subgroup when the index is smaller than the number of letters. -/
theorem alternating_le_image (t : ℕ) (ht : 5 ≤ t)
    (f : A →* Equiv.Perm (Fin t)) (hf : Function.Surjective f)
    (H : Subgroup A) [H.FiniteIndex] (hidx : H.index < t) :
    alternatingGroup (Fin t) ≤ H.map f := by
  let : (H.map f).FiniteIndex := Subgroup.FiniteIndex.map_of_surjective H hf
  have hi : (H.map f).index < t := lt_of_le_of_lt (index_map_le f hf H) hidx
  exact alternating_le_of_index_lt _ _ t ht hi (MulEquiv.refl _)

end DerivedCopyExtension

namespace DerivedCopyExtension
open Subgroup

variable {A : Type*} [Group A]

/-- Intersecting with a subgroup of index less than `t` retains the alternating
part of an image, even when the original map is not onto the symmetric group. -/
theorem alternating_survives_restriction (t : ℕ) (ht : 5 ≤ t)
    (f : A →* Equiv.Perm (Fin t)) (K : Subgroup A) [K.FiniteIndex]
    (hidx : K.index < t) (halt : alternatingGroup (Fin t) ≤ f.range) :
    alternatingGroup (Fin t) ≤ K.map f := by
  let I : Subgroup (Equiv.Perm (Fin t)) := f.range
  let P : Subgroup I := (alternatingGroup (Fin t)).subgroupOf I
  let J : Subgroup I := K.map f.rangeRestrict
  have hsurj : Function.Surjective f.rangeRestrict := f.rangeRestrict_surjective
  let : J.FiniteIndex := Subgroup.FiniteIndex.map_of_surjective K hsurj
  have hj : J.index < t := lt_of_le_of_lt (index_map_le f.rangeRestrict hsurj K) hidx
  have hp : P ≤ J := alternating_le_of_index_lt P J t ht hj (subgroupOfEquivOfLe halt)
  intro σ hσ
  have hσI : σ ∈ I := halt hσ
  have hσP : (⟨σ, hσI⟩ : I) ∈ P := hσ
  have hσJ := hp hσP
  obtain ⟨x, hx, heq⟩ := hσJ
  exact ⟨x, hx, congrArg Subtype.val heq⟩

end DerivedCopyExtension

namespace DerivedCopyExtension
open Subgroup

variable {A Q : Type*} [Group A] [Group Q]

theorem derivedIn_map (f : A →* Q) (H : Subgroup A) (r : ℕ) :
    (derivedIn H r).map f = derivedIn (H.map f) r := by
  induction r with
  | zero => simp
  | succ r ih => simp only [derivedIn_succ, Subgroup.map_commutator, ih]

/-- Core group transport: for every even copy permutation, a lift in the given
finite-index subgroup of the derived term exists. `R` is the restriction-domain
subgroup and `f` the (surjective) copy-permutation restriction. -/
theorem derived_copy_lift (R H : Subgroup A) [H.FiniteIndex]
    (r t : ℕ) (ht : 5 ≤ t) (hH : H.index < t)
    (L : Subgroup (derivedIn H r)) [L.FiniteIndex] (hL : L.index < t)
    (f : R →* Equiv.Perm (Fin t)) (hf : Function.Surjective f)
    (σ : Equiv.Perm (Fin t)) (hσ : σ ∈ alternatingGroup (Fin t)) :
    ∃ x : R, f x = σ ∧ (x : A) ∈ L.map (derivedIn H r).subtype := by
  let C : Subgroup R := H.comap R.subtype
  let B : Subgroup R := derivedIn C r
  let : C.FiniteIndex := inferInstance
  have hC : C.index < t := lt_of_le_of_lt (index_comap_le R.subtype H) hH
  have hfirst : alternatingGroup (Fin t) ≤ C.map f :=
    alternating_le_image t ht f hf C hC
  let : Group.IsPerfect (alternatingGroup (Fin t)) := alternating_perfect t ht
  have hderived : alternatingGroup (Fin t) ≤ B.map f :=
    perfect_le_image_derivedIn f C _ hfirst r
  have hBD : B.map R.subtype ≤ derivedIn H r := by
    rw [derivedIn_map]
    exact derivedIn_mono (Subgroup.map_comap_le _ _) r
  let g : B →* derivedIn H r := (R.subtype.comp B.subtype).codRestrict _ (by
    intro b
    exact hBD ⟨b, b.property, rfl⟩)
  let K : Subgroup B := L.comap g
  let : K.FiniteIndex := inferInstance
  have hK : K.index < t := lt_of_le_of_lt (index_comap_le g L) hL
  have hrange : alternatingGroup (Fin t) ≤ (f.comp B.subtype).range := by
    simpa [MonoidHom.range_comp, Subgroup.range_subtype] using hderived
  have hfinal := alternating_survives_restriction t ht (f.comp B.subtype) K hK hrange hσ
  obtain ⟨b, hb, hfb⟩ := hfinal
  refine ⟨(b : R), hfb, ?_⟩
  exact ⟨g b, hb, rfl⟩

end DerivedCopyExtension

namespace DerivedCopyExtension
open Subgroup

/-- Abstract input supplied by the ambient extension theorem for one tagged-copy
union. It asserts lifts for all copy permutations and their behavior on points;
it does not assert any lift belongs to a designated finite-index subgroup. -/
structure CopySystem (A X V : Type*) [Group A] [MulAction A X] (t : ℕ) where
  restrictionDomain : Subgroup A
  restriction : restrictionDomain →* Equiv.Perm (Fin t)
  restriction_surjective : Function.Surjective restriction
  copy : Fin t → V → X
  equivariant : ∀ (g : restrictionDomain) (i : Fin t) (x : V),
    (g : A) • copy i x = copy (restriction g i) x

/-- There is an even permutation taking copy zero to copy one. -/
theorem even_move_zero_one (t : ℕ) (ht : 5 ≤ t) :
    ∃ σ : Equiv.Perm (Fin t), σ ∈ alternatingGroup (Fin t) ∧
      σ ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
  let a : Fin t := ⟨0, by omega⟩
  let b : Fin t := ⟨1, by omega⟩
  let c : Fin t := ⟨2, by omega⟩
  have hab : a ≠ b := by intro h; have := congrArg Fin.val h; simp [a, b] at this
  have hac : a ≠ c := by intro h; have := congrArg Fin.val h; simp [a, c] at this
  have hbc : b ≠ c := by intro h; have := congrArg Fin.val h; simp [b, c] at this
  refine ⟨Equiv.swap a c * Equiv.swap a b, ?_, ?_⟩
  · exact (Equiv.Perm.isThreeCycle_swap_mul_swap_same hac hab hbc.symm).mem_alternatingGroup
  · change (Equiv.swap a c * Equiv.swap a b) a = b
    simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hab.symm hbc]

/-- From two independently extended copy systems sharing copy one, compose the
lifts to extend the map from the first zero-copy to the second zero-copy. -/
theorem two_copy_extension {A X V : Type*} [Group A] [MulAction A X]
    (H : Subgroup A) [H.FiniteIndex] (r t : ℕ) (ht : 5 ≤ t) (hH : H.index < t)
    (L : Subgroup (derivedIn H r)) [L.FiniteIndex] (hL : L.index < t)
    (C D : CopySystem A X V t)
    (hshared : ∀ x, C.copy ⟨1, by omega⟩ x = D.copy ⟨1, by omega⟩ x) :
    ∃ w : A, w ∈ L.map (derivedIn H r).subtype ∧
      ∀ x, w • C.copy ⟨0, by omega⟩ x = D.copy ⟨0, by omega⟩ x := by
  obtain ⟨σ, hσ, hmove⟩ := even_move_zero_one t ht
  obtain ⟨u, huσ, hu⟩ := derived_copy_lift C.restrictionDomain H r t ht hH L hL
    C.restriction C.restriction_surjective σ hσ
  obtain ⟨v, hvσ, hv⟩ := derived_copy_lift D.restrictionDomain H r t ht hH L hL
    D.restriction D.restriction_surjective σ hσ
  refine ⟨(v : A)⁻¹ * (u : A), mul_mem (inv_mem hv) hu, ?_⟩
  intro x
  rw [mul_smul, C.equivariant, huσ, hmove, hshared, ← hmove, ← hvσ,
    ← D.equivariant, inv_smul_smul]

end DerivedCopyExtension

namespace DerivedCopyExtension
open Subgroup

/-- Perfect subgroups survive in every derived term of every overgroup. -/
theorem perfect_le_derivedIn {A : Type*} [Group A] (P H : Subgroup A)
    [Group.IsPerfect P] (h : P ≤ H) (r : ℕ) : P ≤ derivedIn H r := by
  induction r with
  | zero => simpa using h
  | succ r ih =>
    rw [derivedIn_succ, ← Subgroup.commutator_eq_self (H := P)]
    exact commutator_mono ih ih

/-- The group-theoretic (A) input for an overgroup of a finite-index subgroup of
`H`'s finite derived term. This theorem does not use any dynamics. -/
theorem large_alternating_in_overgroup {A : Type*} [Group A]
    (H G P : Subgroup A) [H.FiniteIndex] (r t : ℕ) (ht : 5 ≤ t)
    (hH : H.index < t) (M : Subgroup (derivedIn H r)) [M.FiniteIndex]
    (hM : M.index < t) (hMG : M.map (derivedIn H r).subtype ≤ G)
    (e : P ≃* alternatingGroup (Fin t)) : P ≤ G := by
  have hPH : P ≤ H := alternating_le_of_index_lt P H t ht hH e
  let : Group.IsPerfect (alternatingGroup (Fin t)) := alternating_perfect t ht
  let : Group.IsPerfect P := Group.IsPerfect.ofSurjective (f := e.symm.toMonoidHom) e.symm.surjective
  have hPD : P ≤ derivedIn H r := perfect_le_derivedIn P H hPH r
  let P' : Subgroup (derivedIn H r) := P.subgroupOf (derivedIn H r)
  have hPM : P' ≤ M := alternating_le_of_index_lt P' M t ht hM
    ((subgroupOfEquivOfLe hPD).trans e)
  intro x hx
  apply hMG
  exact ⟨⟨x, hPD hx⟩, hPM hx, rfl⟩

/-- Abstract form of the geometric construction and ambient extension input.
For fixed source and target embeddings it supplies two copy systems with the
same first auxiliary copy.  No finite-index subgroup or lift conclusion occurs
in this interface. -/
structure RelativeCopyData (A X V : Type*) [Group A] [MulAction A X]
    (t : ℕ) (source target : V → X) (ht : 5 ≤ t) where
  left : CopySystem A X V t
  right : CopySystem A X V t
  left_zero : ∀ x, left.copy ⟨0, by omega⟩ x = source x
  right_zero : ∀ x, right.copy ⟨0, by omega⟩ x = target x
  auxiliary_shared : ∀ x, left.copy ⟨1, by omega⟩ x = right.copy ⟨1, by omega⟩ x

/-- Conditional relative extension: the hypothesis is precisely the external
copy construction plus ambient permutation-extension input. -/
theorem relative_extension_of_copy_data {A X V : Type*} [Group A] [MulAction A X]
    (H : Subgroup A) [H.FiniteIndex] (r t : ℕ) (ht : 5 ≤ t) (hH : H.index < t)
    (L : Subgroup (derivedIn H r)) [L.FiniteIndex] (hL : L.index < t)
    (source target : V → X) (data : RelativeCopyData A X V t source target ht) :
    ∃ w : A, w ∈ L.map (derivedIn H r).subtype ∧ ∀ x, w • source x = target x := by
  obtain ⟨w, hw, hext⟩ := two_copy_extension H r t ht hH L hL data.left data.right
    data.auxiliary_shared
  exact ⟨w, hw, fun x => by simpa only [data.left_zero, data.right_zero] using hext x⟩

end DerivedCopyExtension

namespace DerivedCopyExtension
open Subgroup

/-- The intersection needed to apply relative extension to a finite-index
subgroup of an overgroup of a finite-index subgroup of a derived term. -/
theorem derived_intersection_finiteIndex {A : Type*} [Group A]
    (H G : Subgroup A) (r : ℕ) (M : Subgroup (derivedIn H r)) [M.FiniteIndex]
    (hMG : M.map (derivedIn H r).subtype ≤ G)
    (L : Subgroup G) [L.FiniteIndex] :
    (M ⊓ (L.map G.subtype).comap (derivedIn H r).subtype).FiniteIndex := by
  let g : M →* G := ((derivedIn H r).subtype.comp M.subtype).codRestrict G (by
    intro m
    exact hMG ⟨m, m.property, rfl⟩)
  let K : Subgroup M := L.comap g
  let : K.FiniteIndex := inferInstance
  have heq : K.map M.subtype =
      M ⊓ (L.map G.subtype).comap (derivedIn H r).subtype := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.property, ⟨g y, hy, rfl⟩⟩
    · rintro ⟨hxM, hxL⟩
      obtain ⟨y, hy, heq⟩ := hxL
      refine ⟨⟨x, hxM⟩, ?_, rfl⟩
      have : g ⟨x, hxM⟩ = y := Subtype.ext heq.symm
      change g ⟨x, hxM⟩ ∈ L
      rw [this]
      exact hy
  have hindex : (K.map M.subtype).index = K.index * M.index :=
    Subgroup.index_map_subtype K
  refine ⟨?_⟩
  rw [← heq, hindex]
  exact mul_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := K))
    (Subgroup.FiniteIndex.index_ne_zero (H := M))

end DerivedCopyExtension

namespace DerivedCopyExtension

/-- Set-theoretic abstraction of the tagged-copy construction. The predicate
`S` is the shared short-point set; a geometric proof must additionally show
that its tags are locally determined and shift-equivariant. -/
def taggedCopy {V I : Type*} [Zero I] (S : Set V) [DecidablePred (· ∈ S)]
    (i : I) (x : V) : V × I := (x, if x ∈ S then 0 else i)

/-- The copies are embedded as sets. -/
theorem taggedCopy_injective {V I : Type*} [Zero I] (S : Set V)
    [DecidablePred (· ∈ S)] (i : I) : Function.Injective (taggedCopy S i) := by
  intro x y h
  exact congrArg Prod.fst h

/-- Two differently tagged copies meet exactly along the shared short set. -/
theorem taggedCopy_eq_iff {V I : Type*} [Zero I] (S : Set V)
    [DecidablePred (· ∈ S)] (i j : I) (x y : V) :
    taggedCopy S i x = taggedCopy S j y ↔ x = y ∧ (x ∈ S ∨ i = j) := by
  constructor
  · intro h
    have hxy : x = y := congrArg Prod.fst h
    subst y
    refine ⟨rfl, ?_⟩
    by_cases hx : x ∈ S
    · exact Or.inl hx
    · right
      have ht := congrArg Prod.snd h
      simpa [taggedCopy, hx] using ht
  · rintro ⟨rfl, hx | rfl⟩
    · simp [taggedCopy, hx]
    · rfl

end DerivedCopyExtension

namespace DerivedCopyExtension
open Subgroup

/-- Abstract version of the finite-index clause (E), with `Admissible n source
 target` standing for the external cutoff-dependent dynamics. -/
def ExtensionProperty {A X V : Type*} [Group A] [MulAction A X]
    (G : Subgroup A) (Admissible : ℕ → (V → X) → (V → X) → Prop) : Prop :=
  ∀ L : Subgroup G, L.FiniteIndex → ∃ n, ∀ source target,
    Admissible n source target →
    ∃ w : A, w ∈ L.map G.subtype ∧ ∀ x, w • source x = target x

/-- The group-theoretic transport of (E) to an overgroup, with an arbitrary
cutoff predicate. This includes the `GC_X` step whenever it is an overgroup. -/
theorem extensionProperty_mono {A X V : Type*} [Group A] [MulAction A X]
    (G K : Subgroup A) (hGK : G ≤ K)
    (Admissible : ℕ → (V → X) → (V → X) → Prop)
    (hE : ExtensionProperty G Admissible) : ExtensionProperty K Admissible := by
  intro L hL
  let : L.FiniteIndex := hL
  let incl : G →* K := Subgroup.inclusion hGK
  let L' : Subgroup G := L.comap incl
  have hL' : L'.FiniteIndex := inferInstance
  obtain ⟨n, hn⟩ := hE L' hL'
  refine ⟨n, fun source target h => ?_⟩
  obtain ⟨w, hw, hact⟩ := hn source target h
  obtain ⟨g, hg, rfl⟩ := hw
  exact ⟨g, ⟨incl g, hg, rfl⟩, hact⟩

/-- Finite-index intersections transfer an assumed relative-derived extension
principle to every group containing such a finite-index derived subgroup. -/
theorem extensionProperty_of_derived {A X V : Type*} [Group A] [MulAction A X]
    (H G : Subgroup A) (r : ℕ)
    (M : Subgroup (derivedIn H r)) [M.FiniteIndex]
    (hMG : M.map (derivedIn H r).subtype ≤ G)
    (Admissible : ℕ → (V → X) → (V → X) → Prop)
    (relative : ∀ J : Subgroup (derivedIn H r), J.FiniteIndex →
      ∃ n, ∀ source target, Admissible n source target →
        ∃ w : A, w ∈ J.map (derivedIn H r).subtype ∧
          ∀ x, w • source x = target x) : ExtensionProperty G Admissible := by
  intro L hL
  let : L.FiniteIndex := hL
  let J : Subgroup (derivedIn H r) :=
    M ⊓ (L.map G.subtype).comap (derivedIn H r).subtype
  have hJ : J.FiniteIndex := derived_intersection_finiteIndex H G r M hMG L
  obtain ⟨n, hn⟩ := relative J hJ
  refine ⟨n, fun source target h => ?_⟩
  obtain ⟨w, hw, hact⟩ := hn source target h
  obtain ⟨d, hd, rfl⟩ := hw
  exact ⟨d, hd.2, hact⟩

end DerivedCopyExtension
