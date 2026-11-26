import Mathlib

/-! A transfer proof of the lifting lemma for central infinite cyclic kernels. -/

namespace CentralPerfectLift

open scoped IsMulCommutative

variable {E P : Type*} [Group E] [Group P]

/-- For a central infinite cyclic kernel of finite index, its intersection with the
commutator subgroup is trivial. This is the integral form of the transfer argument. -/
theorem commutator_inter_kernel_trivial (π : E →* P) [Finite P]
    (z : E) (hz : ¬ IsOfFinOrder z)
    (hker : π.ker = Subgroup.zpowers z) (hcentral : z ∈ Subgroup.center E)
    {x : E} (hx : x ∈ commutator E) (hπ : π x = 1) : x = 1 := by
  let K := π.ker
  let : K.FiniteIndex := by dsimp [K]; infer_instance
  let : IsMulCommutative K := by
    rw [show K = Subgroup.zpowers z from hker]
    exact Subgroup.zpowers_isMulCommutative z
  let t : E →* K := MonoidHom.transfer (MonoidHom.id K)
  have ht : t x = 1 := Abelianization.commutator_subset_ker t hx
  have hxK : x ∈ K := hπ
  have hxc : x ∈ Subgroup.center E := by
    change x ∈ π.ker at hxK
    rw [hker, Subgroup.mem_zpowers_iff] at hxK
    obtain ⟨n, rfl⟩ := hxK
    exact (Subgroup.center E).zpow_mem hcentral n
  have hpow : t x = ⟨x ^ K.index, MonoidHom.transfer_eq_pow_aux x (fun k g _ => by
      have hc : g * x ^ k = x ^ k * g := (Subgroup.mem_center_iff.mp ((Subgroup.center E).pow_mem hxc k)) g
      calc
        g⁻¹ * x ^ k * g = g⁻¹ * (g * x ^ k) := by rw [hc]; simp [mul_assoc]
        _ = x ^ k := by simp)⟩ := by
    apply MonoidHom.transfer_eq_pow
    intro k g _
    have hc : g * x ^ k = x ^ k * g := (Subgroup.mem_center_iff.mp ((Subgroup.center E).pow_mem hxc k)) g
    calc
      g⁻¹ * x ^ k * g = g⁻¹ * (g * x ^ k) := by rw [hc]; simp [mul_assoc]
      _ = x ^ k := by simp
  have hxpow : x ^ K.index = 1 := by
    have := congrArg Subtype.val (hpow.symm.trans ht)
    simpa using this
  change x ∈ π.ker at hxK
  rw [hker, Subgroup.mem_zpowers_iff] at hxK
  obtain ⟨n, hn⟩ := hxK
  have hnzero : n = 0 := by
    apply mul_right_cancel₀ (show (K.index : ℤ) ≠ 0 by exact_mod_cast (Subgroup.FiniteIndex.index_ne_zero (H := K)))
    have h : z ^ (n * (K.index : ℤ)) = 1 := by
      rw [zpow_mul, zpow_natCast, hn, hxpow]
    have hi := (injective_zpow_iff_not_isOfFinOrder.mpr hz) (h.trans (zpow_zero z).symm)
    simpa using hi
  simpa [hnzero] using hn.symm

/-- A surjection onto a finite perfect group with a central infinite cyclic kernel
has a unique homomorphic section. -/
theorem existsUnique_section (π : E →* P) [Finite P] [Group.IsPerfect P]
    (hπ : Function.Surjective π) (z : E) (hz : ¬ IsOfFinOrder z)
    (hker : π.ker = Subgroup.zpowers z) (hcentral : z ∈ Subgroup.center E) :
    ∃! s : P →* E, π.comp s = MonoidHom.id P := by
  let C := commutator E
  let f : C →* P := π.domRestrict C
  have hf_surj : Function.Surjective f := by
    have hmap : C.map π = ⊤ := by
      dsimp [C]
      rw [map_commutator_of_surjective hπ, Group.IsPerfect.commutator_eq_top]
    intro p
    have hp : p ∈ C.map π := by rw [hmap]; trivial
    obtain ⟨e, he, heq⟩ := Subgroup.mem_map.mp hp
    exact ⟨⟨e, he⟩, heq⟩
  have hf_inj : Function.Injective f := by
    apply (MonoidHom.ker_eq_bot_iff f).mp
    apply le_antisymm
    · intro x hx
      apply Subgroup.mem_bot.mpr
      apply Subtype.ext
      exact commutator_inter_kernel_trivial π z hz hker hcentral x.2 hx
    · exact bot_le
  let e : C ≃* P := MulEquiv.ofBijective f ⟨hf_inj, hf_surj⟩
  let s : P →* E := C.subtype.comp e.symm.toMonoidHom
  have hs : π.comp s = MonoidHom.id P := by
    ext p
    exact e.apply_symm_apply p
  refine ⟨s, hs, ?_⟩
  intro r hr
  have hrC : r.range ≤ C := by
    have hmap : (commutator P).map r ≤ C := by
      rw [map_commutator_eq]
      exact Subgroup.commutator_mono (le_top : r.range ≤ ⊤) (le_top : r.range ≤ ⊤)
    simpa [Group.IsPerfect.commutator_eq_top, Subgroup.map_top] using hmap
  ext p
  have heq : f ⟨r p, hrC ⟨p, rfl⟩⟩ = f ⟨s p, by exact (e.symm p).2⟩ :=
    congrArg (fun h : P →* P => h p) (hr.trans hs.symm)
  exact congrArg Subtype.val (hf_inj heq)

/-- Every finite perfect subgroup of the quotient has a unique lift, expressed as a
homomorphic section of its inclusion. No finiteness assumption is made on the whole quotient. -/
theorem existsUnique_subgroup_section {Q : Type*} [Group Q] (π : E →* Q)
    (hπ : Function.Surjective π) (z : E) (hz : ¬ IsOfFinOrder z)
    (hker : π.ker = Subgroup.zpowers z) (hcentral : z ∈ Subgroup.center E)
    (H : Subgroup Q) [Finite H] [Group.IsPerfect H] :
    ∃! s : H →* E, π.comp s = H.subtype := by
  let T : Subgroup E := H.comap π
  have hzT : z ∈ T := by
    change π z ∈ H
    have : π z = 1 := by
      have : z ∈ π.ker := by rw [hker]; exact Subgroup.mem_zpowers z
      exact this
    rw [this]; exact H.one_mem
  let zT : T := ⟨z, hzT⟩
  let q : T →* H := (π.comp T.subtype).codRestrict H (fun x => x.2)
  have hq : Function.Surjective q := by
    intro x
    obtain ⟨e, he⟩ := hπ x
    exact ⟨⟨e, by change π e ∈ H; rw [he]; exact x.2⟩, Subtype.ext he⟩
  have hzinfinite : ¬ IsOfFinOrder zT := fun h => hz (T.subtype.isOfFinOrder h)
  have hzcentral : zT ∈ Subgroup.center T := by
    apply Subgroup.mem_center_iff.mpr
    intro x
    apply Subtype.ext
    exact Subgroup.mem_center_iff.mp hcentral x
  have hqker : q.ker = Subgroup.zpowers zT := by
    ext x
    rw [MonoidHom.mem_ker]
    change (⟨π x, x.2⟩ : H) = 1 ↔ x ∈ Subgroup.zpowers zT
    rw [Subtype.ext_iff]
    change π x = 1 ↔ x ∈ Subgroup.zpowers zT
    rw [Subgroup.mem_zpowers_iff]
    constructor
    · intro hx
      have hx' : (x : E) ∈ π.ker := hx
      rw [hker, Subgroup.mem_zpowers_iff] at hx'
      obtain ⟨n, hn⟩ := hx'
      exact ⟨n, Subtype.ext hn⟩
    · rintro ⟨n, hn⟩
      have hx' : (x : E) ∈ π.ker := by
        rw [hker, Subgroup.mem_zpowers_iff]
        exact ⟨n, congrArg Subtype.val hn⟩
      exact hx'
  obtain ⟨s, hs, huniq⟩ := existsUnique_section q hq zT hzinfinite hqker hzcentral
  let lift : H →* E := T.subtype.comp s
  have hlift : π.comp lift = H.subtype := by
    ext x
    exact congrArg Subtype.val (congrArg (fun f : H →* H => f x) hs)
  refine ⟨lift, hlift, ?_⟩
  intro r hr
  have hrT : ∀ x, r x ∈ T := by
    intro x
    change π (r x) ∈ H
    have heq := congrArg (fun f : H →* Q => f x) hr
    change π (r x) = (x : Q) at heq
    rw [heq]
    exact x.2
  let rT : H →* T := r.codRestrict T hrT
  have hrTsec : q.comp rT = MonoidHom.id H := by
    ext x
    exact congrArg (fun f : H →* Q => f x) hr
  have : rT = s := huniq rT hrTsec
  ext x
  exact congrArg Subtype.val (congrArg (fun f : H →* T => f x) this)

/-- Subgroup form: there is exactly one subgroup over H on which the projection
is injective (and therefore an isomorphism onto H). -/
theorem existsUnique_lifted_subgroup {Q : Type*} [Group Q] (π : E →* Q)
    (hπ : Function.Surjective π) (z : E) (hz : ¬ IsOfFinOrder z)
    (hker : π.ker = Subgroup.zpowers z) (hcentral : z ∈ Subgroup.center E)
    (H : Subgroup Q) [Finite H] [Group.IsPerfect H] :
    ∃! L : Subgroup E, L.map π = H ∧ Function.Injective (π.domRestrict L) := by
  obtain ⟨s, hs, huniq⟩ := existsUnique_subgroup_section π hπ z hz hker hcentral H
  refine ⟨s.range, ?_, ?_⟩
  · constructor
    · rw [← MonoidHom.range_comp, hs, Subgroup.subtype_range]
    · intro x y heq
      obtain ⟨a, ha⟩ := x.2
      obtain ⟨b, hb⟩ := y.2
      have hab : a = b := by
        apply H.subtype_injective
        have h1 := congrArg (fun f : H →* Q => f a) hs
        have h2 := congrArg (fun f : H →* Q => f b) hs
        change π (s a) = (a : Q) at h1
        change π (s b) = (b : Q) at h2
        change π (x : E) = π (y : E) at heq
        rw [ha] at h1
        rw [hb] at h2
        exact h1.symm.trans (heq.trans h2)
      exact Subtype.ext (ha.symm.trans ((congrArg s hab).trans hb))
  · intro L ⟨hmap, hinj⟩
    let q : L →* H := (π.domRestrict L).codRestrict H (fun x => by
      rw [← hmap]
      exact Subgroup.mem_map.mpr ⟨x, x.2, rfl⟩)
    have hq_inj : Function.Injective q := by
      intro a b hab
      apply hinj
      exact congrArg Subtype.val hab
    have hq_surj : Function.Surjective q := by
      intro x
      have hx : (x : Q) ∈ L.map π := by rw [hmap]; exact x.2
      obtain ⟨a, ha, heq⟩ := Subgroup.mem_map.mp hx
      exact ⟨⟨a, ha⟩, Subtype.ext heq⟩
    let e : L ≃* H := MulEquiv.ofBijective q ⟨hq_inj, hq_surj⟩
    let r : H →* E := L.subtype.comp e.symm.toMonoidHom
    have hr : π.comp r = H.subtype := by
      ext x
      exact congrArg Subtype.val (e.apply_symm_apply x)
    have heq : r = s := huniq r hr
    have hrange : r.range = L := by
      rw [MonoidHom.range_comp]
      have : e.symm.toMonoidHom.range = ⊤ := MonoidHom.range_eq_top.mpr e.symm.surjective
      rw [this, Subgroup.map_top, Subgroup.subtype_range]
    rw [← heq, hrange]

/-- A faithful homomorphism from a finite perfect group into the quotient
lifts uniquely. -/
theorem existsUnique_hom_lift {Q A : Type*} [Group Q] [Group A]
    [Finite A] [Group.IsPerfect A] (π : E →* Q)
    (hπ : Function.Surjective π) (z : E) (hz : ¬ IsOfFinOrder z)
    (hker : π.ker = Subgroup.zpowers z) (hcentral : z ∈ Subgroup.center E)
    (s : A →* Q) (hsinj : Function.Injective s) :
    ∃! t : A →* E, π.comp t = s := by
  let H := s.range
  let : Finite H := Finite.of_surjective s.rangeRestrict s.rangeRestrict_surjective
  let : Group.IsPerfect H := Group.IsPerfect.range s
  obtain ⟨l, hl, hluniq⟩ := existsUnique_subgroup_section π hπ z hz hker hcentral H
  let e : A ≃* H := MulEquiv.ofBijective s.rangeRestrict
    ⟨fun x y he => hsinj (congrArg Subtype.val he), s.rangeRestrict_surjective⟩
  let t : A →* E := l.comp e.toMonoidHom
  have ht : π.comp t = s := by
    ext a
    exact congrArg (fun f : H →* Q => f (e a)) hl
  refine ⟨t, ht, ?_⟩
  intro r hr
  let rH : H →* E := r.comp e.symm.toMonoidHom
  have hrH : π.comp rH = H.subtype := by
    ext x
    have heq := congrArg (fun f : A →* Q => f (e.symm x)) hr
    have he := congrArg Subtype.val (e.apply_symm_apply x)
    exact heq.trans he
  have heq := hluniq rH hrH
  ext a
  have h := congrArg (fun f : H →* E => f (e a)) heq
  simpa [rH, t] using h

/-- Split permutation factorizations lift along the central cyclic quotient.
The faithful map `j` can be the natural inclusion of an alternating group into a
symmetric group; perfection and finiteness are explicit properties of its domain. -/
theorem transport_split_permutation {Q A Ω : Type*} [Group Q] [Group A]
    [Finite A] [Group.IsPerfect A] (π : E →* Q)
    (hπ : Function.Surjective π) (z : E) (hz : ¬ IsOfFinOrder z)
    (hker : π.ker = Subgroup.zpowers z) (hcentral : z ∈ Subgroup.center E)
    (ρ : Q →* Equiv.Perm Ω) (j : A →* Equiv.Perm Ω)
    (hjinj : Function.Injective j) (s : A →* Q) (hs : ρ.comp s = j) :
    ∃! t : A →* E, π.comp t = s ∧ (ρ.comp π).comp t = j := by
  have hsinj : Function.Injective s := by
    intro a b hab
    apply hjinj
    have h1 := congrArg (fun f : A →* Equiv.Perm Ω => f a) hs
    have h2 := congrArg (fun f : A →* Equiv.Perm Ω => f b) hs
    exact h1.symm.trans ((congrArg ρ hab).trans h2)
  obtain ⟨t, ht, htuniq⟩ := existsUnique_hom_lift π hπ z hz hker hcentral s hsinj
  refine ⟨t, ⟨ht, ?_⟩, ?_⟩
  · calc
      (ρ.comp π).comp t = ρ.comp (π.comp t) := rfl
      _ = ρ.comp s := congrArg (ρ.comp ·) ht
      _ = j := hs
  · intro u hu
    exact htuniq u hu.1

/-- Equivalence of split factorizations upstairs and downstairs when the upstairs
permutation action is obtained by pulling back the quotient action. -/
theorem split_permutation_iff {Q A Ω : Type*} [Group Q] [Group A]
    [Finite A] [Group.IsPerfect A] (π : E →* Q)
    (hπ : Function.Surjective π) (z : E) (hz : ¬ IsOfFinOrder z)
    (hker : π.ker = Subgroup.zpowers z) (hcentral : z ∈ Subgroup.center E)
    (ρ : Q →* Equiv.Perm Ω) (j : A →* Equiv.Perm Ω)
    (hjinj : Function.Injective j) :
    (∃ s : A →* Q, ρ.comp s = j) ↔
    (∃ t : A →* E, (ρ.comp π).comp t = j) := by
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨t, ht, _⟩ := transport_split_permutation π hπ z hz hker hcentral ρ j hjinj s hs
    exact ⟨t, ht.2⟩
  · rintro ⟨t, ht⟩
    exact ⟨π.comp t, ht⟩

end CentralPerfectLift
