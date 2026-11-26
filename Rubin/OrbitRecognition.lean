import Mathlib

/-! Algebraic reductions for periodic-orbit recognition.  The dynamical statements
are isolated below and are not asserted as axioms. -/

open Subgroup

namespace OrbitRecognition

variable {G Q : Type*} [Group G] [Group Q]

/-- A nonzero normal subgroup of a group with a centerless simple normal
subgroup meets that subgroup in the whole subgroup. -/
theorem simple_normal_le_of_nontrivial (A N : Subgroup Q)
    [A.Normal] [N.Normal] [IsSimpleGroup A]
    (hcent : centralizer (A : Set Q) = ⊥) (hN : N ≠ ⊥) : A ≤ N := by
  let J : Subgroup A := N.subgroupOf A
  have hJ : J = ⊥ ∨ J = ⊤ := Subgroup.Normal.eq_bot_or_eq_top J
  rcases hJ with hJ | hJ
  · have hNA : N ⊓ A = ⊥ := by
      apply le_antisymm
      · intro x hx
        have hxJ : (⟨x, hx.2⟩ : A) ∈ J := hx.1
        rw [hJ] at hxJ
        simpa using hxJ
      · exact bot_le
    have hc : ⁅N, A⁆ = ⊥ := le_antisymm ((commutator_le_inf N A).trans_eq hNA) bot_le
    have hn : N ≤ centralizer (A : Set Q) := commutator_eq_bot_iff_le_centralizer.mp hc
    exact False.elim (hN (le_antisymm (hn.trans_eq hcent) bot_le))
  · intro x hx
    have hxJ : (⟨x, hx⟩ : A) ∈ J := by rw [hJ]; trivial
    exact hxJ

/-- Perfect images survive intersection of two normal subgroups. -/
theorem perfect_le_map_inf (f : G →* Q) (A : Subgroup Q)
    [Group.IsPerfect A] (H K : Subgroup G) [H.Normal] [K.Normal]
    (hH : A ≤ H.map f) (hK : A ≤ K.map f) : A ≤ (H ⊓ K).map f := by
  calc
    A = ⁅A, A⁆ := Subgroup.commutator_eq_self.symm
    _ ≤ ⁅H.map f, K.map f⁆ := commutator_mono hH hK
    _ = (⁅H, K⁆).map f := (map_commutator H K f).symm
    _ ≤ (H ⊓ K).map f := map_mono (commutator_le_inf H K)

theorem normal_finset_inf {ι : Type*} (K : ι → Subgroup G) (s : Finset ι)
    (hK : ∀ i, (K i).Normal) : (s.inf K).Normal := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    haveI := hK i
    haveI := ih
    rw [Finset.inf_insert]
    infer_instance

/-- The same result for an arbitrary finite family, including the empty family. -/
theorem perfect_le_map_finset_inf {ι : Type*} (f : G →* Q) (A : Subgroup Q)
    [Group.IsPerfect A] (K : ι → Subgroup G) (s : Finset ι)
    (hK : ∀ i, (K i).Normal) (h : ∀ i ∈ s, A ≤ (K i).map f)
    (hrange : A ≤ f.range) : A ≤ (s.inf K).map f := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.inf_empty, Subgroup.map_top] using hrange
  | @insert i s hi ih =>
    haveI : (K i).Normal := hK i
    haveI : (s.inf K).Normal := normal_finset_inf K s hK
    rw [Finset.inf_insert]
    exact perfect_le_map_inf f A (K i) (s.inf K)
      (h i (Finset.mem_insert_self _ _))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

/-- A perfect subgroup cannot embed in a commutative subgroup unless it is trivial. -/
theorem perfect_le_commutative_eq_bot (A B : Subgroup Q)
    [Group.IsPerfect A] [IsMulCommutative B] (hAB : A ≤ B) : A = ⊥ := by
  have hc : ⁅A, A⁆ ≤ ⁅B, B⁆ := commutator_mono hAB hAB
  rw [Subgroup.commutator_eq_self, Subgroup.commutator_self_eq_bot_iff.mpr inferInstance] at hc
  exact le_antisymm hc bot_le

/-- A finite family of normal kernels, each surviving as a perfect subgroup,
forces their common intersection to survive. -/
theorem some_kernel_killed (f : G →* Q) (A : Subgroup Q)
    [Group.IsPerfect A] (K : ℕ → Subgroup G) (T : ℕ)
    (hK : ∀ j, (K j).Normal) (hrange : A ≤ f.range)
    (hcomm : IsMulCommutative ((Finset.Icc 1 T |>.inf K).map f))
    (hA : A ≠ ⊥) (hdichotomy : ∀ j ∈ Finset.Icc 1 T,
      (K j).map f = ⊥ ∨ A ≤ (K j).map f) :
    ∃ j ∈ Finset.Icc 1 T, (K j).map f = ⊥ := by
  classical
  by_contra hn
  have hs : ∀ j ∈ Finset.Icc 1 T, A ≤ (K j).map f := by
    intro j hj
    exact (hdichotomy j hj).resolve_left (fun he => hn ⟨j, hj, he⟩)
  have hle := perfect_le_map_finset_inf f A K (Finset.Icc 1 T) hK hs hrange
  letI := hcomm
  exact hA (perfect_le_commutative_eq_bot A _ hle)


/-- The centralizer of the natural alternating action is trivial for degree at least 5. -/
theorem alternating_centralizer_bot {α : Type*} [Fintype α] [DecidableEq α]
    (h5 : 5 ≤ Nat.card α) : centralizer (alternatingGroup α : Set (Equiv.Perm α)) = ⊥ := by
  classical
  apply le_antisymm
  · intro c hc
    rw [Subgroup.mem_bot]
    apply Equiv.Perm.ext
    intro x
    by_contra hcx
    change c x ≠ x at hcx
    have hcard : 3 < Fintype.card α := by simpa [Nat.card_eq_fintype_card] using (show 3 < Nat.card α by omega)
    have hex (s : Finset α) (hs : s.card ≤ 3) : ∃ y, y ∉ s := by
      obtain ⟨y, _, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (s := s) (t := Finset.univ) (by simpa using lt_of_le_of_lt hs hcard)
      exact ⟨y, hy⟩
    obtain ⟨y, hy⟩ := hex {x, c x} (by exact (Finset.card_insert_le _ _).trans (by simp))
    have hyx : y ≠ x := (by simpa using hy : y ≠ x ∧ y ≠ c x).1
    have hyc : y ≠ c x := (by simpa using hy : y ≠ x ∧ y ≠ c x).2
    obtain ⟨z, hz⟩ := hex {x, c x, y} (by
      calc
        _ ≤ ({c x, y} : Finset α).card + 1 := Finset.card_insert_le _ _
        _ ≤ (({y} : Finset α).card + 1) + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) _
        _ = 3 := by simp)
    have hzx : z ≠ x := (by simpa using hz : z ≠ x ∧ z ≠ c x ∧ z ≠ y).1
    have hzc : z ≠ c x := (by simpa using hz : z ≠ x ∧ z ≠ c x ∧ z ≠ y).2.1
    have hzy : z ≠ y := (by simpa using hz : z ≠ x ∧ z ≠ c x ∧ z ≠ y).2.2
    let t : Equiv.Perm α := Equiv.swap (c x) y * Equiv.swap y z
    have ht : t ∈ alternatingGroup α := by
      rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_mul,
        Equiv.Perm.sign_swap hyc.symm, Equiv.Perm.sign_swap hzy.symm]
      simp
    have htx : t x = x := by
      simp [t, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne,
        hyx.symm, hzx.symm, hcx.symm]
    have htc : t (c x) = y := by
      simp [t, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne,
        hyc.symm, hzc.symm]
    have hcomm := (Subgroup.mem_centralizer_iff.mp hc) t ht
    have he := congrArg (fun p : Equiv.Perm α => p x) hcomm
    simp only [Equiv.Perm.mul_apply] at he
    rw [htx, htc] at he
    exact hyc he
  · exact bot_le


/-- BB 2.10(v), for an arbitrary intermediate permutation group. -/
theorem alternating_le_normal_or_bot {α : Type*} [Fintype α] [DecidableEq α]
    (h5 : 5 ≤ Nat.card α) (D : Subgroup (Equiv.Perm α))
    (hAD : alternatingGroup α ≤ D) (N : Subgroup D) [N.Normal] :
    N = ⊥ ∨ alternatingGroup α ≤ N.map D.subtype := by
  let A : Subgroup D := (alternatingGroup α).subgroupOf D
  haveI : A.Normal := inferInstance
  haveI : IsSimpleGroup (alternatingGroup α) := alternatingGroup.isSimpleGroup h5
  haveI : IsSimpleGroup A := (subgroupOfEquivOfLe hAD).isSimpleGroup
  have hcent : centralizer (A : Set D) = ⊥ := by
    apply le_antisymm
    · intro c hc
      apply Subgroup.mem_bot.mpr
      apply Subtype.ext
      have hc' : (c : Equiv.Perm α) ∈ centralizer (alternatingGroup α : Set (Equiv.Perm α)) := by
        rw [Subgroup.mem_centralizer_iff]
        intro a ha
        have e := (Subgroup.mem_centralizer_iff.mp hc) (⟨a, hAD ha⟩ : D) ha
        exact congrArg Subtype.val e
      rw [alternating_centralizer_bot h5, Subgroup.mem_bot] at hc'
      exact hc'
    · exact bot_le
  by_cases hn : N = ⊥
  · exact Or.inl hn
  · right
    have h := simple_normal_le_of_nontrivial A N hcent hn
    have hm : A.map D.subtype ≤ N.map D.subtype := map_mono h
    simpa [A, map_subgroupOf_eq_of_le hAD] using hm

/-- A split alternating action makes the alternating subgroup lie in the image. -/
theorem alternating_le_range_of_split {α : Type*} [Fintype α] [DecidableEq α]
    (ρ : G →* Equiv.Perm α) (s : alternatingGroup α →* G)
    (hs : ∀ a, ρ (s a) = a) : alternatingGroup α ≤ ρ.range := by
  intro a ha
  exact ⟨s ⟨a, ha⟩, hs ⟨a, ha⟩⟩

/-- A normal subgroup image is either killed or contains the natural alternating group. -/
theorem normal_image_alternating_dichotomy {α : Type*} [Fintype α] [DecidableEq α]
    (h5 : 5 ≤ Nat.card α) (ρ : G →* Equiv.Perm α)
    (hA : alternatingGroup α ≤ ρ.range) (K : Subgroup G) [K.Normal] :
    K.map ρ = ⊥ ∨ alternatingGroup α ≤ K.map ρ := by
  let N : Subgroup ρ.range := K.map ρ.rangeRestrict
  haveI : N.Normal := Subgroup.Normal.map inferInstance _ ρ.rangeRestrict_surjective
  have hmap : N.map ρ.range.subtype = K.map ρ := by
    ext x
    simp only [N, Subgroup.mem_map]
    constructor
    · rintro ⟨y, ⟨g, hg, rfl⟩, rfl⟩
      exact ⟨g, hg, rfl⟩
    · rintro ⟨g, hg, rfl⟩
      exact ⟨ρ.rangeRestrict g, ⟨g, hg, rfl⟩, rfl⟩
  rcases alternating_le_normal_or_bot h5 ρ.range hA N with h | h
  · left
    rw [← hmap, h]
    exact Subgroup.map_bot _
  · right
    simpa [hmap] using h

/-- Pulling back the image dichotomy: any normal image not containing the
alternating action is trivial. -/
theorem normal_image_killed {α : Type*} [Fintype α] [DecidableEq α]
    (h5 : 5 ≤ Nat.card α) (ρ : G →* Equiv.Perm α)
    (hA : alternatingGroup α ≤ ρ.range) (K : Subgroup G) [K.Normal]
    (hsmall : ¬ alternatingGroup α ≤ K.map ρ) : K ≤ ρ.ker := by
  apply (Subgroup.map_eq_bot_iff K).mp
  exact (normal_image_alternating_dichotomy h5 ρ hA K).resolve_right hsmall


section Actions
variable {X : Type*} (act : G →* Equiv.Perm X)

/-- Pointwise stabilizer for an actual permutation representation. -/
def pointwise (W : Set X) : Subgroup G := (fixingSubgroup (Equiv.Perm X) W).comap act

@[simp] theorem mem_pointwise (W : Set X) (g : G) :
    g ∈ pointwise act W ↔ ∀ x ∈ W, act g x = x := by
  change act g ∈ fixingSubgroup (Equiv.Perm X) W ↔ _
  simpa using (mem_fixingSubgroup_iff (Equiv.Perm X) (m := act g) (s := W))

/-- An invariant set has a normal pointwise stabilizer. -/
theorem pointwise_normal (P : Set X)
    (hinv : ∀ g x, x ∈ P → act g x ∈ P) : (pointwise act P).Normal := by
  constructor
  intro n hn g
  rw [mem_pointwise] at hn ⊢
  intro x hx
  have h := hn (act g⁻¹ x) (hinv g⁻¹ x hx)
  simp only [map_mul, map_inv, Equiv.Perm.mul_apply] at *
  rw [h]
  simp

/-- Property (E), specialized to a fixed subsystem and kernel: an element
fixing P has a kernel element with the same restriction to W. -/
def ExtensionOn (ρ : G →* Q) (W P : Set X) : Prop :=
  ∀ g ∈ pointwise act P, ∃ u ∈ ρ.ker, ∀ x ∈ W, act u x = act g x

/-- The extension property puts the image of the periodic point stabilizer
inside the image of the subsystem stabilizer. -/
theorem periodic_image_le_subsystem_image (ρ : G →* Q) (W P : Set X)
    (hext : ExtensionOn act ρ W P) :
    (pointwise act P).map ρ ≤ (pointwise act W).map ρ := by
  rintro y ⟨g, hg, rfl⟩
  obtain ⟨u, hu, hagree⟩ := hext g hg
  refine ⟨u⁻¹ * g, ?_, ?_⟩
  · change u⁻¹ * g ∈ pointwise act W
    rw [mem_pointwise]
    intro x hx
    simp only [map_mul, map_inv, Equiv.Perm.mul_apply]
    rw [← hagree x hx]
    simp
  · have hu' : ρ u = 1 := hu
    simp [hu']

/-- First recognition step: the common periodic pointwise stabilizer is killed.
No normality of the subsystem stabilizer is required. -/
theorem kill_periodic_stabilizer {α : Type*} [Fintype α] [DecidableEq α]
    (h5 : 5 ≤ Nat.card α) (ρ : G →* Equiv.Perm α)
    (hA : alternatingGroup α ≤ ρ.range) (W P : Set X)
    (hinv : ∀ g x, x ∈ P → act g x ∈ P)
    (hext : ExtensionOn act ρ W P)
    (hsmall : ¬ alternatingGroup α ≤ (pointwise act W).map ρ) :
    pointwise act P ≤ ρ.ker := by
  haveI := pointwise_normal act P hinv
  apply normal_image_killed h5 ρ hA (pointwise act P)
  intro h
  exact hsmall (h.trans (periodic_image_le_subsystem_image act ρ W P hext))

/-- If the action of K on P is commutative modulo its pointwise stabilizer,
and that stabilizer is killed by ρ, then the image of K is commutative. -/
theorem image_commutative_of_pointwise_commute (ρ : G →* Q)
    (P : Set X) (K : Subgroup G) (hkill : pointwise act P ≤ ρ.ker)
    (hinv : ∀ g x, x ∈ P → act g x ∈ P)
    (hcomm : ∀ g ∈ K, ∀ h ∈ K, ∀ x ∈ P, act (g * h) x = act (h * g) x) :
    IsMulCommutative (K.map ρ) := by
  apply Subgroup.commutator_self_eq_bot_iff.mp
  rw [← Subgroup.map_commutator]
  apply (Subgroup.map_eq_bot_iff _).mpr
  apply Subgroup.commutator_le.mpr
  intro g hg h hh
  apply hkill
  rw [mem_pointwise]
  intro x hx
  have he := hcomm g hg h hh (act (g⁻¹ * h⁻¹) x) (hinv (g⁻¹ * h⁻¹) x hx)
  simp only [map_mul, map_inv, Equiv.Perm.mul_apply] at he
  have he' : (act g) ((act h) ((act g)⁻¹ ((act h)⁻¹ x))) = x := by
    simpa using he
  simp only [commutatorElement_def, map_mul, map_inv, Equiv.Perm.mul_apply]
  exact he'


/-- If two shift-commuting maps preserve the orbit of x individually,
they commute at x. This proves the cyclic-rotation argument pointwise. -/
theorem commute_on_orbit_point (σ a b : Equiv.Perm X)
    (ha : Commute a σ) (hb : Commute b σ) (x : X)
    (hax : ∃ i : ℤ, a x = (σ ^ i) x)
    (hbx : ∃ j : ℤ, b x = (σ ^ j) x) :
    (a * b) x = (b * a) x := by
  obtain ⟨i, hi⟩ := hax
  obtain ⟨j, hj⟩ := hbx
  have hai := congrArg (fun p : Equiv.Perm X => p x) (ha.zpow_right j).eq
  have hbi := congrArg (fun p : Equiv.Perm X => p x) (hb.zpow_right i).eq
  simp only [Equiv.Perm.mul_apply] at hai hbi ⊢
  rw [hj, hai, hi, hbi, hj]
  exact congrArg (fun p : Equiv.Perm X => p x) ((Commute.refl σ).zpow_zpow j i).eq

/-- Individual orbit kernel, under the explicitly stated cyclic-rotation
property for their common kernel. -/
theorem kill_one_orbit_kernel {α : Type*} [Fintype α] [DecidableEq α]
    (h5 : 5 ≤ Nat.card α) (ρ : G →* Equiv.Perm α)
    (hA : alternatingGroup α ≤ ρ.range) (W P : Set X)
    (hinv : ∀ g x, x ∈ P → act g x ∈ P)
    (hext : ExtensionOn act ρ W P)
    (hsmall : ¬ alternatingGroup α ≤ (pointwise act W).map ρ)
    (Orb : ℕ → Type*) (π : ∀ j, G →* Equiv.Perm (Orb j)) (T : ℕ)
    (hrotation : ∀ g ∈ (Finset.Icc 1 T).inf (fun j => (π j).ker),
      ∀ h ∈ (Finset.Icc 1 T).inf (fun j => (π j).ker),
      ∀ x ∈ P, act (g * h) x = act (h * g) x) :
    ∃ j ∈ Finset.Icc 1 T, (π j).ker ≤ ρ.ker := by
  let K : ℕ → Subgroup G := fun j => (π j).ker
  let A : Subgroup (Equiv.Perm α) := alternatingGroup α
  haveI : Group.IsPerfect A := ⟨commutator_alternatingGroup_eq_top h5⟩
  haveI : IsSimpleGroup A := alternatingGroup.isSimpleGroup h5
  have hne : A ≠ ⊥ := Subgroup.nontrivial_iff_ne_bot A |>.mp inferInstance
  have hkill := kill_periodic_stabilizer act h5 ρ hA W P hinv hext hsmall
  have hcomm := image_commutative_of_pointwise_commute act ρ P
    ((Finset.Icc 1 T).inf K) hkill hinv hrotation
  have hdich : ∀ j ∈ Finset.Icc 1 T, (K j).map ρ = ⊥ ∨ A ≤ (K j).map ρ := by
    intro j hj
    exact normal_image_alternating_dichotomy h5 ρ hA (K j)
  obtain ⟨j, hj, hk⟩ := some_kernel_killed ρ A K T (fun _ => inferInstance)
    hA hcomm hne hdich
  exact ⟨j, hj, (Subgroup.map_eq_bot_iff (K j)).mp hk⟩

/-- Any representation whose kernel contains the orbit kernel factors through
the actual image of that orbit representation. -/
theorem factors_through_range {Y : Type*} (π : G →* Equiv.Perm Y) (ρ : G →* Q)
    (hker : π.ker ≤ ρ.ker) :
    ∃ f : π.range →* Q, ∀ g, f (π.rangeRestrict g) = ρ g := by
  let e := QuotientGroup.quotientKerEquivRange π
  let f : π.range →* Q := (QuotientGroup.lift π.ker ρ hker).comp e.symm.toMonoidHom
  refine ⟨f, ?_⟩
  intro g
  change (QuotientGroup.lift π.ker ρ hker) (e.symm (π.rangeRestrict g)) = ρ g
  have he : e.symm (π.rangeRestrict g) = (g : G ⧸ π.ker) := by
    apply e.injective
    rw [e.apply_symm_apply]
    change π.rangeRestrict g = QuotientGroup.rangeKerLift π (g : G ⧸ π.ker)
    rfl
  rw [he]
  exact QuotientGroup.lift_mk π.ker hker g


/-- Rotation hypotheses on each short orbit imply the required commutativity,
not merely a formal abelian-quotient assumption. -/
theorem rotations_commute_on_periodic_set (σ : Equiv.Perm X) (P : Finset X)
    (K : Subgroup G) (hshift : ∀ g, Commute (act g) σ)
    (hrot : ∀ g ∈ K, ∀ x ∈ P, ∃ i : ℤ, act g x = (σ ^ i) x) :
    ∀ g ∈ K, ∀ h ∈ K, ∀ x ∈ (P : Set X),
      act (g * h) x = act (h * g) x := by
  intro g hg h hh x hx
  simpa only [map_mul] using commute_on_orbit_point σ (act g) (act h)
    (hshift g) (hshift h) x (hrot g hg x hx) (hrot h hh x hx)

/-- Finite-point/finite-orbit formulation of the algebraic reduction, with
an explicit split alternating section and actual rotation hypotheses. -/
theorem split_action_kills_orbit_kernel {α : Type*} [Fintype α] [DecidableEq α]
    (h5 : 5 ≤ Nat.card α) (ρ : G →* Equiv.Perm α)
    (s : alternatingGroup α →* G) (hs : ∀ a, ρ (s a) = a)
    (W : Set X) (P : Finset X) (σ : Equiv.Perm X)
    (hinv : ∀ g x, x ∈ P → act g x ∈ P)
    (hext : ExtensionOn act ρ W P)
    (hsmall : ¬ alternatingGroup α ≤ (pointwise act W).map ρ)
    (Orb : ℕ → Type*) [∀ j, Fintype (Orb j)]
    (π : ∀ j, G →* Equiv.Perm (Orb j)) (T : ℕ)
    (hshift : ∀ g, Commute (act g) σ)
    (hrot : ∀ g ∈ (Finset.Icc 1 T).inf (fun j => (π j).ker),
      ∀ x ∈ P, ∃ i : ℤ, act g x = (σ ^ i) x) :
    ∃ j ∈ Finset.Icc 1 T, (π j).ker ≤ ρ.ker := by
  apply kill_one_orbit_kernel act h5 ρ (alternating_le_range_of_split ρ s hs)
    W P hinv hext hsmall Orb π T
  exact rotations_commute_on_periodic_set act σ P _ hshift hrot


/-- The rotation hypothesis follows from actual equivariant orbit classifiers.
`none` represents points not of that period. -/
theorem common_orbit_kernel_rotates (σ : Equiv.Perm X) (P : Finset X)
    (Orb : ℕ → Type*) (π : ∀ j, G →* Equiv.Perm (Orb j)) (T : ℕ)
    (orbit : ∀ j, X → Option (Orb j))
    (equivariant : ∀ j g x, orbit j (act g x) = (orbit j x).map (π j g))
    (cover : ∀ x ∈ P, ∃ j ∈ Finset.Icc 1 T, orbit j x ≠ none)
    (classifies : ∀ j x, orbit j x ≠ none → ∀ y,
      orbit j y = orbit j x → ∃ k : ℤ, y = (σ ^ k) x) :
    ∀ g ∈ (Finset.Icc 1 T).inf (fun j => (π j).ker),
      ∀ x ∈ P, ∃ i : ℤ, act g x = (σ ^ i) x := by
  intro g hg x hx
  obtain ⟨j, hj, hxj⟩ := cover x hx
  have hgj : g ∈ (π j).ker := (Finset.inf_le (f := fun j => (π j).ker) hj) hg
  have hπ : π j g = 1 := hgj
  apply classifies j x hxj (act g x)
  rw [equivariant, hπ]
  cases orbit j x <;> rfl

/-- End-to-end finite-orbit kernel theorem, with equivariant classifiers
which identify equality of orbit labels with being a shift translate. -/
theorem split_action_kills_classified_orbit_kernel
    {α : Type*} [Fintype α] [DecidableEq α]
    (h5 : 5 ≤ Nat.card α) (ρ : G →* Equiv.Perm α)
    (s : alternatingGroup α →* G) (hs : ∀ a, ρ (s a) = a)
    (W : Set X) (P : Finset X) (σ : Equiv.Perm X)
    (hinv : ∀ g x, x ∈ P → act g x ∈ P)
    (hext : ExtensionOn act ρ W P)
    (hsmall : ¬ alternatingGroup α ≤ (pointwise act W).map ρ)
    (Orb : ℕ → Type*) [∀ j, Fintype (Orb j)]
    (π : ∀ j, G →* Equiv.Perm (Orb j)) (T : ℕ)
    (hshift : ∀ g, Commute (act g) σ)
    (orbit : ∀ j, X → Option (Orb j))
    (equivariant : ∀ j g x, orbit j (act g x) = (orbit j x).map (π j g))
    (cover : ∀ x ∈ P, ∃ j ∈ Finset.Icc 1 T, orbit j x ≠ none)
    (classifies : ∀ j x, orbit j x ≠ none → ∀ y,
      orbit j y = orbit j x → ∃ k : ℤ, y = (σ ^ k) x) :
    ∃ j ∈ Finset.Icc 1 T, (π j).ker ≤ ρ.ker := by
  apply split_action_kills_orbit_kernel act h5 ρ s hs W P σ hinv hext hsmall Orb π T hshift
  exact common_orbit_kernel_rotates act σ P Orb π T orbit equivariant cover classifies

end Actions

/-! ## Explicit dynamical interfaces (BB, arXiv:2611.30772v1, Lemmas 3.6–3.8)

These are definitions of hypotheses, not theorems or axioms claiming BB's
conclusions. In particular no algebraic recognition conclusion is packaged
into these structures. Continuity and closedness are explicit where used.
-/

section DynamicalInterfaces

variable {A B : Type*} [Fintype A] [DecidableEq A] [TopologicalSpace A] [DiscreteTopology A]

/-- A radius-r window, with integral coordinates. -/
def SameWindow (x y : ℤ → A) (center : ℤ) (r : ℕ) : Prop :=
  ∀ k : ℤ, -(r : ℤ) ≤ k → k ≤ r → x (center + k) = y (center + k)

/-- The window in x occurs in the subsystem W. -/
def WindowOccurs (W : Set (ℤ → A)) (x : ℤ → A) (center : ℤ) (r : ℕ) : Prop :=
  ∃ w ∈ W, SameWindow x w center r

/-- Exact finite-radius and long-block hypotheses of BB 3.6.  The group
action takes place on the actual subtype of configurations in X. -/
structure BB36Hypotheses [Fintype B] (X W : Set (ℤ → A)) (q : A → B)
    (act : G →* Equiv.Perm X) (a : ℕ → G) (r : ℕ → ℕ) where
  proper : W ⊂ X
  X_closed : IsClosed X
  W_closed : IsClosed W
  W_shift_invariant : ∀ w ∈ W, ∀ n : ℤ, (fun k => w (k + n)) ∈ W
  radius_tends : Filter.Tendsto r Filter.atTop Filter.atTop
  W_preserved : ∀ i, Set.image (fun x : X => (act (a i) x).val)
      {x : X | x.val ∈ W} = W
  factor_preserved : ∀ i (x : X) k, q ((act (a i) x).val k) = q (x.val k)
  uniform_local : ∃ C : ℕ, ∀ i (x y : X),
    (∀ k, q (x.val k) = q (y.val k)) →
    SameWindow x.val y.val 0 C → (act (a i) x).val 0 = (act (a i) y).val 0
  long_input_output : ∀ i (x : X), (act (a i) x).val 0 ≠ x.val 0 →
    WindowOccurs W x.val 0 (r i) ∧ WindowOccurs W (act (a i) x).val 0 (r i)

/-- A marked interval starts at `start`, ends at `start + length + 1`,
and has `length` interior slots. -/
structure MarkedIntervals (X : Set (ℤ → A)) (TypeOf : Type*) [Fintype TypeOf]
    [DecidableEq TypeOf] where
  length : TypeOf → ℕ
  left : TypeOf → A
  right : TypeOf → A
  allowed : ∀ t, Finset (Fin (length t) → A)
  marked : X → ℤ → TypeOf → Prop
  bound : ℕ
  mark_radius : ℕ
  bounded_length : ∀ t, length t ≤ bound
  local_marks : ∀ (x y : X) start t,
    SameWindow x.val y.val start mark_radius → (marked x start t ↔ marked y start t)
  endpoints : ∀ (x : X) start t, marked x start t →
    x.val start = left t ∧ x.val (start + length t + 1) = right t
  actual_filling : ∀ (x : X) start t, marked x start t →
    (fun k : Fin (length t) => x.val (start + k.val + 1)) ∈ allowed t
  unique_type : ∀ (x : X) a t u, marked x a t → marked x a u → t = u
  disjoint_interiors : ∀ (x : X) a b t u, marked x a t → marked x b u →
    a ≠ b → ∀ i : Fin (length t), ∀ j : Fin (length u),
      a + i.val + 1 ≠ b + j.val + 1
  no_endpoint_in_interior : ∀ (x : X) a b t u, marked x a t → marked x b u →
    a ≠ b → ∀ i : Fin (length t),
      a + i.val + 1 ≠ b ∧ a + i.val + 1 ≠ b + length u + 1
  replace : ∀ (x : X) start t, marked x start t →
    ∀ fill ∈ allowed t, ∃ y : X,
      (∀ k : Fin (length t), y.val (start + k.val + 1) = fill k) ∧
      (∀ n : ℤ, (∀ k : Fin (length t), n ≠ start + k.val + 1) → y.val n = x.val n) ∧
      (∀ b u, marked y b u ↔ marked x b u)
  no_marks : ∃ x : X, ∀ start t, ¬ marked x start t

/-- The prescribed replacement permutations in BB 3.7.  No conclusion
about their images under ρ is built into this structure. -/
structure FillingPermutations {X : Set (ℤ → A)} {TypeOf : Type*}
    [Fintype TypeOf] [DecidableEq TypeOf] (marks : MarkedIntervals X TypeOf) (p : ℕ) where
  perm : ∀ t, Equiv.Perm (Fin (marks.length t) → A)
  allowed_invariant : ∀ t f, f ∈ marks.allowed t ↔ perm t f ∈ marks.allowed t
  order_divides_p : ∀ t, (perm t) ^ p = 1

/-- A symbolic action by continuous shift-commuting permutations. -/
structure SymbolicAction (X : Set (ℤ → A)) (act : G →* Equiv.Perm X) where
  shift_closed : ∀ x ∈ X, ∀ n : ℤ, (fun k => x (k + n)) ∈ X
  X_closed : IsClosed X
  continuous_action : ∀ g, Continuous (fun x : X => act g x)
  shift_commutes : ∀ g (x : X) (k n : ℤ),
    (act g ⟨(fun j => x.val (j + n)), shift_closed x.val x.property n⟩).val k =
      (act g x).val (k + n)

/-- The survival condition is quantified over actual closed shift-invariant
proper subsets, using their genuine pointwise stabilizers. -/
def Survival {α : Type*} [Fintype α] [DecidableEq α] (X : Set (ℤ → A))
    (act : G →* Equiv.Perm X) (ρ : G →* Equiv.Perm α) : Prop :=
  ∀ W : Set X, IsClosed W → W ≠ Set.univ →
    (∀ (x : X) (n : ℤ) (h : (fun k => x.val (k + n)) ∈ X),
      x ∈ W → (⟨fun k => x.val (k + n), h⟩ : X) ∈ W) →
    alternatingGroup α ≤ (pointwise act W).map ρ

/-- A length-L directed path through the moved vertices. -/
def movedPaths {V : Type*} [Fintype V] [DecidableEq V]
    (edge : V → V → Prop) [DecidableRel edge] (g : Equiv.Perm V)
    (L : ℕ) (v w : V) : Finset (Fin (L + 1) → V) :=
  Finset.univ.filter fun path =>
    path 0 = v ∧ path (Fin.last L) = w ∧
    (∀ i : Fin (L + 1), g (path i) ≠ path i) ∧
    ∀ i : Fin L, edge (path i.castSucc) (path i.succ)

/-- BB 3.8's graph-theoretic input, with independent endpoint translates.
The equality is equality of actual finite path counts, not a recognition result. -/
structure BB38GraphHypotheses {V : Type*} [Fintype V] [DecidableEq V]
    (edge : V → V → Prop) [DecidableRel edge]
    (g : Equiv.Perm V) (p L : ℕ) where
  prime : p.Prime
  positive_L : 1 ≤ L
  order_eq_p : orderOf g = p
  preserves_edge : ∀ v w, edge v w ↔ edge (g v) (g w)
  fixed_configuration : ∃ x : ℤ → V, (∀ k, edge (x k) (x (k + 1))) ∧
    ∀ k, g (x k) = x k
  path_count_invariant : ∀ v w, g v ≠ v → g w ≠ w → ∀ i j : ℕ,
    (movedPaths edge g L v w).card =
      (movedPaths edge g L ((g ^ i) v) ((g ^ j) w)).card

/-- A fixed configuration lies outside the all-moved-vertex subsystem. -/
theorem fixed_configuration_outside_moved {V : Type*} (g : Equiv.Perm V)
    (x : ℤ → V) (hfix : ∀ k, g (x k) = x k) :
    ¬ (∀ k, g (x k) ≠ x k) := by
  intro h
  exact h 0 (hfix 0)

/-- The correction is killed once its finitely many actual factors are killed.
This is the elementary final step after the BB 3.7 filling argument. -/
theorem product_of_kernel_factors (ρ : G →* Q) (factors : List G)
    (hk : ∀ g ∈ factors, ρ g = 1) : ρ factors.prod = 1 := by
  induction factors with
  | nil => simp
  | cons g gs ih =>
    simp only [List.prod_cons, map_mul]
    rw [hk g (by simp), ih (fun x hx => hk x (by simp [hx])), one_mul]


/-- Ambient correction argument from the adapted BB 3.8: a finite product
of elements in a subgroup puts the truncation back in that subgroup. -/
theorem truncation_mem_of_correction {E : Type*} [Group E] (H : Subgroup E)
    (g a : E) (hg : g ∈ H) (cycles : List E)
    (hcycles : ∀ c ∈ cycles, c ∈ H) (hcorrection : g * a⁻¹ = cycles.prod) :
    a ∈ H := by
  have hv : g * a⁻¹ ∈ H := by rw [hcorrection]; exact H.list_prod_mem hcycles
  have hh : (g * a⁻¹)⁻¹ * g ∈ H := H.mul_mem (H.inv_mem hv) hg
  simpa using hh

/-- Formal packaging of the final contradiction, without asserting that the
truncation or filling lemmas have been constructed. -/
theorem contradiction_from_truncation (ρ : G →* Q) (g a v : G)
    (hdecomp : g = v * a) (ha : ρ a = 1) (hv : ρ v = 1) : ρ g = 1 := by
  rw [hdecomp, map_mul, ha, hv, one_mul]

end DynamicalInterfaces
end OrbitRecognition
