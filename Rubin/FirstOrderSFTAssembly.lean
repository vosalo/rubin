import Rubin.FirstOrderSFT
import Rubin.FirstOrderLocalCommutation
import Rubin.OrbitRecognition
import Rubin.ShiftModel

/-! The finite-group rigidity input and a formulation on the actual
 two-sided subshift automorphism group. The orbit-section and the
 dynamical construction in the missing-degree case are interfaces. -/

namespace Rubin.FirstOrderSFT

open FirstOrder FirstOrder.Language Filter

local instance (G : Type) [Group G] : groupLanguage.Structure G := groupStructure G

abbrev targetGroup (m : ℕ) := Equiv.Perm (Fin m)
abbrev targetAlt (m : ℕ) := alternatingGroup (Fin m)

/-- Sequential choice of a finite increasing list of comparison stages.
No bound on the indices themselves is required. -/
theorem finite_comparison_stages (P : ℕ → Prop) (R : ℕ → ℕ → Prop)
    (hP : ∀ᶠ i in atTop, P i)
    (hR : ∀ i, P i → ∀ᶠ j in atTop, R i j) (n : ℕ) :
    ∃ stages : List ℕ, stages.length = n ∧
      (∀ i ∈ stages, P i) ∧ stages.Pairwise (fun i j => i < j ∧ R i j) := by
  induction n with
  | zero => exact ⟨[], by simp⟩
  | succ n ih =>
    obtain ⟨stages, hlen, hold, hpair⟩ := ih
    have hnext : ∀ᶠ j in atTop, ∀ i ∈ stages, i < j ∧ R i j := by
      have h : ∀ᶠ j in atTop, ∀ i ∈ stages.toFinset, i < j ∧ R i j :=
        (Filter.eventually_all_finset stages.toFinset).2 (by
          intro i hi
          have hlt : ∀ᶠ j in atTop, i < j :=
            Filter.eventually_atTop.2 ⟨i + 1, fun _ hj => Nat.lt_of_succ_le hj⟩
          exact hlt.and (hR i (hold i (List.mem_toFinset.mp hi))))
      simpa only [List.mem_toFinset] using h
    obtain ⟨j, hjP, hjR⟩ := (hP.and hnext).exists
    refine ⟨stages ++ [j], by simp [hlen], ?_, ?_⟩
    · intro i hi
      rcases List.mem_append.mp hi with hi | hi
      · exact hold i hi
      · simpa only [List.mem_singleton.mp hi] using hjP
    · apply List.pairwise_append.mpr
      refine ⟨hpair, by simp, ?_⟩
      intro i hi k hk
      simpa only [List.mem_singleton.mp hk] using hjR i hi

/-- In the natural symmetric group, the alternating comparisons used
by the finite obstruction detect the identity. -/
theorem alternating_diagonal_rigid (m : ℕ) (hm : 7 ≤ m) :
    DiagonalRigid (targetGroup m) (targetAlt m) := by
  have h5 : 5 ≤ Nat.card (Fin m) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fin]
    omega
  let D := targetAlt m
  change DiagonalRigid (targetGroup m) D
  letI : D.Normal := alternatingGroup.normal
  letI : IsSimpleGroup D := alternatingGroup.isSimpleGroup h5
  letI : Group.IsPerfect D := ⟨commutator_alternatingGroup_eq_top h5⟩
  have hD : D ≠ ⊥ := by
    intro he
    obtain ⟨d, hd⟩ := exists_ne (1 : D)
    have hmem : (d : targetGroup m) ∈ (⊥ : Subgroup (targetGroup m)) :=
      (le_of_eq he) d.property
    exact hd (Subtype.ext (Subgroup.mem_bot.mp hmem))
  have hcent : Subgroup.centralizer (D : Set (targetGroup m)) = ⊥ :=
    OrbitRecognition.alternating_centralizer_bot h5
  apply diagonalRigid_of_conjugate_centralizer
  intro d hd
  apply FirstOrderLocalCommutation.obstruction_of_no_normalized_abelian D
    (FirstOrderLocalCommutation.no_abelian_normalized_by_simple D hD hcent) d
  intro a ha
  exact (hd ⟨a, ha⟩).symm

/-- The first-order sentence recognizes the actual least-period orbit degree,
conditional on the split action and the finite construction in the missing
degree case. These two hypotheses are the dynamical parts of the paper.
The statement holds for any subgroup, and hence in particular for every
finite-index subgroup of the actual automorphism group. -/
theorem recognizes_orbit_degree_of_dynamical_inputs
    {α : Type} [TopologicalSpace α] (X : ShiftModel.Subshift α)
    (H : Subgroup (ShiftModel.Aut X)) (m : ℕ) (hm : 7 ≤ m)
    {q E : ℕ} (w : Word q) (c : targetAlt m) (hc : c ≠ 1)
    (law : ∀ a : Fin q → targetGroup m, @wordValue (targetGroup m) _ _ w a = 1)
    (present : (∃ d : ℕ, ShiftModel.orbitCount X d = m) →
      ∃ (π : H →* targetGroup m) (s : targetAlt m →* H),
        ∀ a : targetAlt m, π (s a) = a.val)
    (missing : (¬ ∃ d : ℕ, ShiftModel.orbitCount X d = m) →
      ∀ x : targetAlt m → H, (∀ a b, x a * x b = x (a * b)) →
        Function.Injective x →
        Nonempty (DynamicalInterface (A := targetAlt m) (E := E) w c x)) :
    (separator (A := targetAlt m) (E := E) w c).Realize H ↔
      ∃ d : ℕ, ShiftModel.orbitCount X d = m := by
  constructor
  · intro h
    by_contra absent
    obtain ⟨x, hmul, hinj, hno⟩ := (realize_separator w c).1 h
    obtain ⟨data⟩ := missing absent x hmul hinj
    obtain ⟨z, hz⟩ := data.build_badSystem w c x
    exact hno z hz
  · intro h
    obtain ⟨π, s, hs⟩ := present h
    exact separator_of_finite_law w c hc (alternating_diagonal_rigid m hm) π s hs law

end Rubin.FirstOrderSFT
