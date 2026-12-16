import Rubin.OrbitRecognition

/-! The finite-kernel arguments for group laws and for independence of
periodic-orbit coordinates. The dynamics and periodic sections are separate
inputs to the application of these group-theoretic results. -/

namespace FirstOrderAlternatingLaws

variable {G Q : Type*} [Group G] [Group Q]

/-- A surjection killing the kernel of `e` descends to the image of `e`. -/
private theorem surjection_from_range {P : Type*} [Group P]
    (f : G →* Q) (hf : Function.Surjective f) (e : G →* P) (hk : e.ker ≤ f.ker) :
    ∃ g : e.range →* Q, Function.Surjective g := by
  let equiv := QuotientGroup.quotientKerEquivRange e
  let lift := QuotientGroup.lift e.ker f hk
  have hlift : Function.Surjective lift := by
    intro y
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨(x : G ⧸ e.ker), QuotientGroup.lift_mk e.ker hk x⟩
  exact ⟨lift.comp equiv.symm.toMonoidHom, hlift.comp equiv.symm.surjective⟩

/-- The image of a map into a strictly smaller finite group cannot surject onto `Q`. -/
private theorem no_surjection_from_smaller_range {P : Type*} [Group P]
    [Fintype P] [Fintype Q] (e : G →* P) (hcard : Fintype.card P < Fintype.card Q) :
    ¬ ∃ g : e.range →* Q, Function.Surjective g := by
  classical
  letI : Fintype e.range := Fintype.ofFinite e.range
  rintro ⟨g, hg⟩
  have h₁ := Fintype.card_le_of_surjective g hg
  have h₂ := Fintype.card_le_of_injective e.range.subtype Subtype.val_injective
  exact (not_le_of_gt hcard) (h₁.trans h₂)

/-- A surjection from a simple group to a nontrivial group is injective. -/
private theorem injective_of_simple_surjection {P : Type*} [Group P]
    [IsSimpleGroup P] [Nontrivial Q] (g : P →* Q) (hg : Function.Surjective g) :
    Function.Injective g := by
  rcases Subgroup.Normal.eq_bot_or_eq_top g.ker with hbot | htop
  · apply (injective_iff_map_eq_one g).mpr
    intro x hx
    change x ∈ g.ker at hx
    rwa [hbot, Subgroup.mem_bot] at hx
  · obtain ⟨y, hy⟩ := exists_ne (1 : Q)
    obtain ⟨x, rfl⟩ := hg y
    have hx : x ∈ g.ker := by rw [htop]; trivial
    exact (hy (show g x = 1 from hx)).elim

/-- If no other coordinate image can surject onto the perfect simple target,
every target value has a lift that is trivial at all those coordinates. -/
theorem surjects_on_common_kernel [IsSimpleGroup Q] [Group.IsPerfect Q]
    {ι : Type*} {P : ι → Type*} [∀ i, Group (P i)]
    (f : G →* Q) (hf : Function.Surjective f) (e : ∀ i, G →* P i) (s : Finset ι)
    (hother : ∀ i ∈ s, ¬ ∃ g : (e i).range →* Q, Function.Surjective g) (y : Q) :
    ∃ x : G, f x = y ∧ ∀ i ∈ s, e i x = 1 := by
  let K : ι → Subgroup G := fun i => (e i).ker
  have hrange : (⊤ : Subgroup Q) ≤ f.range := by
    intro z _
    exact hf z
  have hsurvives : ∀ i ∈ s, (⊤ : Subgroup Q) ≤ (K i).map f := by
    intro i hi
    letI : ((K i).map f).Normal := Subgroup.Normal.map inferInstance f hf
    rcases Subgroup.Normal.eq_bot_or_eq_top ((K i).map f) with hbot | htop
    · have hk : (e i).ker ≤ f.ker := (Subgroup.map_eq_bot_iff (K i)).mp hbot
      exact (hother i hi (surjection_from_range f hf (e i) hk)).elim
    · simpa only [htop] using (le_rfl : (⊤ : Subgroup Q) ≤ ⊤)
  have hle := OrbitRecognition.perfect_le_map_finset_inf f (⊤ : Subgroup Q) K s
    (fun _ => inferInstance) hsurvives hrange
  have hy : y ∈ (s.inf K).map f := hle (Subgroup.mem_top y)
  obtain ⟨x, hx, hxy⟩ := hy
  refine ⟨x, hxy, ?_⟩
  intro i hi
  exact (Finset.inf_le (f := K) hi) hx

/-- A convenient form for orbit actions. The other coordinates may have small
targets or simple images of a different order. No simultaneous section is assumed. -/
theorem independent_coordinate [IsSimpleGroup Q] [Group.IsPerfect Q] [Fintype Q]
    {ι : Type*} {P : ι → Type*} [∀ i, Group (P i)] [∀ i, Fintype (P i)]
    (f : G →* Q) (hf : Function.Surjective f) (e : ∀ i, G →* P i) (s : Finset ι)
    (hother : ∀ i ∈ s, Fintype.card (P i) < Fintype.card Q ∨
      (IsSimpleGroup ((e i).range) ∧ Nat.card ((e i).range) ≠ Nat.card Q)) (y : Q) :
    ∃ x : G, f x = y ∧ ∀ i ∈ s, e i x = 1 := by
  refine surjects_on_common_kernel f hf e s ?_ y
  intro i hi
  rcases hother i hi with hcard | ⟨hsimple, hcard⟩
  · exact no_surjection_from_smaller_range (e i) hcard
  · letI := hsimple
    rintro ⟨g, hg⟩
    exact hcard (Nat.card_congr (Equiv.ofBijective g ⟨injective_of_simple_surjection g hg, hg⟩))

/-- A word law of a finite group can take any prescribed value under a given
surjective evaluation in a strictly larger perfect simple group. -/
theorem law_with_prescribed_value {ι F : Type*} [Fintype ι] [Group F] [Fintype F]
    [Fintype Q] [IsSimpleGroup Q] [Group.IsPerfect Q]
    (evaluation : ι → Q) (heval : Function.Surjective (FreeGroup.lift evaluation))
    (hcard : Fintype.card F < Fintype.card Q) (y : Q) :
    ∃ word : FreeGroup ι, FreeGroup.lift evaluation word = y ∧
      ∀ values : ι → F, FreeGroup.lift values word = 1 := by
  classical
  let e (values : ι → F) : FreeGroup ι →* F := FreeGroup.lift values
  obtain ⟨word, hword, hlaw⟩ := surjects_on_common_kernel (FreeGroup.lift evaluation)
    heval e Finset.univ (fun values _ => no_surjection_from_smaller_range (e values) hcard) y
  exact ⟨word, hword, fun values => hlaw values (Finset.mem_univ _)⟩

/-- The generators may be indexed by all elements of the larger simple group,
so the chosen evaluation is always surjective. -/
theorem law_with_value_on_generators {F : Type*} [Group F] [Fintype F]
    [Fintype Q] [IsSimpleGroup Q] [Group.IsPerfect Q]
    (hcard : Fintype.card F < Fintype.card Q) (y : Q) :
    ∃ word : FreeGroup Q, FreeGroup.lift (fun q : Q => q) word = y ∧
      ∀ values : Q → F, FreeGroup.lift values word = 1 := by
  refine law_with_prescribed_value (fun q : Q => q) ?_ hcard y
  intro q
  exact ⟨FreeGroup.of q, by simp⟩

/-- For `m ≥ 7`, the larger alternating group has strictly larger order than
`Sym(m)`. Any prescribed value, including any chosen three-cycle, is attained. -/
theorem symmetric_law_with_alternating_value (m : ℕ) (hm : 7 ≤ m)
    (y : alternatingGroup (Fin (m + 1))) :
    ∃ word : FreeGroup (alternatingGroup (Fin (m + 1))),
      FreeGroup.lift (fun q : alternatingGroup (Fin (m + 1)) => q) word = y ∧
      ∀ values : alternatingGroup (Fin (m + 1)) → Equiv.Perm (Fin m),
        FreeGroup.lift values word = 1 := by
  have h5 : 5 ≤ Nat.card (Fin (m + 1)) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fin]
    omega
  letI : IsSimpleGroup (alternatingGroup (Fin (m + 1))) := alternatingGroup.isSimpleGroup h5
  letI : Group.IsPerfect (alternatingGroup (Fin (m + 1))) :=
    ⟨commutator_alternatingGroup_eq_top h5⟩
  letI : Nontrivial (Fin (m + 1)) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by
    intro h
    have hval := congrArg Fin.val h
    change (0 : ℕ) = 1 at hval
    omega⟩⟩
  have htwice := two_mul_card_alternatingGroup (α := Fin (m + 1))
  rw [Fintype.card_perm, Fintype.card_fin, Nat.factorial_succ] at htwice
  have hmul := Nat.mul_le_mul_right m.factorial (show 3 ≤ m + 1 by omega)
  have hpos := Nat.factorial_pos m
  refine law_with_value_on_generators ?_ y
  rw [Fintype.card_perm, Fintype.card_fin]
  omega

end FirstOrderAlternatingLaws
