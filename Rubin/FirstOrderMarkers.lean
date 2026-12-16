import Mathlib

/-! # Uniform slot markers

The geometric partition is independent of the alphabet.  The label model below
makes the upstream independent-label recoding an explicit input, rather than
asserting its existence for a general SFT.
-/

namespace FirstOrderMarkers

open Set

/-- The marker `c` is eligible to own `i`. -/
def Eligible (M : Set ℤ) (R : ℕ) (i c : ℤ) : Prop :=
  c ∈ M ∧ |i - c| ≤ R

/-- Nearest eligible marker, with ties resolved towards the left. -/
def Owns (M : Set ℤ) (R : ℕ) (i c : ℤ) : Prop :=
  Eligible M R i c ∧ ∀ d, Eligible M R i d →
    |i - c| < |i - d| ∨ (|i - c| = |i - d| ∧ c ≤ d)

def Cell (M : Set ℤ) (R : ℕ) (c : ℤ) : Set ℤ := {i | Owns M R i c}

theorem eligible_finite (M : Set ℤ) (R : ℕ) (i : ℤ) :
    {c | Eligible M R i c}.Finite := by
  apply (Set.finite_Icc (i - R) (i + R)).subset
  intro c hc
  have h := (abs_le.mp hc.2)
  simp only [mem_Icc]
  omega

theorem exists_owner {M : Set ℤ} {R : ℕ} {i : ℤ}
    (h : ∃ c, Eligible M R i c) : ∃ c, Owns M R i c := by
  let E : Set ℤ := {c | Eligible M R i c}
  obtain ⟨c, hc, hmin⟩ := Set.exists_min_image E (fun c => |i-c|)
    (eligible_finite M R i) h
  let F : Set ℤ := {d | d ∈ E ∧ |i-d| = |i-c|}
  have hF : F.Finite := (eligible_finite M R i).subset (fun _ hd => hd.1)
  obtain ⟨a, ha, hleft⟩ := Set.exists_min_image F id hF ⟨c, hc, rfl⟩
  refine ⟨a, ha.1, ?_⟩
  intro d hd
  have haeq : |i-a| = |i-c| := ha.2
  have hm := hmin d hd
  by_cases he : |i-a| = |i-d|
  · right
    exact ⟨he, hleft d ⟨hd, by omega⟩⟩
  · left
    omega

theorem owner_unique {M : Set ℤ} {R : ℕ} {i c d : ℤ}
    (hc : Owns M R i c) (hd : Owns M R i d) : c = d := by
  have h₁ := hc.2 d hd.1
  have h₂ := hd.2 c hc.1
  rcases h₁ with h₁ | ⟨h₁, h₁'⟩ <;>
    rcases h₂ with h₂ | ⟨h₂, h₂'⟩ <;> omega

theorem cell_finite (M : Set ℤ) (R : ℕ) (c : ℤ) : (Cell M R c).Finite := by
  apply (Set.finite_Icc (c - R) (c + R)).subset
  intro i hi
  have h := abs_le.mp hi.1.2
  simp only [mem_Icc]
  omega

theorem cells_disjoint {M : Set ℤ} {R : ℕ} {c d : ℤ} (h : c ≠ d) :
    Disjoint (Cell M R c) (Cell M R d) := by
  apply Set.disjoint_left.mpr
  intro i hi hj
  exact h (owner_unique hi hj)

/-- Translating both the marker set and the sites translates the partition. -/
theorem owns_translate (M : Set ℤ) (R : ℕ) (i c n : ℤ) :
    Owns ((fun x : ℤ => x + n) '' M) R (i+n) (c+n) ↔ Owns M R i c := by
  have hel (i c : ℤ) : Eligible ((fun x : ℤ => x + n) '' M) R (i+n) (c+n) ↔
      Eligible M R i c := by
    simp [Eligible, add_sub_add_right_eq_sub]
  constructor
  · intro h
    refine ⟨(hel i c).mp h.1, ?_⟩
    intro d hd
    have hh := h.2 (d+n) ((hel i d).mpr hd)
    simpa only [add_sub_add_right_eq_sub, add_le_add_iff_right] using hh
  · intro h
    refine ⟨(hel i c).mpr h.1, ?_⟩
    intro d hd
    let e := d - n
    have hd' : Eligible M R i e := (hel i e).mp (by simpa [e] using hd)
    have hh := h.2 e hd'
    have heq : i + n - d = i - e := by dsimp [e]; omega
    rw [add_sub_add_right_eq_sub, heq]
    rcases hh with hlt | ⟨he, hle⟩
    · exact Or.inl hlt
    · exact Or.inr ⟨he, by dsimp [e] at hle; omega⟩

/-- Separation makes every designated slot in the B-neighborhood belong to its
own marker, even if another marker is within the larger assignment radius. -/
theorem reserves {M : Set ℤ} {B R : ℕ} (hBR : B ≤ R)
    (sep : ∀ c ∈ M, ∀ d ∈ M, c ≠ d → (2 * (B : ℤ)) < |c-d|)
    {c i : ℤ} (hc : c ∈ M) (hi : |i-c| ≤ B) : Owns M R i c := by
  refine ⟨⟨hc, le_trans hi (by exact_mod_cast hBR)⟩, ?_⟩
  intro d hd
  by_cases hcd : c = d
  · subst d
    exact Or.inr ⟨rfl, le_rfl⟩
  · left
    have hs := sep c hc d hd.1 hcd
    have ht : |c-d| ≤ |i-c| + |i-d| := by
      have h := abs_sub_le c i d
      simpa only [abs_sub_comm c i] using h
    omega

end FirstOrderMarkers

namespace FirstOrderMarkers

section Labels
variable {K A : Type*} {ℓ : ℕ}

/-- A disjoint family of ordered ℓ-tuples of sites, together with all remaining
sites, gives an actual coordinate decomposition of a full label shift. -/
noncomputable def labelCoordinates (e : K × Fin ℓ ↪ ℤ) :
    (ℤ → A) ≃ (K → Fin ℓ → A) × ({i : ℤ // i ∉ Set.range e} → A) := by
  classical
  let sites : (K × Fin ℓ) ⊕ {i : ℤ // i ∉ Set.range e} ≃ ℤ :=
    (Equiv.sumCongr (Equiv.ofInjective e e.injective) (Equiv.refl _)).trans
      (Equiv.Set.sumCompl (Set.range e))
  exact ((Equiv.arrowCongr sites.symm (Equiv.refl A)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)).trans
      ((Equiv.curry _ _ _).prodCongr (Equiv.refl _))

@[simp] theorem labelCoordinates_block (e : K × Fin ℓ ↪ ℤ) (x : ℤ → A)
    (k : K) (j : Fin ℓ) : (labelCoordinates e x).1 k j = x (e (k,j)) := by
  classical
  rfl

@[simp] theorem labelCoordinates_rest (e : K × Fin ℓ ↪ ℤ) (x : ℤ → A)
    (i : {i : ℤ // i ∉ Set.range e}) : (labelCoordinates e x).2 i = x i := by
  classical
  rfl

/-- Apply the same arbitrary tuple permutation independently in every block.
The parameter is a genuine group homomorphism, not merely a family of maps. -/
noncomputable def labelLayer (e : K × Fin ℓ ↪ ℤ) :
    Equiv.Perm (Fin ℓ → A) →* Equiv.Perm (ℤ → A) where
  toFun σ := (labelCoordinates e).symm.permCongr
    ((Equiv.piCongrRight (fun _ : K => σ)).prodCongr (Equiv.refl _))
  map_one' := by
    ext x i
    simp [Equiv.permCongr_apply, Equiv.piCongrRight, Equiv.prodCongr]
  map_mul' σ τ := by
    ext x i
    simp only [Equiv.permCongr_apply, Equiv.Perm.mul_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
    apply congrArg (fun v => (labelCoordinates e).symm v i)
    apply Prod.ext
    · funext k
      rfl
    · rfl

@[simp] theorem labelLayer_block (e : K × Fin ℓ ↪ ℤ)
    (σ : Equiv.Perm (Fin ℓ → A)) (x : ℤ → A) (k : K) (j : Fin ℓ) :
    labelLayer e σ x (e (k,j)) = σ (fun t => x (e (k,t))) j := by
  classical
  have h := congrArg (fun y => (labelCoordinates e y).1 k j) (show
      labelLayer e σ x = (labelCoordinates e).symm
        (((Equiv.piCongrRight (fun _ : K => σ)).prodCongr (Equiv.refl _))
          (labelCoordinates e x)) from rfl)
  have hx : (labelCoordinates e x).1 k = fun t => x (e (k,t)) := by
    funext t
    exact labelCoordinates_block e x k t
  simpa [Equiv.piCongrRight, Equiv.prodCongr, hx] using h

@[simp] theorem labelLayer_rest (e : K × Fin ℓ ↪ ℤ)
    (σ : Equiv.Perm (Fin ℓ → A)) (x : ℤ → A) {i : ℤ}
    (hi : i ∉ Set.range e) : labelLayer e σ x i = x i := by
  classical
  have h := congrArg (fun y => (labelCoordinates e y).2 ⟨i, hi⟩) (show
      labelLayer e σ x = (labelCoordinates e).symm
        (((Equiv.piCongrRight (fun _ : K => σ)).prodCongr (Equiv.refl _))
          (labelCoordinates e x)) from rfl)
  simpa [Equiv.piCongrRight, Equiv.prodCongr] using h

end Labels
end FirstOrderMarkers

namespace FirstOrderMarkers

section Grouping
variable {C : Type*} (s : C → Finset ℤ)

/-- Increasing enumeration of a cell's slots. -/
def slotIndex (c : C) : Fin (s c).card ↪ ℤ :=
  (s c).orderEmbOfFin rfl |>.toEmbedding

@[simp] theorem slotIndex_mem (c : C) (j : Fin (s c).card) : slotIndex s c j ∈ s c :=
  Finset.orderEmbOfFin_mem (s c) rfl j

/-- Consecutive, disjoint full groups, in increasing order of slots. -/
def fullIndex (ℓ : ℕ) (c : C) : Fin ((s c).card / ℓ) × Fin ℓ ↪ ℤ :=
  finProdFinEquiv.toEmbedding.trans
    ((Fin.castLEEmb (Nat.div_mul_le_self _ _)).trans (slotIndex s c))

/-- The last ℓ slots, which contain the entire tail and possibly some
coordinates from the last full group. -/
def lastIndex (ℓ : ℕ) (c : C) (h : ℓ ≤ (s c).card) : Fin ℓ ↪ ℤ :=
  ({ toFun := fun j => ⟨(s c).card - ℓ + j.val, by have := j.isLt; omega⟩
     inj' := by intro a b hab; apply Fin.ext; have hh := congrArg Fin.val hab; change (s c).card - ℓ + a.val = (s c).card - ℓ + b.val at hh; omega } :
      Fin ℓ ↪ Fin (s c).card).trans (slotIndex s c)

@[simp] theorem fullIndex_mem (ℓ : ℕ) (c : C)
    (j : Fin ((s c).card / ℓ) × Fin ℓ) : fullIndex s ℓ c j ∈ s c := by
  exact slotIndex_mem s c _

@[simp] theorem lastIndex_mem (ℓ : ℕ) (c : C) (h : ℓ ≤ (s c).card)
    (j : Fin ℓ) : lastIndex s ℓ c h j ∈ s c := by
  exact slotIndex_mem s c _

/-- Assemble per-cell coordinate embeddings.  Disjointness of cells gives
independence even when the collection of markers is infinite. -/
def assemble {I : C → Type*} (f : ∀ c, I c ↪ ℤ)
    (hf : ∀ c j, f c j ∈ s c)
    (disj : ∀ c d, c ≠ d → Disjoint (s c) (s d)) : (Σ c, I c) ↪ ℤ where
  toFun z := f z.1 z.2
  inj' := by
    rintro ⟨c, i⟩ ⟨d, j⟩ h
    change f c i = f d j at h
    have hcd : c = d := by
      by_contra hn
      have hh := Finset.disjoint_left.mp (disj c d hn) (hf c i)
      apply hh
      rw [h]
      exact hf d j
    subst d
    have := (f c).injective h
    subst j
    rfl

/-- The global full-block embedding for all cells. -/
def allFull (ℓ : ℕ) (disj : ∀ c d, c ≠ d → Disjoint (s c) (s d)) :
    ((Σ c, Fin ((s c).card / ℓ)) × Fin ℓ) ↪ ℤ where
  toFun z := fullIndex s ℓ z.1.1 (z.1.2, z.2)
  inj' := by
    rintro ⟨⟨c, i⟩, j⟩ ⟨⟨d, k⟩, t⟩ h
    change fullIndex s ℓ c (i,j) = fullIndex s ℓ d (k,t) at h
    have hcd : c = d := by
      by_contra hn
      exact (Finset.disjoint_left.mp (disj c d hn) (fullIndex_mem s ℓ c (i,j)))
        (h ▸ fullIndex_mem s ℓ d (k,t))
    subst d
    have ht : (i,j) = (k,t) := (fullIndex s ℓ c).injective h
    cases ht
    rfl

/-- For one remainder class, select the final ℓ slots of each relevant cell. -/
def allLast (ℓ r : ℕ) (large : ∀ c, ℓ ≤ (s c).card)
    (disj : ∀ c d, c ≠ d → Disjoint (s c) (s d)) :
    ({c : C // (s c).card % ℓ = r} × Fin ℓ) ↪ ℤ where
  toFun z := lastIndex s ℓ z.1.1 (large z.1.1) z.2
  inj' := by
    rintro ⟨⟨c, hc⟩, j⟩ ⟨⟨d, hd⟩, t⟩ h
    change lastIndex s ℓ c (large c) j = lastIndex s ℓ d (large d) t at h
    have hcd : c = d := by
      by_contra hn
      have hh := Finset.disjoint_left.mp (disj c d hn) (lastIndex_mem s ℓ c (large c) j)
      apply hh
      rw [h]
      exact lastIndex_mem s ℓ d (large d) t
    subst d
    have hj := (lastIndex s ℓ c (large c)).injective h
    subst t
    rfl

/-- Euclidean division supplies exactly the number of full blocks and the
strictly shorter remainder used by the layers. -/
theorem block_count (n ℓ : ℕ) (hℓ : 0 < ℓ) :
    n = (n / ℓ) * ℓ + n % ℓ ∧ n % ℓ < ℓ := by
  constructor
  · simpa [Nat.mul_comm] using (Nat.div_add_mod n ℓ).symm
  · exact Nat.mod_lt n hℓ

end Grouping
end FirstOrderMarkers

namespace FirstOrderMarkers

section Translations
variable {K A : Type*} [AddCommGroup A] {ℓ : ℕ}

/-- Restrict a translation vector to the final `r` coordinates. -/
def tailVector (r : ℕ) (v : Fin ℓ → A) : Fin ℓ → A :=
  fun j => if ℓ - r ≤ j.val then v j else 0

@[simp] theorem tailVector_before (r : ℕ) (v : Fin ℓ → A) (j : Fin ℓ)
    (h : j.val < ℓ-r) : tailVector r v j = 0 := by
  simp [tailVector, Nat.not_le_of_lt h]

@[simp] theorem tailVector_after (r : ℕ) (v : Fin ℓ → A) (j : Fin ℓ)
    (h : ℓ-r ≤ j.val) : tailVector r v j = v j := by
  simp [tailVector, h]

/-- Tuple translation, as a group homomorphism (the multiplicative wrapper
records the additive group of label vectors). -/
def tupleTranslations : Multiplicative (Fin ℓ → A) →* Equiv.Perm (Fin ℓ → A) where
  toFun v := Equiv.addLeft v.toAdd
  map_one' := by ext x j; simp
  map_mul' a b := by ext x j; simp [Equiv.Perm.mul_apply]

/-- A simultaneous layer of independent additive translations. -/
noncomputable def translationLayer (e : K × Fin ℓ ↪ ℤ) :
    Multiplicative (Fin ℓ → A) →* Equiv.Perm (ℤ → A) :=
  (labelLayer e).comp tupleTranslations

@[simp] theorem translationLayer_block (e : K × Fin ℓ ↪ ℤ)
    (v : Multiplicative (Fin ℓ → A)) (x : ℤ → A) (k : K) (j : Fin ℓ) :
    translationLayer e v x (e (k,j)) = v.toAdd j + x (e (k,j)) := by
  simp [translationLayer, tupleTranslations, Equiv.addLeft]

@[simp] theorem translationLayer_rest (e : K × Fin ℓ ↪ ℤ)
    (v : Multiplicative (Fin ℓ → A)) (x : ℤ → A) {i : ℤ}
    (hi : i ∉ Set.range e) : translationLayer e v x i = x i := by
  exact labelLayer_rest e _ x hi

/-- The last-block layer does not touch the overlap with full blocks. -/
theorem tailLayer_before (e : K × Fin ℓ ↪ ℤ) (r : ℕ) (v : Fin ℓ → A)
    (x : ℤ → A) (k : K) (j : Fin ℓ) (h : j.val < ℓ-r) :
    translationLayer e (Multiplicative.ofAdd (tailVector r v)) x (e (k,j)) =
      x (e (k,j)) := by
  simp [tailVector_before r v j h]

end Translations
end FirstOrderMarkers

namespace FirstOrderMarkers

section Coverage
variable {C : Type*} (s : C → Finset ℤ)

theorem fullIndex_covers (ℓ : ℕ) (c : C) (j : Fin (s c).card)
    (h : j.val < (s c).card / ℓ * ℓ) :
    ∃ b : Fin ((s c).card / ℓ), ∃ t : Fin ℓ,
      fullIndex s ℓ c (b,t) = slotIndex s c j := by
  let z : Fin ((s c).card / ℓ * ℓ) := ⟨j.val, h⟩
  let bt := finProdFinEquiv.symm z
  refine ⟨bt.1, bt.2, ?_⟩
  have he : finProdFinEquiv bt = z := finProdFinEquiv.apply_symm_apply z
  change slotIndex s c (Fin.castLEEmb (Nat.div_mul_le_self _ _) (finProdFinEquiv bt)) = _
  rw [he]
  congr 1

theorem lastIndex_covers_tail (ℓ : ℕ) (hℓ : 0 < ℓ) (c : C)
    (large : ℓ ≤ (s c).card) (j : Fin (s c).card)
    (h : (s c).card / ℓ * ℓ ≤ j.val) :
    ∃ t : Fin ℓ, ℓ - (s c).card % ℓ ≤ t.val ∧
      lastIndex s ℓ c large t = slotIndex s c j := by
  have hdiv := Nat.div_add_mod (s c).card ℓ
  have hmod := Nat.mod_lt (s c).card hℓ
  have hj := j.isLt
  have hlo : (s c).card - ℓ ≤ j.val := by
    rw [Nat.mul_comm] at h
    omega
  let t : Fin ℓ := ⟨j.val - ((s c).card - ℓ), by omega⟩
  refine ⟨t, ?_, ?_⟩
  · dsimp [t]
    rw [Nat.mul_comm] at h
    omega
  · change slotIndex s c ⟨(s c).card - ℓ + t.val, _⟩ = slotIndex s c j
    congr 1
    apply Fin.ext
    dsimp [t]
    omega

/-- Every slot occurs in a full block or in the active tail of the final
ℓ-block. The overlap with full blocks is excluded from the active tail. -/
theorem slot_coverage (ℓ : ℕ) (hℓ : 0 < ℓ) (c : C)
    (large : ℓ ≤ (s c).card) (j : Fin (s c).card) :
    (∃ b : Fin ((s c).card / ℓ), ∃ t : Fin ℓ,
      fullIndex s ℓ c (b,t) = slotIndex s c j) ∨
    (∃ t : Fin ℓ, ℓ - (s c).card % ℓ ≤ t.val ∧
      lastIndex s ℓ c large t = slotIndex s c j) := by
  by_cases h : j.val < (s c).card / ℓ * ℓ
  · exact Or.inl (fullIndex_covers s ℓ c j h)
  · exact Or.inr (lastIndex_covers_tail s ℓ hℓ c large j (Nat.le_of_not_gt h))

end Coverage

/-- The slots in each Voronoi cell of a fixed letter factor. -/
noncomputable def cellSlots (M S : Set ℤ) (R : ℕ) (c : ℤ) : Finset ℤ :=
  ((cell_finite M R c).inter_of_left S).toFinset

@[simp] theorem mem_cellSlots (M S : Set ℤ) (R : ℕ) (c i : ℤ) :
    i ∈ cellSlots M S R c ↔ Owns M R i c ∧ i ∈ S := by
  simp [cellSlots, Cell]

theorem cellSlots_disjoint (M S : Set ℤ) (R : ℕ) {c d : ℤ} (h : c ≠ d) :
    Disjoint (cellSlots M S R c) (cellSlots M S R d) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  exact h (owner_unique (mem_cellSlots _ _ _ _ _ |>.mp hi).1
    (mem_cellSlots _ _ _ _ _ |>.mp hj).1)

/-- An injectively designated tuple of B-close slots yields at least ℓ slots
in that marker's cell. -/
theorem reserved_card {M S : Set ℤ} {B R ℓ : ℕ} (hBR : B ≤ R)
    (sep : ∀ c ∈ M, ∀ d ∈ M, c ≠ d → (2 * (B : ℤ)) < |c-d|)
    {c : ℤ} (hc : c ∈ M) (e : Fin ℓ ↪ ℤ)
    (hs : ∀ j, e j ∈ S) (hb : ∀ j, |e j-c| ≤ B) :
    ℓ ≤ (cellSlots M S R c).card := by
  classical
  let f : Fin ℓ → {i // i ∈ cellSlots M S R c} :=
    fun j => ⟨e j, (mem_cellSlots _ _ _ _ _).mpr ⟨reserves hBR sep hc (hb j), hs j⟩⟩
  have hinj : Function.Injective f := by
    intro a b h
    apply e.injective
    exact congrArg Subtype.val h
  simpa using Fintype.card_le_of_injective f hinj

end FirstOrderMarkers

namespace FirstOrderMarkers

/-- Translating a block system in space. -/
def moveBlocks {K : Type*} {ℓ : ℕ} (e : K × Fin ℓ ↪ ℤ) (n : ℤ) : K × Fin ℓ ↪ ℤ where
  toFun z := e z + n
  inj' := by intro a b h; apply e.injective; change e a + n = e b + n at h; omega

/-- Translate a full label configuration to the right by `n`. -/
def moveLabels {A : Type*} (n : ℤ) (x : ℤ → A) : ℤ → A := fun i => x (i-n)

/-- The permutation layer is covariant under all spatial translations.  In a
recoding whose block system is shift-equivariant this is the shift-commutation
calculation, without assuming a topology or an SFT extension. -/
theorem labelLayer_translate {K A : Type*} {ℓ : ℕ} (e : K × Fin ℓ ↪ ℤ)
    (n : ℤ) (σ : Equiv.Perm (Fin ℓ → A)) (x : ℤ → A) (i : ℤ) :
    labelLayer (moveBlocks e n) σ (moveLabels n x) (i+n) =
      moveLabels n (labelLayer e σ x) (i+n) := by
  classical
  by_cases hi : i ∈ Set.range e
  · obtain ⟨⟨k,j⟩, hj⟩ := hi
    subst i
    have hf : (fun t => moveLabels n x (moveBlocks e n (k,t))) =
        (fun t => x (e (k,t))) := by
      funext t
      change x ((e (k,t) + n) - n) = x (e (k,t))
      simp
    change labelLayer (moveBlocks e n) σ (moveLabels n x) (moveBlocks e n (k,j)) = _
    rw [labelLayer_block, hf]
    simp only [moveLabels, add_sub_cancel_right]
    exact (labelLayer_block e σ x k j).symm
  · have hin : i+n ∉ Set.range (moveBlocks e n) := by
      rintro ⟨z, hz⟩
      apply hi
      refine ⟨z, ?_⟩
      change e z + n = i + n at hz
      omega
    rw [labelLayer_rest _ _ _ hin]
    simp [moveLabels, labelLayer_rest e σ x hi]

section LayerFamily
variable {C A : Type*} [AddCommGroup A] (s : C → Finset ℤ) {ℓ : ℕ}

/-- The diagonal subgroup applies the same label translation to every
coordinate of each full group. -/
def diagonal : Multiplicative A →* Multiplicative (Fin ℓ → A) where
  toFun a := Multiplicative.ofAdd (fun _ => a.toAdd)
  map_one' := by rfl
  map_mul' _ _ := by rfl

/-- In the remainder layer only the final `r` coordinates move. -/
def tailDiagonal (r : ℕ) : Multiplicative A →* Multiplicative (Fin ℓ → A) where
  toFun a := Multiplicative.ofAdd (tailVector r (fun _ => a.toAdd))
  map_one' := by
    apply Multiplicative.toAdd.injective
    funext j
    simp [tailVector]
  map_mul' a b := by
    apply Multiplicative.toAdd.injective
    funext j
    change tailVector r (fun _ => a.toAdd + b.toAdd) j =
      tailVector r (fun _ => a.toAdd) j + tailVector r (fun _ => b.toAdd) j
    simp only [tailVector]
    split <;> simp_all

noncomputable def fullScalarLayer
    (disj : ∀ c d, c ≠ d → Disjoint (s c) (s d)) :
    Multiplicative A →* Equiv.Perm (ℤ → A) :=
  (translationLayer (allFull s ℓ disj)).comp diagonal

noncomputable def tailScalarLayer (r : ℕ) (large : ∀ c, ℓ ≤ (s c).card)
    (disj : ∀ c d, c ≠ d → Disjoint (s c) (s d)) :
    Multiplicative A →* Equiv.Perm (ℤ → A) :=
  (translationLayer (allLast s ℓ r large disj)).comp (tailDiagonal r)

theorem fullScalar_on (disj : ∀ c d, c ≠ d → Disjoint (s c) (s d))
    (a : Multiplicative A) (x : ℤ → A) (c : C)
    (b : Fin ((s c).card / ℓ)) (j : Fin ℓ) :
    fullScalarLayer s (ℓ := ℓ) disj a x (fullIndex s ℓ c (b,j)) =
      a.toAdd + x (fullIndex s ℓ c (b,j)) := by
  exact translationLayer_block (allFull s ℓ disj) (diagonal a) x ⟨c,b⟩ j

theorem tailScalar_on (r : ℕ) (large : ∀ c, ℓ ≤ (s c).card)
    (disj : ∀ c d, c ≠ d → Disjoint (s c) (s d))
    (a : Multiplicative A) (x : ℤ → A) (c : C)
    (hc : (s c).card % ℓ = r) (j : Fin ℓ) :
    tailScalarLayer s r large disj a x (lastIndex s ℓ c (large c) j) =
      (if ℓ-r ≤ j.val then a.toAdd else 0) + x (lastIndex s ℓ c (large c) j) := by
  exact translationLayer_block (allLast s ℓ r large disj) (tailDiagonal r a) x ⟨c,hc⟩ j

/-- Each individual compression layer is literally the identity away from the
union of the cells' slots. -/
theorem fullScalar_off (disj : ∀ c d, c ≠ d → Disjoint (s c) (s d))
    (a : Multiplicative A) (x : ℤ → A) {i : ℤ}
    (hi : ∀ c, i ∉ s c) : fullScalarLayer s (ℓ := ℓ) disj a x i = x i := by
  apply translationLayer_rest
  rintro ⟨⟨⟨c,b⟩,j⟩, h⟩
  exact hi c (h ▸ fullIndex_mem s ℓ c (b,j))

theorem tailScalar_off (r : ℕ) (large : ∀ c, ℓ ≤ (s c).card)
    (disj : ∀ c d, c ≠ d → Disjoint (s c) (s d))
    (a : Multiplicative A) (x : ℤ → A) {i : ℤ}
    (hi : ∀ c, i ∉ s c) : tailScalarLayer s r large disj a x i = x i := by
  apply translationLayer_rest
  rintro ⟨⟨⟨c,hc⟩,j⟩, h⟩
  exact hi c (h ▸ lastIndex_mem s ℓ c (large c) j)

end LayerFamily
end FirstOrderMarkers

namespace FirstOrderMarkers

section Residual
open Classical
variable {A : Type*} [AddCommGroup A]

/-- The original uniform slot motion, before marker compression. -/
noncomputable def slotMotion (S : Set ℤ) (a : A) : Equiv.Perm (ℤ → A) := by
  classical
  exact Equiv.piCongrRight (fun i => if i ∈ S then Equiv.addLeft a else Equiv.refl A)

@[simp] theorem slotMotion_apply (S : Set ℤ) (a : A) (x : ℤ → A) (i : ℤ) :
    slotMotion S a x i = if i ∈ S then a + x i else x i := by
  classical
  by_cases h : i ∈ S <;> simp [slotMotion, h, Equiv.piCongrRight, Equiv.addLeft]

omit [AddCommGroup A] in
/-- Composing finitely many maps which leave a coordinate fixed also leaves
that coordinate fixed. No commutativity hypothesis is needed. -/
theorem fold_fixed {X : Type*} (eval : X → A) (L : List (X → X))
    (h : ∀ f ∈ L, ∀ x, eval (f x) = eval x) (x : X) :
    eval (L.foldl (fun y f => f y) x) = eval x := by
  induction L generalizing x with
  | nil => rfl
  | cons f L ih =>
    simp only [List.foldl_cons]
    rw [ih (by intro g hg; exact h g (by simp [hg]))]
    exact h f (by simp) x

omit [AddCommGroup A] in
/-- The inverse of any coordinate-fixing permutation also fixes that coordinate. -/
theorem inverse_fixed (g : Equiv.Perm (ℤ → A)) (i : ℤ)
    (hg : ∀ x, g x i = x i) (x : ℤ → A) : g⁻¹ x i = x i := by
  have h := hg (g⁻¹ x)
  simpa using h.symm

/-- Exact residual motion outside the R-neighborhood: after removing any
coordinate-fixing compression, the original motion remains unchanged there. -/
theorem residual_outside (S : Set ℤ) (a : A) (g : Equiv.Perm (ℤ → A))
    (i : ℤ) (hg : ∀ x, g x i = x i) (x : ℤ → A) :
    (g⁻¹ * slotMotion S a) x i = if i ∈ S then a + x i else x i := by
  rw [Equiv.Perm.mul_apply, inverse_fixed g i hg, slotMotion_apply]

/-- Every full and tail layer fixes every coordinate farther than R from all
markers. -/
theorem geometric_layer_off {M S : Set ℤ} {R ℓ : ℕ}
    (a : Multiplicative A) (x : ℤ → A) (i : ℤ)
    (far : ∀ c ∈ M, (R : ℤ) < |i-c|) :
    fullScalarLayer (cellSlots M S R) (ℓ := ℓ)
      (fun _ _ h => cellSlots_disjoint M S R h) a x i = x i := by
  apply fullScalar_off
  intro c hi
  have hc := ((mem_cellSlots M S R c i).mp hi).1.1
  exact (not_le_of_gt (far c hc.1)) hc.2

end Residual
end FirstOrderMarkers

namespace FirstOrderMarkers

section DisjointGrouping
variable {C : Type*} (s : C → Finset ℤ)

theorem full_index_value (ℓ : ℕ) (c : C)
    (b : Fin ((s c).card / ℓ)) (j : Fin ℓ) :
    fullIndex s ℓ c (b,j) =
      slotIndex s c ⟨j.val + ℓ * b.val, by
        have hb := b.isLt
        have hj := j.isLt
        have hm := Nat.div_mul_le_self (s c).card ℓ
        nlinarith⟩ := by
  rfl

theorem tail_not_full (ℓ : ℕ) (hℓ : 0 < ℓ) (c : C)
    (large : ℓ ≤ (s c).card) (j : Fin ℓ)
    (active : ℓ - (s c).card % ℓ ≤ j.val) :
    ∀ b : Fin ((s c).card / ℓ), ∀ t : Fin ℓ,
      lastIndex s ℓ c large j ≠ fullIndex s ℓ c (b,t) := by
  intro b t he
  rw [full_index_value] at he
  change slotIndex s c ⟨(s c).card - ℓ + j.val, _⟩ = _ at he
  have eq := (slotIndex s c).injective he
  have eqv := congrArg Fin.val eq
  have hb := b.isLt
  have ht := t.isLt
  have hn := Nat.div_add_mod (s c).card ℓ
  have hr := Nat.mod_lt (s c).card hℓ
  have hj := j.isLt
  dsimp at eqv
  have hh : ℓ * b.val + t.val < ℓ * ((s c).card / ℓ) := by nlinarith
  omega

/-- The active tails of distinct remainder layers cannot share a site. -/
theorem distinct_tail_sites (ℓ r r' : ℕ) (large : ∀ c, ℓ ≤ (s c).card)
    (disj : ∀ c d, c ≠ d → Disjoint (s c) (s d))
    {c d : C} (hc : (s c).card % ℓ = r) (hd : (s d).card % ℓ = r')
    {j t : Fin ℓ} (h : lastIndex s ℓ c (large c) j = lastIndex s ℓ d (large d) t) :
    r = r' := by
  have hcd : c = d := by
    by_contra hn
    have hdis := Finset.disjoint_left.mp (disj c d hn) (lastIndex_mem s ℓ c (large c) j)
    exact hdis (h ▸ lastIndex_mem s ℓ d (large d) t)
  subst d
  exact hc.symm.trans hd

end DisjointGrouping
end FirstOrderMarkers

namespace FirstOrderMarkers

section LayerIsolation
variable {C A : Type*} [AddCommGroup A] (s : C → Finset ℤ) {ℓ : ℕ}

theorem fullScalar_fixed_tail (hℓ : 0 < ℓ)
    (large : ∀ c, ℓ ≤ (s c).card)
    (disj : ∀ c d, c ≠ d → Disjoint (s c) (s d))
    (a : Multiplicative A) (x : ℤ → A) (c : C) (j : Fin ℓ)
    (active : ℓ - (s c).card % ℓ ≤ j.val) :
    fullScalarLayer s (ℓ := ℓ) disj a x (lastIndex s ℓ c (large c) j) =
      x (lastIndex s ℓ c (large c) j) := by
  apply translationLayer_rest
  rintro ⟨⟨⟨d,b⟩,t⟩, he⟩
  change fullIndex s ℓ d (b,t) = lastIndex s ℓ c (large c) j at he
  have hcd : d = c := by
    by_contra hn
    exact (Finset.disjoint_left.mp (disj d c hn) (fullIndex_mem s ℓ d (b,t)))
      (he ▸ lastIndex_mem s ℓ c (large c) j)
  subst d
  exact tail_not_full s ℓ hℓ c (large c) j active b t he.symm

theorem tailScalar_fixed_full (hℓ : 0 < ℓ) (r : ℕ)
    (large : ∀ c, ℓ ≤ (s c).card)
    (disj : ∀ c d, c ≠ d → Disjoint (s c) (s d))
    (a : Multiplicative A) (x : ℤ → A) (c : C)
    (b : Fin ((s c).card / ℓ)) (t : Fin ℓ) :
    tailScalarLayer s r large disj a x (fullIndex s ℓ c (b,t)) =
      x (fullIndex s ℓ c (b,t)) := by
  classical
  by_cases hi : fullIndex s ℓ c (b,t) ∈ Set.range (allLast s ℓ r large disj)
  · obtain ⟨⟨⟨d,hd⟩,j⟩, he⟩ := hi
    change lastIndex s ℓ d (large d) j = fullIndex s ℓ c (b,t) at he
    have hdc : d = c := by
      by_contra hn
      exact (Finset.disjoint_left.mp (disj d c hn) (lastIndex_mem s ℓ d (large d) j))
        (he ▸ fullIndex_mem s ℓ c (b,t))
    subst d
    have hbefore : j.val < ℓ-r := by
      by_contra hn
      have ha : ℓ - (s c).card % ℓ ≤ j.val := by rw [hd]; omega
      exact tail_not_full s ℓ hℓ c (large c) j ha b t he
    rw [← he, tailScalar_on s r large disj a x c hd j]
    simp [Nat.not_le_of_gt hbefore]
  · exact translationLayer_rest (allLast s ℓ r large disj) (tailDiagonal r a) x hi

theorem tailScalar_fixed_other (r : ℕ)
    (large : ∀ c, ℓ ≤ (s c).card)
    (disj : ∀ c d, c ≠ d → Disjoint (s c) (s d))
    (a : Multiplicative A) (x : ℤ → A) (c : C)
    (hrem : (s c).card % ℓ ≠ r) (j : Fin ℓ) :
    tailScalarLayer s r large disj a x (lastIndex s ℓ c (large c) j) =
      x (lastIndex s ℓ c (large c) j) := by
  apply translationLayer_rest
  rintro ⟨⟨⟨d,hd⟩,t⟩, he⟩
  change lastIndex s ℓ d (large d) t = lastIndex s ℓ c (large c) j at he
  have heq := distinct_tail_sites s ℓ r ((s c).card % ℓ) large disj hd rfl he
  exact hrem heq.symm

end LayerIsolation
end FirstOrderMarkers

namespace FirstOrderMarkers

section AssembleCompression
variable {C A : Type*} [AddCommGroup A] (s : C → Finset ℤ) {ℓ : ℕ}
variable (large : ∀ c, ℓ ≤ (s c).card)
variable (disj : ∀ c d, c ≠ d → Disjoint (s c) (s d))

/-- Execute the finite family of remainder layers in increasing order. -/
noncomputable def runTails (a : Multiplicative A) (rs : List ℕ) (x : ℤ → A) : ℤ → A :=
  rs.foldl (fun y r => tailScalarLayer s r large disj a y) x

theorem runTails_fixed_full (hℓ : 0 < ℓ) (a : Multiplicative A) (rs : List ℕ)
    (x : ℤ → A) (c : C) (b : Fin ((s c).card / ℓ)) (j : Fin ℓ) :
    runTails s large disj a rs x (fullIndex s ℓ c (b,j)) =
      x (fullIndex s ℓ c (b,j)) := by
  induction rs generalizing x with
  | nil => rfl
  | cons r rs ih =>
    change runTails s large disj a rs (tailScalarLayer s r large disj a x) _ = _
    rw [ih, tailScalar_fixed_full s hℓ r large disj a x c b j]

theorem runTails_active (a : Multiplicative A) (rs : List ℕ)
    (hrs : rs.Nodup) (c : C) (j : Fin ℓ)
    (active : ℓ - (s c).card % ℓ ≤ j.val)
    (mem : (s c).card % ℓ ∈ rs) (x : ℤ → A) :
    runTails s large disj a rs x (lastIndex s ℓ c (large c) j) =
      a.toAdd + x (lastIndex s ℓ c (large c) j) := by
  induction rs generalizing x with
  | nil => simp at mem
  | cons r rs ih =>
    simp only [List.nodup_cons] at hrs
    simp only [List.mem_cons] at mem
    change runTails s large disj a rs (tailScalarLayer s r large disj a x) _ = _
    rcases mem with h | h
    · subst r
      have hf : ∀ f ∈ rs.map (fun r => fun y => tailScalarLayer s r large disj a y),
          ∀ y, f y (lastIndex s ℓ c (large c) j) = y (lastIndex s ℓ c (large c) j) := by
        intro f hf y
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hf
        exact tailScalar_fixed_other s t large disj a y c (by
          intro he; apply hrs.1; rw [he]; exact ht) j
      have hfixed := fold_fixed (fun y : ℤ → A => y (lastIndex s ℓ c (large c) j))
        (rs.map (fun r => fun y => tailScalarLayer s r large disj a y)) hf
        (tailScalarLayer s ((s c).card % ℓ) large disj a x)
      have heq : runTails s large disj a rs
          (tailScalarLayer s ((s c).card % ℓ) large disj a x)
          (lastIndex s ℓ c (large c) j) =
          tailScalarLayer s ((s c).card % ℓ) large disj a x
            (lastIndex s ℓ c (large c) j) := by
        simpa [runTails, List.foldl_map] using hfixed
      rw [heq, tailScalar_on s _ large disj a x c rfl j]
      simp [active]
    · rw [ih hrs.2 h]
      rw [tailScalar_fixed_other s r large disj a x c (by
        intro he; apply hrs.1; rw [← he]; exact h) j]

theorem runTails_off (a : Multiplicative A) (rs : List ℕ) (x : ℤ → A)
    {i : ℤ} (hi : ∀ c, i ∉ s c) : runTails s large disj a rs x i = x i := by
  induction rs generalizing x with
  | nil => rfl
  | cons r rs ih =>
    change runTails s large disj a rs (tailScalarLayer s r large disj a x) i = _
    rw [ih, tailScalar_off s r large disj a x hi]

/-- The full group layer followed by the ℓ remainder layers. -/
noncomputable def compressed (a : Multiplicative A) (x : ℤ → A) : ℤ → A :=
  runTails s large disj a (List.range ℓ) (fullScalarLayer s (ℓ := ℓ) disj a x)

theorem compressed_on (hℓ : 0 < ℓ) (a : Multiplicative A) (x : ℤ → A)
    (c : C) {i : ℤ} (hi : i ∈ s c) : compressed s large disj a x i = a.toAdd + x i := by
  have hrange := Finset.range_orderEmbOfFin (s c) rfl
  have hi' : i ∈ Set.range (slotIndex s c) := by
    rw [show Set.range (slotIndex s c) = (s c : Set ℤ) from hrange]
    exact hi
  obtain ⟨j, rfl⟩ := hi'
  rcases slot_coverage s ℓ hℓ c (large c) j with ⟨b,t,he⟩ | ⟨t,active,he⟩
  · rw [← he]
    rw [compressed, runTails_fixed_full s large disj hℓ, fullScalar_on]
  · rw [← he]
    rw [compressed, runTails_active s large disj a (List.range ℓ) (List.nodup_range) c t active
      (List.mem_range.mpr (Nat.mod_lt _ hℓ))]
    rw [fullScalar_fixed_tail s hℓ large disj a x c t active]

theorem compressed_off (a : Multiplicative A) (x : ℤ → A) {i : ℤ}
    (hi : ∀ c, i ∉ s c) : compressed s large disj a x i = x i := by
  rw [compressed, runTails_off s large disj a _ _ hi, fullScalar_off s disj a x hi]

end AssembleCompression
end FirstOrderMarkers

namespace FirstOrderMarkers

section Packaging
open Classical
variable {C A : Type*} [AddCommGroup A] (s : C → Finset ℤ) {ℓ : ℕ}
variable (large : ∀ c, ℓ ≤ (s c).card)
variable (disj : ∀ c d, c ≠ d → Disjoint (s c) (s d))

def SlotSupport : Set ℤ := {i | ∃ c, i ∈ s c}

/-- The finite composition is exactly the uniform motion on the cell slots. -/
theorem compressed_eq_motion (hℓ : 0 < ℓ) (a : Multiplicative A) (x : ℤ → A) :
    compressed s large disj a x = slotMotion (SlotSupport s) a.toAdd x := by
  funext i
  by_cases hi : i ∈ SlotSupport s
  · obtain ⟨c,hc⟩ := hi
    rw [compressed_on s large disj hℓ a x c hc, slotMotion_apply]
    simp only [show i ∈ SlotSupport s from ⟨c,hc⟩, ↓reduceIte]
  · have h : ∀ c, i ∉ s c := by
      intro c hc
      exact hi ⟨c,hc⟩
    rw [compressed_off s large disj a x h, slotMotion_apply]
    simp [hi]

/-- The product of the layers, represented as a homomorphism. -/
noncomputable def compressedHom : Multiplicative A →* Equiv.Perm (ℤ → A) where
  toFun a := slotMotion (SlotSupport s) a.toAdd
  map_one' := by
    ext x i
    simp [slotMotion_apply]
  map_mul' a b := by
    ext x i
    simp only [Equiv.Perm.mul_apply, slotMotion_apply]
    split <;> simp_all [add_assoc]

theorem compressedHom_apply (hℓ : 0 < ℓ) (a : Multiplicative A) (x : ℤ → A) :
    compressedHom s a x = compressed s large disj a x :=
  (compressed_eq_motion s large disj hℓ a x).symm

/-- If the slot alphabet is Z/p, the tuple alphabet has the required p^ℓ
labels; hence any finite m-set embeds when m < p^ℓ. -/
theorem tuple_has_room (p ℓ m : ℕ) [NeZero p] (h : m < p^ℓ) :
    Nonempty (Fin m ↪ (Fin ℓ → ZMod p)) := by
  apply Function.Embedding.nonempty_of_card_le
  simpa [Fintype.card_fun, ZMod.card] using (Nat.le_of_lt h)

end Packaging

section GeometryPackaging
open Classical

/-- The cells indexed by actual marker centers. -/
noncomputable def markerSlots (M S : Set ℤ) (R : ℕ) : M → Finset ℤ :=
  fun c => cellSlots M S R c

theorem markerSlots_disjoint (M S : Set ℤ) (R : ℕ) (c d : M) (h : c ≠ d) :
    Disjoint (markerSlots M S R c) (markerSlots M S R d) := by
  apply cellSlots_disjoint
  intro he
  exact h (Subtype.ext he)

/-- The union of cell slots is precisely the set of slots within R of a marker. -/
theorem marker_support (M S : Set ℤ) (R : ℕ) (i : ℤ) :
    i ∈ SlotSupport (markerSlots M S R) ↔ i ∈ S ∧ ∃ c ∈ M, |i-c| ≤ R := by
  constructor
  · rintro ⟨c,hc⟩
    have h := (mem_cellSlots M S R c i).mp hc
    exact ⟨h.2, c, h.1.1.1, h.1.1.2⟩
  · rintro ⟨hs,c,hc,hnear⟩
    obtain ⟨d,hd⟩ := exists_owner (M := M) (R := R) (i := i) ⟨c,hc,hnear⟩
    exact ⟨⟨d,hd.1.1⟩, (mem_cellSlots M S R d i).mpr ⟨hd,hs⟩⟩

variable {A : Type*} [AddCommGroup A]

/-- Subtract the compressed motion from the original uniform slot motion.
This is exactly the original motion outside the R-neighborhood, and exactly
identity inside it. -/
noncomputable def markerResidual (M S : Set ℤ) (R : ℕ) (a : A) :
    Equiv.Perm (ℤ → A) :=
  slotMotion (SlotSupport (markerSlots M S R)) (-a) * slotMotion S a

theorem markerResidual_apply (M S : Set ℤ) (R : ℕ) (a : A) (x : ℤ → A) (i : ℤ) :
    markerResidual M S R a x i =
      if i ∈ S ∧ ¬ ∃ c ∈ M, |i-c| ≤ R then a + x i else x i := by
  rw [markerResidual, Equiv.Perm.mul_apply, slotMotion_apply, slotMotion_apply]
  rw [marker_support]
  by_cases hs : i ∈ S <;> by_cases hn : ∃ c ∈ M, |i-c| ≤ R <;>
    simp [hs, hn]

/-- In particular, the residual agrees with the uncompressed slot motion at
every site farther than R from every marker. -/
theorem markerResidual_far (M S : Set ℤ) (R : ℕ) (a : A) (x : ℤ → A) (i : ℤ)
    (far : ∀ c ∈ M, (R : ℤ) < |i-c|) :
    markerResidual M S R a x i = slotMotion S a x i := by
  have hn : ¬ ∃ c ∈ M, |i-c| ≤ R := by
    rintro ⟨c,hc,h⟩
    exact (not_le_of_gt (far c hc)) h
  rw [markerResidual_apply, slotMotion_apply]
  simp [hn]

end GeometryPackaging
end FirstOrderMarkers

namespace FirstOrderMarkers

section Dynamic
open Classical
variable {Q A : Type*} [AddCommGroup A]

/-- Explicit input from dynamic recoding: a factor point determines its slot
set and marker centers. The two membership laws express shift equivariance.
No existence, continuity, or SFT realization is postulated here. -/
structure MarkerFactor (Q : Type*) where
  shift : Equiv.Perm Q
  slots : Q → Set ℤ
  markers : Q → Set ℤ
  slots_shift : ∀ q i, i+1 ∈ slots (shift q) ↔ i ∈ slots q
  markers_shift : ∀ q i, i+1 ∈ markers (shift q) ↔ i ∈ markers q

/-- Slots assigned to some marker, expressed without choosing an owner. -/
def nearSlots (F : MarkerFactor Q) (R : ℕ) (q : Q) (i : ℤ) : Prop :=
  i ∈ F.slots q ∧ ∃ c ∈ F.markers q, |i-c| ≤ R

theorem nearSlots_shift (F : MarkerFactor Q) (R : ℕ) (q : Q) (i : ℤ) :
    nearSlots F R (F.shift q) (i+1) ↔ nearSlots F R q i := by
  constructor
  · rintro ⟨hs,c,hc,hd⟩
    have hc' : c-1 ∈ F.markers q := (F.markers_shift q (c-1)).mp (by simpa using hc)
    refine ⟨(F.slots_shift q i).mp hs, c-1, hc', ?_⟩
    have he : i + 1 - c = i - (c-1) := by omega
    simpa only [he] using hd
  · rintro ⟨hs,c,hc,hd⟩
    refine ⟨(F.slots_shift q i).mpr hs, c+1, (F.markers_shift q c).mpr hc, ?_⟩
    simpa only [add_sub_add_right_eq_sub] using hd

/-- The actual skew-product shift on factor and independent labels. -/
def factorShift (F : MarkerFactor Q) : Equiv.Perm (Q × (ℤ → A)) where
  toFun z := (F.shift z.1, moveLabels 1 z.2)
  invFun z := (F.shift.symm z.1, moveLabels (-1) z.2)
  left_inv z := by
    rcases z with ⟨q,x⟩
    apply Prod.ext
    · simp
    · funext i; simp [moveLabels]
  right_inv z := by
    rcases z with ⟨q,x⟩
    apply Prod.ext
    · simp
    · funext i; simp [moveLabels]

/-- Uniform compressed translations, acting on actual factor/label
configurations and leaving the factor unchanged. -/
noncomputable def dynamicCompression (F : MarkerFactor Q) (R : ℕ) :
    Multiplicative A →* Equiv.Perm (Q × (ℤ → A)) where
  toFun a :=
    { toFun := fun z => (z.1, slotMotion {i | nearSlots F R z.1 i} a.toAdd z.2)
      invFun := fun z => (z.1, slotMotion {i | nearSlots F R z.1 i} (-a.toAdd) z.2)
      left_inv := by
        rintro ⟨q,x⟩
        apply Prod.ext
        · rfl
        · funext i
          simp only [slotMotion_apply]
          split <;> simp_all
      right_inv := by
        rintro ⟨q,x⟩
        apply Prod.ext
        · rfl
        · funext i
          simp only [slotMotion_apply]
          split <;> simp_all }
  map_one' := by
    ext ⟨q,x⟩ <;> simp [slotMotion_apply]
  map_mul' a b := by
    apply Equiv.ext
    rintro ⟨q,x⟩
    apply Prod.ext
    · rfl
    · funext i
      change slotMotion {j | nearSlots F R q j} (a.toAdd + b.toAdd) x i =
        slotMotion {j | nearSlots F R q j} a.toAdd
          (slotMotion {j | nearSlots F R q j} b.toAdd x) i
      simp only [slotMotion_apply]
      split <;> simp_all [add_assoc]

/-- The resulting concrete skew-product permutations commute with the shift. -/
theorem dynamicCompression_commutes (F : MarkerFactor Q) (R : ℕ) (a : Multiplicative A) :
    Commute (dynamicCompression F R a) (factorShift (A := A) F) := by
  apply Equiv.ext
  rintro ⟨q,x⟩
  apply Prod.ext
  · rfl
  · funext i
    change (slotMotion {j | nearSlots F R (F.shift q) j} a.toAdd (moveLabels 1 x)) i =
      moveLabels 1 (slotMotion {j | nearSlots F R q j} a.toAdd x) i
    rw [slotMotion_apply]
    change (if nearSlots F R (F.shift q) i then a.toAdd + x (i-1) else x (i-1)) = _
    change _ = slotMotion {j | nearSlots F R q j} a.toAdd x (i-1)
    rw [slotMotion_apply]
    have h : nearSlots F R (F.shift q) i ↔ nearSlots F R q (i-1) := by
      simpa using nearSlots_shift F R q (i-1)
    simp only [Set.mem_ofPred_eq, h]

end Dynamic
end FirstOrderMarkers

namespace FirstOrderMarkers

/-- Fiberwise, the shift-commuting map is precisely the previously constructed
finite list of full and remainder layers. The `large` premise follows from
`reserved_card` when the marker-designated slots are supplied. -/
theorem dynamicCompression_is_layers {Q A : Type*} [AddCommGroup A]
    (F : MarkerFactor Q) (R ℓ : ℕ) (hℓ : 0 < ℓ) (q : Q)
    (large : ∀ c, ℓ ≤ (markerSlots (F.markers q) (F.slots q) R c).card)
    (a : Multiplicative A) (x : ℤ → A) :
    dynamicCompression F R a (q,x) =
      (q, compressed (markerSlots (F.markers q) (F.slots q) R) large
        (markerSlots_disjoint (F.markers q) (F.slots q) R) a x) := by
  apply Prod.ext
  · rfl
  · change slotMotion {i | nearSlots F R q i} a.toAdd x = _
    rw [compressed_eq_motion _ _ _ hℓ a x]
    have hs : {i | nearSlots F R q i} = SlotSupport (markerSlots (F.markers q) (F.slots q) R) := by
      ext i
      exact (marker_support (F.markers q) (F.slots q) R i).symm
    rw [hs]

end FirstOrderMarkers

namespace FirstOrderMarkers

set_option maxHeartbeats 800000 in
/-- For odd p, every translation of the p^ℓ tuple alphabet is even.
This applies equally to the masked remainder vectors. -/
theorem tupleTranslation_even (p ℓ : ℕ) [NeZero p] (hp : Odd p)
    (v : Multiplicative (Fin ℓ → ZMod p)) :
    Equiv.Perm.sign (tupleTranslations v) = 1 := by
  classical
  have hcard : Odd (Fintype.card (Multiplicative (Fin ℓ → ZMod p))) := by
    simpa [Fintype.card_fun, ZMod.card] using (hp.pow (n := ℓ))
  have ho : Odd (orderOf (tupleTranslations v)) :=
    Odd.of_dvd_nat hcard ((orderOf_map_dvd tupleTranslations v).trans orderOf_dvd_card)
  have hos : Odd (orderOf (Equiv.Perm.sign (tupleTranslations v))) :=
    Odd.of_dvd_nat ho (orderOf_map_dvd Equiv.Perm.sign (tupleTranslations v))
  rcases Int.units_eq_one_or (Equiv.Perm.sign (tupleTranslations v)) with he | he
  · exact he
  · have hpow := pow_orderOf_eq_one (Equiv.Perm.sign (tupleTranslations v))
    rw [he] at hos hpow
    rw [hos.neg_one_pow] at hpow
    have hneq : (-1 : ℤˣ) ≠ 1 := by decide
    exact False.elim (hneq hpow)

end FirstOrderMarkers

namespace FirstOrderMarkers

/-- The upstream designated-slot input implies the size premise required by
all the group and remainder layers, simultaneously for every marker. -/
theorem markerSlots_large (M S : Set ℤ) (B R ℓ : ℕ) (hBR : B ≤ R)
    (sep : ∀ c ∈ M, ∀ d ∈ M, c ≠ d → (2 * (B : ℤ)) < |c-d|)
    (designated : ∀ c : M, Fin ℓ ↪ ℤ)
    (inSlots : ∀ (c : M) j, designated c j ∈ S)
    (near : ∀ (c : M) j, |designated c j - c.val| ≤ B) :
    ∀ c, ℓ ≤ (markerSlots M S R c).card := by
  intro c
  exact reserved_card hBR sep c.property (designated c) (inSlots c) (near c)

end FirstOrderMarkers
