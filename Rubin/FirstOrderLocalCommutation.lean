import Mathlib

/-!
# Local comparison through a letter factor

The pointwise window calculation in Brix–Bruce, Lemma 3.6, equation (3.3).
`X` models configurations via `cell`. Locality and window occurrence are
stated at every site; no topology or surjectivity of the letter map is needed.
-/

namespace FirstOrderLocalCommutation

variable {X A B : Type*}

def InWindow (center : Int) (radius : Nat) (site : Int) : Prop :=
  center - (radius : Int) ≤ site ∧ site ≤ center + (radius : Int)

def SameWindow (cell : X → Int → A) (radius : Nat) (site : Int)
    (x y : X) : Prop :=
  ∀ j, InWindow site radius j → cell x j = cell y j

def Occurs (cell : X → Int → A) (W : X → Prop)
    (radius : Nat) (site : Int) (x : X) : Prop :=
  ∃ w, W w ∧ SameWindow cell radius site x w

def Local (cell : X → Int → A) (radius : Nat) (g : X → X) : Prop :=
  ∀ x y j, SameWindow cell radius j x y → cell (g x) j = cell (g y) j

def Fixes (W : X → Prop) (g : X → X) : Prop :=
  ∀ x, W x → g x = x

def PreservesFactor (cell : X → Int → A) (q : A → B) (g : X → X) : Prop :=
  ∀ x j, q (cell (g x) j) = q (cell x j)

theorem inWindow_center (j : Int) (r : Nat) : InWindow j r j := by
  unfold InWindow
  omega

theorem inWindow_nested {k j i : Int} {r s R : Nat} (h : r + s ≤ R)
    (hj : InWindow k r j) (hi : InWindow j s i) : InWindow k R i := by
  unfold InWindow at *
  omega

theorem unchanged_of_occurs {cell : X → Int → A} {W : X → Prop}
    {g : X → X} {t R s : Nat} {x : X} {j k : Int}
    (localRule : Local cell t g) (fixed : Fixes W g)
    (radius : s + t ≤ R) (window : Occurs cell W R k x)
    (site : InWindow k s j) : cell (g x) j = cell x j := by
  obtain ⟨w, hw, hwEq⟩ := window
  have localEq : SameWindow cell t j x w := fun i hi =>
    hwEq i (inWindow_nested radius site hi)
  calc
    cell (g x) j = cell (g w) j := localRule x w j localEq
    _ = cell w j := congrArg (fun z => cell z j) (fixed w hw)
    _ = cell x j := (localEq j (inWindow_center j t)).symm


/-- The displayed change-site calculation in the proof of BB 3.6: the
conjugate changes exactly the sites changed by `a` on `g x`, and at every
such site both the input and output letters agree with the corresponding
letters before applying the inverse conjugator. -/
theorem conjugate_change_sites {cell : X → ℤ → A} {W : X → Prop}
    {a g gInv : X → X} {t R : ℕ}
    (leftInverse : ∀ x, gInv (g x) = x)
    (localInv : Local cell t gInv) (fixInv : Fixes W gInv)
    (longWindows : ∀ x k, cell (a x) k ≠ cell x k →
      Occurs cell W R k x ∧ Occurs cell W R k (a x))
    (wide : t + t ≤ R) (x : X) (j : ℤ) :
    (cell (gInv (a (g x))) j ≠ cell x j ↔ cell (a (g x)) j ≠ cell (g x) j) ∧
    (cell (a (g x)) j ≠ cell (g x) j →
      cell x j = cell (g x) j ∧ cell (gInv (a (g x))) j = cell (a (g x)) j) := by
  classical
  have near (k : ℤ) (changed : cell (a (g x)) k ≠ cell (g x) k)
      (hj : InWindow k t j) :
      cell x j = cell (g x) j ∧ cell (gInv (a (g x))) j = cell (a (g x)) j := by
    obtain ⟨hin, hout⟩ := longWindows (g x) k changed
    constructor
    · simpa only [leftInverse x] using unchanged_of_occurs localInv fixInv wide hin hj
    · exact unchanged_of_occurs localInv fixInv wide hout hj
  have away (ha : ¬ ∃ k, InWindow j t k ∧ cell (a (g x)) k ≠ cell (g x) k) :
      cell (gInv (a (g x))) j = cell x j := by
    have same : SameWindow cell t j (a (g x)) (g x) := by
      intro k hk
      exact Classical.byContradiction (fun h => ha ⟨k, hk, h⟩)
    simpa only [leftInverse x] using localInv (a (g x)) (g x) j same
  constructor
  · constructor
    · intro h
      by_contra hn
      by_cases hs : ∃ k, InWindow j t k ∧ cell (a (g x)) k ≠ cell (g x) k
      · obtain ⟨k, hk, hc⟩ := hs
        have hk' : InWindow k t j := by unfold InWindow at *; omega
        have hnear := near k hc hk'
        exact h (hnear.2.trans (hn.trans hnear.1.symm))
      · exact h (away hs)
    · intro h
      obtain ⟨hin, hout⟩ := near j h (inWindow_center j t)
      intro heq
      exact h (hout.symm.trans (heq.trans hin))
  · intro h
    exact near j h (inWindow_center j t)

/-- The pointwise form of (3.3). Conjugating a map whose changes have long
windows in `W` by a pointwise fixer of `W` preserves its letter factor. If
the conjugator also preserves that factor, the maps agree at every coordinate. -/
theorem local_conjugation {cell : X → Int → A} {W : X → Prop} {q : A → B}
    {a g gInv : X → X} {t C R : Nat}
    (leftInverse : ∀ x, gInv (g x) = x)
    (localG : Local cell t g) (localInv : Local cell t gInv)
    (fixG : Fixes W g) (fixInv : Fixes W gInv)
    (factorA : PreservesFactor cell q a)
    (localA : ∀ x y j, (∀ i, q (cell x i) = q (cell y i)) →
      SameWindow cell C j x y → cell (a x) j = cell (a y) j)
    (longWindows : ∀ x k, cell (a x) k ≠ cell x k →
      Occurs cell W R k x ∧ Occurs cell W R k (a x))
    (wide : 2 * t + C ≤ R) :
    PreservesFactor cell q (fun x => gInv (a (g x))) ∧
      (PreservesFactor cell q g →
        ∀ x j, cell (gInv (a (g x))) j = cell (a x) j) := by
  classical
  have wideT : t + t ≤ R := by omega
  have wideC : C + t ≤ R := by omega
  have pairNear (x : X) (k j : Int)
      (changed : cell (a (g x)) k ≠ cell (g x) k) (near : InWindow k t j) :
      cell (gInv (a (g x))) j = cell (a (g x)) j ∧
        cell (g x) j = cell x j := by
    obtain ⟨inputWindow, outputWindow⟩ := longWindows (g x) k changed
    refine ⟨unchanged_of_occurs localInv fixInv wideT outputWindow near, ?_⟩
    have h := unchanged_of_occurs localInv fixInv wideT inputWindow near
    rw [leftInverse x] at h
    exact h.symm
  have unchangedAway (x : X) (j : Int)
      (away : ¬ ∃ k, InWindow j t k ∧ cell (a (g x)) k ≠ cell (g x) k) :
      cell (gInv (a (g x))) j = cell x j := by
    have same : SameWindow cell t j (a (g x)) (g x) := by
      intro k near
      exact Classical.byContradiction fun h => away ⟨k, near, h⟩
    simpa only [leftInverse x] using localInv (a (g x)) (g x) j same
  have compareSite (x : X) (j : Int) :
      (cell (gInv (a (g x))) j = cell (a (g x)) j ∧ cell (g x) j = cell x j) ∨
        (cell (gInv (a (g x))) j = cell x j ∧
          cell (a (g x)) j = cell (g x) j) := by
    by_cases h : ∃ k, InWindow j t k ∧ cell (a (g x)) k ≠ cell (g x) k
    · obtain ⟨k, near, changed⟩ := h
      have near' : InWindow k t j := by
        unfold InWindow at *
        omega
      exact Or.inl (pairNear x k j changed near')
    · exact Or.inr ⟨unchangedAway x j h,
        Classical.byContradiction fun hChange => h ⟨j, inWindow_center j t, hChange⟩⟩
  constructor
  · intro x j
    rcases compareSite x j with ⟨change, fixed⟩ | ⟨fixed, _⟩
    · rw [change, factorA, fixed]
    · rw [fixed]
  · intro factorG x j
    have factorEq : ∀ i, q (cell x i) = q (cell (g x) i) :=
      fun i => (factorG x i).symm
    by_cases changeG : cell (a (g x)) j ≠ cell (g x) j
    · have inputWindow := (longWindows (g x) j changeG).1
      have same : SameWindow cell C j x (g x) := by
        intro i near
        simpa only [leftInverse x] using
          unchanged_of_occurs localInv fixInv wideC inputWindow near
      calc
        cell (gInv (a (g x))) j = cell (a (g x)) j :=
          (pairNear x j j changeG (inWindow_center j t)).1
        _ = cell (a x) j := (localA x (g x) j factorEq same).symm
    · have noChangeG : cell (a (g x)) j = cell (g x) j :=
        Classical.byContradiction changeG
      have afterFixed : cell (gInv (a (g x))) j = cell x j := by
        rcases compareSite x j with ⟨ha, hx⟩ | ⟨ha, _⟩
        · exact ha.trans (noChangeG.trans hx)
        · exact ha
      have noChangeX : cell (a x) j = cell x j := by
        apply Classical.byContradiction
        intro changeX
        have inputWindow := (longWindows x j changeX).1
        have same : SameWindow cell C j x (g x) := by
          intro i near
          exact (unchanged_of_occurs localG fixG wideC inputWindow near).symm
        exact changeX ((localA x (g x) j factorEq same).trans
          (noChangeG.trans (same j (inWindow_center j C)).symm))
      exact afterFixed.trans noChangeX.symm


/-- Uniform radii yield the two eventual claims of (3.3), for each fixed
conjugator.  The stage is explicit: any index with `r i ≥ 2*t+C` works. -/
theorem eventual_local_conjugation {cell : X → ℤ → A} {W : X → Prop}
    {q : A → B} {a : ℕ → X → X} {g gInv : X → X} {r : ℕ → ℕ} {t C : ℕ}
    (htend : Filter.Tendsto r Filter.atTop Filter.atTop)
    (leftInverse : ∀ x, gInv (g x) = x)
    (localG : Local cell t g) (localInv : Local cell t gInv)
    (fixG : Fixes W g) (fixInv : Fixes W gInv)
    (factorA : ∀ i, PreservesFactor cell q (a i))
    (localA : ∀ i x y j, (∀ k, q (cell x k) = q (cell y k)) →
      SameWindow cell C j x y → cell (a i x) j = cell (a i y) j)
    (longWindows : ∀ i x k, cell (a i x) k ≠ cell x k →
      Occurs cell W (r i) k x ∧ Occurs cell W (r i) k (a i x)) :
    ∀ᶠ i in Filter.atTop,
      PreservesFactor cell q (fun x => gInv (a i (g x))) ∧
      (PreservesFactor cell q g →
        ∀ x j, cell (gInv (a i (g x))) j = cell (a i x) j) := by
  filter_upwards [htend.eventually (Filter.eventually_ge_atTop (2 * t + C))] with i hi
  exact local_conjugation leftInverse localG localInv fixG fixInv (factorA i)
    (localA i) (longWindows i) hi


/-- The zero-site conditions in `OrbitRecognition.BB36Hypotheses` propagate
to every site under shift equivariance. The shift of a configuration need not
be represented by a concrete function subtype here; `cellShift` records the
usual convention. -/
theorem translate_origin_estimates {cell : X → ℤ → A} {W : X → Prop}
    {q : A → B} {a : X → X} {C R : ℕ} (shift : ℤ → X → X)
    (cellShift : ∀ k x j, cell (shift k x) j = cell x (j + k))
    (shiftW : ∀ k x, W x → W (shift k x))
    (commutes : ∀ k x, a (shift k x) = shift k (a x))
    (originLocal : ∀ x y, (∀ j, q (cell x j) = q (cell y j)) →
      SameWindow cell C 0 x y → cell (a x) 0 = cell (a y) 0)
    (originWindows : ∀ x, cell (a x) 0 ≠ cell x 0 →
      Occurs cell W R 0 x ∧ Occurs cell W R 0 (a x)) :
    (∀ x y k, (∀ j, q (cell x j) = q (cell y j)) →
      SameWindow cell C k x y → cell (a x) k = cell (a y) k) ∧
    (∀ x k, cell (a x) k ≠ cell x k →
      Occurs cell W R k x ∧ Occurs cell W R k (a x)) := by
  have windowShift (x : X) (k : ℤ) : Occurs cell W R 0 (shift k x) →
      Occurs cell W R k x := by
    rintro ⟨w, hw, heq⟩
    refine ⟨shift (-k) w, shiftW (-k) w hw, ?_⟩
    intro j hj
    have hbound : InWindow 0 R (j - k) := by
      unfold InWindow at *
      omega
    have h := heq (j - k) hbound
    rw [cellShift, sub_add_cancel] at h
    simpa only [cellShift, ← sub_eq_add_neg] using h
  constructor
  · intro x y k hq hw
    have hq' : ∀ j, q (cell (shift k x) j) = q (cell (shift k y) j) := by
      intro j
      simpa only [cellShift] using hq (j + k)
    have hw' : SameWindow cell C 0 (shift k x) (shift k y) := by
      intro j hj
      rw [cellShift, cellShift]
      apply hw
      unfold InWindow at *
      omega
    have h := originLocal (shift k x) (shift k y) hq' hw'
    simpa only [commutes, cellShift, zero_add] using h
  · intro x k hchange
    have hchange' : cell (a (shift k x)) 0 ≠ cell (shift k x) 0 := by
      simpa only [commutes, cellShift, zero_add] using hchange
    obtain ⟨hin, hout⟩ := originWindows (shift k x) hchange'
    exact ⟨windowShift x k hin, windowShift (a x) k (by simpa only [commutes] using hout)⟩

section FiniteStage

variable {G Q : Type*} [Group G] [Group Q]

/-- The algebraic finite-image step of BB 3.6. `K` represents the pointwise
fixer of W, `L` the factor-preserving subgroup. The two eventual hypotheses
are exactly the two claims in (3.3), with no uniformity in the conjugator.
The last hypothesis is the finite-group obstruction used in the paper: an
element commuting with all its K-image conjugates must be trivial. -/
theorem finite_stage_extraction [Finite Q] (ρ : G →* Q)
    (K L : Subgroup G) (a : ℕ → G)
    (aL : ∀ i, a i ∈ L)
    (normalizes : ∀ i g, g ∈ K → a i * g * (a i)⁻¹ ∈ K)
    (conjugate_factor : ∀ g ∈ K, ∀ᶠ i in Filter.atTop,
      g⁻¹ * a i * g ∈ L)
    (eventual_commute : ∀ u ∈ K, u ∈ L → ∀ᶠ i in Filter.atTop,
      Commute u (a i))
    (obstruction : ∀ c : Q, (∀ g ∈ K, Commute c ((ρ g)⁻¹ * c * ρ g)) → c = 1) :
    ∀ᶠ i in Filter.atTop, ρ (a i) = 1 := by
  classical
  by_contra h
  have hfreq : ∃ᶠ i in Filter.atTop, ρ (a i) ≠ 1 := by
    simpa only [Filter.not_eventually, not_not] using h
  have hf : ∃ᶠ i in Filter.atTop, ∃ c : Q, ρ (a i) = c ∧ c ≠ 1 :=
    hfreq.mono (fun i hi => ⟨ρ (a i), rfl, hi⟩)
  obtain ⟨c, hc⟩ := Filter.frequently_exists.mp hf
  have hcn : c ≠ 1 := by
    obtain ⟨i, hi⟩ := hc.exists
    exact hi.2
  apply hcn
  apply obstruction c
  intro g hg
  obtain ⟨i, hif, hic⟩ := (hc.and_eventually (conjugate_factor g hg)).exists
  let u := g⁻¹ * a i * g * (a i)⁻¹
  have huK : u ∈ K := by
    have h1 : a i * g * (a i)⁻¹ ∈ K := normalizes i g hg
    simpa only [u, mul_assoc] using K.mul_mem (K.inv_mem hg) h1
  have huL : u ∈ L := L.mul_mem hic (L.inv_mem (aL i))
  obtain ⟨j, hj, hcomm⟩ := (hc.and_eventually (eventual_commute u huK huL)).exists
  have imageComm : Commute (ρ u) c := by
    have hh := hcomm.map ρ
    simpa only [hj.1] using hh
  have huImage : ρ u = (ρ g)⁻¹ * c * ρ g * c⁻¹ := by
    simp only [u, map_mul, map_inv, hif.1]
  rw [huImage] at imageComm
  change c * ((ρ g)⁻¹ * c * ρ g) = ((ρ g)⁻¹ * c * ρ g) * c
  have h := congrArg (fun z : Q => z * c) imageComm.eq
  simpa only [mul_assoc, inv_mul_cancel, mul_one] using h.symm


/-- The pointwise stabilizer of a family of configurations. -/
def fixer (act : G →* Equiv.Perm X) (W : X → Prop) : Subgroup G where
  carrier := {g | Fixes W (act g)}
  one_mem' := by intro x hx; simp
  mul_mem' := by
    intro g h hg hh x hx
    simpa only [map_mul, Equiv.Perm.mul_apply, hh x hx] using hg x hx
  inv_mem' := by
    intro g hg x hx
    have h := congrArg (act g⁻¹) (hg x hx)
    simpa using h.symm

/-- The elements preserving the letter factor in every coordinate. -/
def factorStabilizer (act : G →* Equiv.Perm X) (cell : X → ℤ → A)
    (q : A → B) : Subgroup G where
  carrier := {g | PreservesFactor cell q (act g)}
  one_mem' := by intro x j; simp
  mul_mem' := by
    intro g h hg hh x j
    simpa only [map_mul, Equiv.Perm.mul_apply] using (hg (act h x) j).trans (hh x j)
  inv_mem' := by
    intro g hg x j
    have h := hg (act g⁻¹ x) j
    simpa using h.symm

/-- A map carrying W onto itself normalizes its pointwise stabilizer. -/
theorem normalizes_fixer (act : G →* Equiv.Perm X) (W : X → Prop)
    (a g : G) (hg : g ∈ fixer act W)
    (hW : ∀ x, W x ↔ W (act a x)) :
    a * g * a⁻¹ ∈ fixer act W := by
  intro x hx
  have hpre : W (act a⁻¹ x) := by
    apply (hW _).2
    simpa using hx
  have hfix := hg (act a⁻¹ x) hpre
  change act (a * g * a⁻¹) x = x
  rw [map_mul, map_mul]
  simp only [Equiv.Perm.mul_apply]
  rw [hfix, map_inv]
  exact (act a).apply_symm_apply x

/-- The full finite-stage extraction from the long-window estimates. The
finite-group obstruction is isolated explicitly, as in BB 2.10(v); it is not
assumed that the sequence is eventually constant or that the cutoffs are
uniform in the conjugator. The action must be faithful to promote equality of
coordinates to equality in the group. -/
theorem finite_stage_from_windows [Finite Q]
    (ρ : G →* Q) (act : G →* Equiv.Perm X) (faithful : Function.Injective act)
    (cell : X → ℤ → A) (cell_injective : Function.Injective cell)
    (W : X → Prop) (q : A → B) (a : ℕ → G) (r : ℕ → ℕ) (C : ℕ)
    (htend : Filter.Tendsto r Filter.atTop Filter.atTop)
    (preserveW : ∀ i x, W x ↔ W (act (a i) x))
    (factorA : ∀ i, PreservesFactor cell q (act (a i)))
    (localA : ∀ i x y j, (∀ k, q (cell x k) = q (cell y k)) →
      SameWindow cell C j x y → cell (act (a i) x) j = cell (act (a i) y) j)
    (longWindows : ∀ i x k, cell (act (a i) x) k ≠ cell x k →
      Occurs cell W (r i) k x ∧ Occurs cell W (r i) k (act (a i) x))
    (localFixers : ∀ g ∈ fixer act W, ∃ t,
      Local cell t (act g) ∧ Local cell t (act g⁻¹))
    (obstruction : ∀ c : Q, (∀ g ∈ fixer act W,
      Commute c ((ρ g)⁻¹ * c * ρ g)) → c = 1) :
    ∀ᶠ i in Filter.atTop, ρ (a i) = 1 := by
  apply finite_stage_extraction ρ (fixer act W) (factorStabilizer act cell q) a
  · exact factorA
  · intro i g hg
    exact normalizes_fixer act W (a i) g hg (preserveW i)
  · intro g hg
    obtain ⟨t, hlocal, hinvlocal⟩ := localFixers g hg
    have hinv : g⁻¹ ∈ fixer act W := (fixer act W).inv_mem hg
    have he := eventual_local_conjugation htend
      (g := act g) (gInv := act g⁻¹)
      (fun x => by simp) hlocal hinvlocal hg hinv
      factorA localA longWindows
    filter_upwards [he] with i hi
    change PreservesFactor cell q (act (g⁻¹ * a i * g))
    intro x j
    simpa only [map_mul, Equiv.Perm.mul_apply] using hi.1 x j
  · intro g hg hfactor
    obtain ⟨t, hlocal, hinvlocal⟩ := localFixers g hg
    have hinv : g⁻¹ ∈ fixer act W := (fixer act W).inv_mem hg
    have he := eventual_local_conjugation htend
      (g := act g) (gInv := act g⁻¹)
      (fun x => by simp) hlocal hinvlocal hg hinv
      factorA localA longWindows
    filter_upwards [he] with i hi
    have heq : g⁻¹ * a i * g = a i := by
      apply faithful
      apply Equiv.Perm.ext
      intro x
      apply cell_injective
      funext j
      simpa only [map_mul, Equiv.Perm.mul_apply] using hi.2 hfactor x j
    change g * a i = a i * g
    calc
      g * a i = g * (g⁻¹ * a i * g) := by rw [heq]
      _ = a i * g := by group
  · exact obstruction


/-- Derivation of the finite-group obstruction from the group-theoretic
property that an abelian subgroup normalized by `D` is trivial. This builds
the subgroup generated by the D-conjugates, rather than assuming that a
single conjugate generates a normal subgroup. -/
theorem obstruction_of_no_normalized_abelian (D : Subgroup Q)
    (no_abelian : ∀ N : Subgroup Q, D ≤ Subgroup.normalizer N →
      IsMulCommutative N → N = ⊥)
    (c : Q) (hc : ∀ d ∈ D, Commute c (d⁻¹ * c * d)) : c = 1 := by
  let S : Set Q := {x | ∃ d ∈ D, x = d⁻¹ * c * d}
  let N : Subgroup Q := Subgroup.closure S
  have hS : ∀ x ∈ S, ∀ y ∈ S, Commute x y := by
    rintro x ⟨d, hd, rfl⟩ y ⟨e, he, rfl⟩
    have h := (hc (e * d⁻¹) (D.mul_mem he (D.inv_mem hd))).eq
    change d⁻¹ * c * d * (e⁻¹ * c * e) = e⁻¹ * c * e * (d⁻¹ * c * d)
    have h' := congrArg (fun z : Q => d⁻¹ * z * d) h
    simpa only [mul_inv_rev] using (by group at h' ⊢; exact h' :
      d⁻¹ * c * d * (e⁻¹ * c * e) = e⁻¹ * c * e * (d⁻¹ * c * d))
  have hcomm : IsMulCommutative N := by
    apply Subgroup.commutator_self_eq_bot_iff.mp
    apply le_antisymm
    · apply Subgroup.commutator_le.mpr
      intro x hx y hy
      have hxcent : x ∈ Subgroup.centralizer (N : Set Q) := by
        apply (Subgroup.centralizer_closure S ▸ ?_ : x ∈ Subgroup.centralizer (N : Set Q))
        rw [Subgroup.mem_centralizer_iff]
        intro z hz
        have hzcent : z ∈ Subgroup.centralizer (N : Set Q) := by
          rw [Subgroup.centralizer_closure, Subgroup.mem_centralizer_iff]
          intro w hw
          exact (hS w hw z hz).eq
        exact (Subgroup.mem_centralizer_iff.mp hzcent x hx).symm
      have hxy := Subgroup.mem_centralizer_iff.mp hxcent y hy
      change x * y * x⁻¹ * y⁻¹ = 1
      rw [← hxy]
      group
    · exact bot_le
  have hnorm : D ≤ Subgroup.normalizer N := by
    apply Subgroup.le_normalizer_closure_iff.mpr
    intro d hd x hx
    obtain ⟨e, he, rfl⟩ := hx
    apply Subgroup.subset_closure
    refine ⟨e * d⁻¹, D.mul_mem he (D.inv_mem hd), ?_⟩
    group
  have hN := no_abelian N hnorm hcomm
  have hcN : c ∈ N := Subgroup.subset_closure ⟨1, D.one_mem, by simp⟩
  simpa [hN] using hcN


/-- The group-theoretic content of BB 2.10(v) needed above: if `D` is a
nontrivial centerless simple perfect normal subgroup, it normalizes no
nontrivial abelian subgroup of the ambient group. This applies to the natural
alternating subgroup of a symmetric group in degree at least five. -/
theorem no_abelian_normalized_by_simple (D : Subgroup Q) [D.Normal]
    [IsSimpleGroup D] [Group.IsPerfect D]
    (hD : D ≠ ⊥) (hcent : Subgroup.centralizer (D : Set Q) = ⊥)
    (N : Subgroup Q) (hnorm : D ≤ Subgroup.normalizer N)
    (hcomm : IsMulCommutative N) : N = ⊥ := by
  have hi : ⁅D, N⁆ ≤ D ⊓ N := le_inf
    (Subgroup.commutator_le_left D N)
    (Subgroup.le_normalizer_iff_commutator_le_right.mp hnorm)
  let J : Subgroup D := (D ⊓ N).subgroupOf D
  have : J.Normal := Subgroup.normal_subgroupOf_of_le_normalizer (by
    apply Subgroup.le_normalizer_iff_commutator_le_right.mpr
    exact (Subgroup.commutator_mono le_rfl inf_le_right).trans hi)
  have hj : J = ⊥ ∨ J = ⊤ := Subgroup.Normal.eq_bot_or_eq_top J
  rcases hj with hj | hj
  · have hinter : D ⊓ N = ⊥ := by
      apply le_antisymm
      · intro x hx
        have hxJ : (⟨x, hx.1⟩ : D) ∈ J := hx
        rw [hj] at hxJ
        have : (⟨x, hx.1⟩ : D) = 1 := Subgroup.mem_bot.mp hxJ
        simpa using congrArg Subtype.val this
      · exact bot_le
    have hc : ⁅D, N⁆ = ⊥ := le_antisymm (hi.trans_eq hinter) bot_le
    have hn : N ≤ Subgroup.centralizer (D : Set Q) := by
      rw [Subgroup.le_centralizer_iff]
      exact Subgroup.commutator_eq_bot_iff_le_centralizer.mp hc
    exact le_antisymm (hn.trans_eq hcent) bot_le
  · have hDN : D ≤ N := by
      intro x hx
      have hxJ : (⟨x, hx⟩ : D) ∈ J := by rw [hj]; trivial
      exact hxJ.2
    have hh : ⁅D, D⁆ ≤ ⁅N, N⁆ := Subgroup.commutator_mono hDN hDN
    rw [Subgroup.commutator_eq_self,
      Subgroup.commutator_self_eq_bot_iff.mpr hcomm] at hh
    exact False.elim (hD (le_antisymm hh bot_le))


/-- The exact obstruction used by finite-stage extraction, assuming the
image of the pointwise fixer contains a centerless simple perfect normal
subgroup. -/
theorem obstruction_of_simple_image (ρ : G →* Q) (K : Subgroup G)
    (D : Subgroup Q) [D.Normal] [IsSimpleGroup D] [Group.IsPerfect D]
    (hD : D ≠ ⊥) (hcent : Subgroup.centralizer (D : Set Q) = ⊥)
    (himage : D ≤ K.map ρ) (c : Q)
    (hc : ∀ g ∈ K, Commute c ((ρ g)⁻¹ * c * ρ g)) : c = 1 := by
  apply obstruction_of_no_normalized_abelian D
    (no_abelian_normalized_by_simple D hD hcent) c
  intro d hd
  obtain ⟨g, hg, hge⟩ := himage hd
  simpa only [hge] using hc g hg


/-- Finite-stage extraction with the BB simple-group hypothesis in place of
the abstract obstruction. No subsequence is supplied as an assumption. -/
theorem finite_stage_extraction_simple [Finite Q] (ρ : G →* Q)
    (K L : Subgroup G) (a : ℕ → G) (D : Subgroup Q)
    [D.Normal] [IsSimpleGroup D] [Group.IsPerfect D]
    (hD : D ≠ ⊥) (hcent : Subgroup.centralizer (D : Set Q) = ⊥)
    (himage : D ≤ K.map ρ)
    (aL : ∀ i, a i ∈ L)
    (normalizes : ∀ i g, g ∈ K → a i * g * (a i)⁻¹ ∈ K)
    (conjugate_factor : ∀ g ∈ K, ∀ᶠ i in Filter.atTop,
      g⁻¹ * a i * g ∈ L)
    (eventual_commute : ∀ u ∈ K, u ∈ L → ∀ᶠ i in Filter.atTop,
      Commute u (a i)) :
    ∀ᶠ i in Filter.atTop, ρ (a i) = 1 :=
  finite_stage_extraction ρ K L a aL normalizes conjugate_factor eventual_commute
    (obstruction_of_simple_image ρ K D hD hcent himage)

end FiniteStage

end FirstOrderLocalCommutation
