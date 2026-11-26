import Rubin.ShiftModel

open Set
open SymbolicDynamics.FullShift
namespace ShiftModel

variable {A : Type*} [TopologicalSpace A] [DiscreteTopology A]

/-- The cylinder of a finite pattern, restricted to the subshift. -/
def windowCylinder (X : Subshift A) (S : Finset ℤ) (w : S → A) : Set (Point X) :=
  {x | ∀ i : S, x.1 i = w i}

theorem windowCylinder_open (X : Subshift A) (S : Finset ℤ) (w : S → A) :
    IsOpen (windowCylinder X S w) := by
  classical
  have heq : windowCylinder X S w = ⋂ i : S, {x : Point X | x.1 i = w i} := by
    ext x
    simp [windowCylinder]
  rw [heq]
  apply isOpen_iInter_of_finite
  intro i
  have hc : Continuous (fun x : Point X => x.1 (i : ℤ)) :=
    (continuous_apply (i : ℤ)).comp continuous_subtype_val
  exact (isOpen_discrete {w i}).preimage hc

/-- Mixing is uniform across the finitely many nonempty cylinders of any fixed support. -/
theorem mixing_uniform_windows [Finite A] (X : Subshift A) (hm : Mixing X)
    (S : Finset ℤ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ x y : Point X, ∃ z : Point X,
      (∀ i ∈ S, z.1 i = x.1 i) ∧
      (∀ i ∈ S, z.1 ((n : ℤ) + i) = y.1 i) := by
  classical
  let W := {w : S → A // (windowCylinder X S w).Nonempty}
  have hpair : ∀ a b : W, ∃ N : ℕ, ∀ n ≥ N,
      ∃ z ∈ windowCylinder X S a.1, translate X (n : ℤ) z ∈ windowCylinder X S b.1 := by
    intro a b
    exact hm _ _ (windowCylinder_open X S a.1) (windowCylinder_open X S b.1) a.2 b.2
  let bound : W × W → ℕ := fun p => Classical.choose (hpair p.1 p.2)
  obtain ⟨N, hN⟩ := Finite.exists_le bound
  refine ⟨N, ?_⟩
  intro n hn x y
  let a : W := ⟨fun i => x.1 i, ⟨x, fun _ => rfl⟩⟩
  let b : W := ⟨fun i => y.1 i, ⟨y, fun _ => rfl⟩⟩
  have hn' : bound (a,b) ≤ n := le_trans (hN (a,b)) hn
  obtain ⟨z, hz1, hz2⟩ := Classical.choose_spec (hpair a b) n hn'
  refine ⟨z, ?_, ?_⟩
  · intro i hi
    exact hz1 ⟨i,hi⟩
  · intro i hi
    exact hz2 ⟨i,hi⟩

/-- Replace a given positive period by its least positive period. -/
theorem leastPeriod_le_of_period (X : Subshift A) (x : Point X) (n : ℕ)
    (hn : 0 < n) (hx : translate X (n : ℤ) x = x) :
    ∃ m ≤ n, LeastPeriod X x m := by
  classical
  let P : ℕ → Prop := fun m => 0 < m ∧ translate X (m : ℤ) x = x
  have hP : ∃ m, P m := ⟨n, hn, hx⟩
  let m := Nat.find hP
  have hm : P m := Nat.find_spec hP
  refine ⟨m, Nat.find_min' hP ⟨hn,hx⟩, hm.1, hm.2, ?_⟩
  intro k hk hkm hfix
  exact (Nat.find_min hP hkm) ⟨hk,hfix⟩

/-- A uniform centered finite neighborhood determines the defining SFT condition. -/
theorem finiteType_centered_window [Inhabited A] (X : Subshift A) (hf : FiniteType X) :
    ∃ (U : Set (ℤ → A)) (R : ℕ),
      (∀ x y : ℤ → A, (∀ i : ℤ, -(R : ℤ) ≤ i → i ≤ R → x i = y i) →
        (x ∈ U ↔ y ∈ U)) ∧
      (∀ x : ℤ → A, x ∈ X.carrier ↔ ∀ n : ℤ, shift n x ∈ U) := by
  classical
  obtain ⟨U, S, _, hlocal, hcore⟩ := finiteType_clopen_window X hf
  obtain ⟨R, hR⟩ := Finite.exists_le (fun i : S => Int.natAbs i.1)
  refine ⟨U, R, ?_, hcore⟩
  intro x y hxy
  apply hlocal x y
  intro i hi
  have hi' : i.natAbs ≤ R := hR ⟨i, hi⟩
  have hib : -(R : ℤ) ≤ i ∧ i ≤ R := by
    have hh : (i.natAbs : ℤ) ≤ (R : ℤ) := by exact_mod_cast hi'
    have hab : |i| ≤ (R : ℤ) := by simpa using hh
    exact (abs_le.mp hab)
  exact hxy i hib.1 hib.2

/-- Any periodic point of bounded positive period also has bounded least period. -/
theorem periodAtMost_of_period (X : Subshift A) (x : Point X) (n T : ℕ)
    (hn : 0 < n) (hbound : n ≤ T) (hx : translate X (n : ℤ) x = x) :
    x ∈ PeriodAtMost X T := by
  obtain ⟨m, hm, hp⟩ := leastPeriod_le_of_period X x n hn hx
  exact ⟨m, le_trans hm hbound, hp⟩

/-- Finite-type membership follows if each centered defining window appears in X. -/
theorem mem_of_locally_realized [Inhabited A] (X : Subshift A) (hf : FiniteType X) :
    ∃ R : ℕ, ∀ y : ℤ → A,
      (∀ k : ℤ, ∃ x : Point X, ∀ i : ℤ, -(R : ℤ) ≤ i → i ≤ R →
        y (k + i) = x.1 i) → y ∈ X.carrier := by
  obtain ⟨U, R, hlocal, hcore⟩ := finiteType_centered_window X hf
  refine ⟨R, ?_⟩
  intro y hy
  apply (hcore y).2
  intro k
  obtain ⟨x, hx⟩ := hy k
  have hU : x.1 ∈ U := by
    have h := (hcore x.1).1 x.2 0
    simpa [shift] using h
  apply (hlocal (shift k y) x.1 ?_).2 hU
  intro i hi hj
  exact hx i hi hj

/-- Periodically repeat the segment of a configuration beginning at zero. -/
def repeatSegment (x : ℤ → A) (p : ℕ) : ℤ → A :=
  fun i => x (i % (p : ℤ))

theorem repeatSegment_period (x : ℤ → A) (p : ℕ) (i : ℤ) :
    repeatSegment x p ((p : ℤ) + i) = repeatSegment x p i := by
  simp [repeatSegment]

theorem repeatSegment_agrees (x : ℤ → A) (p : ℕ) (i : ℤ)
    (hi : 0 ≤ i) (hip : i < p) : repeatSegment x p i = x i := by
  simp [repeatSegment, Int.emod_eq_of_lt hi hip]

/-- A locally realized repeated word is a genuine periodic point of the SFT. -/
theorem periodic_repeat_of_local [Inhabited A] (X : Subshift A) (hf : FiniteType X) :
    ∃ R : ℕ, ∀ (x : ℤ → A) (p : ℕ), 0 < p →
      (∀ k : ℤ, ∃ z : Point X, ∀ i : ℤ, -(R : ℤ) ≤ i → i ≤ R →
        repeatSegment x p (k + i) = z.1 i) →
      ∃ y : Point X, translate X (p : ℤ) y = y ∧
        ∀ i : ℤ, 0 ≤ i → i < p → y.1 i = x i := by
  obtain ⟨R, hR⟩ := mem_of_locally_realized X hf
  refine ⟨R, ?_⟩
  intro x p hp hlocal
  let y : Point X := ⟨repeatSegment x p, hR _ hlocal⟩
  refine ⟨y, ?_, ?_⟩
  · apply Subtype.ext
    funext i
    exact repeatSegment_period x p i
  · intro i hi hip
    exact repeatSegment_agrees x p i hi hip

/-- Centered-window approximation by periodic points implies density. -/
theorem periodic_dense_of_window_approx (X : Subshift A)
    (happrox : ∀ x : Point X, ∀ r : ℕ, ∃ y : Point X,
      Periodic X y ∧ ∀ i : ℤ, -(r : ℤ) ≤ i → i ≤ r → y.1 i = x.1 i) :
    Dense {y : Point X | Periodic X y} := by
  classical
  apply dense_iff_inter_open.mpr
  intro V hV hne
  obtain ⟨x, hx⟩ := hne
  obtain ⟨U, hU, hUV⟩ := isOpen_induced_iff.mp hV
  have hxU : x.1 ∈ U := by
    have : x ∈ Subtype.val ⁻¹' U := hUV.symm ▸ hx
    exact this
  obtain ⟨S, u, hu, hsub⟩ := isOpen_pi_iff.mp hU x.1 hxU
  obtain ⟨r, hr⟩ := Finite.exists_le (fun i : S => Int.natAbs i.1)
  obtain ⟨y, hyp, hxy⟩ := happrox x r
  refine ⟨y, ?_, hyp⟩
  have hyU : y.1 ∈ U := by
    apply hsub
    apply Set.mem_pi.mpr
    intro i hi
    have hib : -(r : ℤ) ≤ i ∧ i ≤ r := by
      have hh : (i.natAbs : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr ⟨i, hi⟩
      have hab : |i| ≤ (r : ℤ) := by simpa using hh
      exact abs_le.mp hab
    rw [hxy i hib.1 hib.2]
    exact (hu i hi).2
  have : y ∈ Subtype.val ⁻¹' U := hyU
  rwa [hUV] at this

/-- A bounded closing statement with ordinary periods gives least-period bounds
and periodic density.  The bounded-closing hypothesis is explicit. -/
theorem bounded_period_consequences (X : Subshift A)
    (hclose : ∃ C : ℕ, ∀ (x : Point X) (r : ℕ), ∃ (y : Point X) (p : ℕ),
      0 < p ∧ p ≤ 2 * r + 1 + C ∧ translate X (p : ℤ) y = y ∧
      ∀ i : ℤ, -(r : ℤ) ≤ i → i ≤ r → y.1 i = x.1 i) :
    (∃ C : ℕ, ∀ (x : Point X) (r : ℕ), ∃ y : Point X,
      y ∈ PeriodAtMost X (2 * r + 1 + C) ∧
      ∀ i : ℤ, -(r : ℤ) ≤ i → i ≤ r → y.1 i = x.1 i) ∧
    Dense {y : Point X | Periodic X y} := by
  obtain ⟨C, hC⟩ := hclose
  constructor
  · refine ⟨C, ?_⟩
    intro x r
    obtain ⟨y, p, hp, hb, hf, ha⟩ := hC x r
    exact ⟨y, periodAtMost_of_period X y p _ hp hb hf, ha⟩
  · apply periodic_dense_of_window_approx X
    intro x r
    obtain ⟨y, p, hp, hb, hf, ha⟩ := hC x r
    exact ⟨y, ⟨p, hp, hf⟩, ha⟩

/-- A word with matching endpoint neighborhoods repeats without introducing a new
finite-type window. The endpoint is allowed to overlap outside the fundamental word. -/
theorem periodic_repeat_of_matching_endpoints [Inhabited A] (X : Subshift A)
    (hf : FiniteType X) : ∃ R : ℕ, ∀ (x : Point X) (p : ℕ),
      (2 * R : ℕ) < p →
      (∀ i : ℤ, -(R : ℤ) ≤ i → i ≤ R → x.1 (p + i) = x.1 i) →
      ∃ y : Point X, translate X (p : ℤ) y = y ∧
        ∀ i : ℤ, 0 ≤ i → i < p → y.1 i = x.1 i := by
  obtain ⟨R, hR⟩ := periodic_repeat_of_local X hf
  refine ⟨R, ?_⟩
  intro x p hp hend
  have hpz : (0 : ℤ) < p := by exact_mod_cast (show 0 < p by omega)
  have hlarge : (2 : ℤ) * R < p := by exact_mod_cast hp
  have hmod : ∀ j : ℤ, -(R : ℤ) ≤ j → j < (p : ℤ) + R →
      x.1 (j % (p : ℤ)) = x.1 j := by
    intro j hj hj'
    by_cases hneg : j < 0
    · have hpos : 0 ≤ j + p := by omega
      have hlt : j + p < (p : ℤ) := by omega
      have he : j % (p : ℤ) = j + p := by
        calc
          j % (p : ℤ) = (j + p) % (p : ℤ) := (Int.add_emod_right _ _).symm
          _ = j + p := Int.emod_eq_of_lt hpos hlt
      rw [he, add_comm]
      exact hend j hj (by omega)
    · by_cases hlt : j < p
      · rw [Int.emod_eq_of_lt (by omega) hlt]
      · have hpos : 0 ≤ j - p := by omega
        have hsmall : j - p < (p : ℤ) := by omega
        have he : j % (p : ℤ) = j - p := by
          calc
            j % (p : ℤ) = (j - p + p) % (p : ℤ) := by congr 1 <;> omega
            _ = (j - p) % (p : ℤ) := Int.add_emod_right _ _
            _ = j - p := Int.emod_eq_of_lt hpos hsmall
        rw [he]
        have hh := hend (j - p) (by omega) (by omega)
        have heq : (p : ℤ) + (j - p) = j := by omega
        rw [heq] at hh
        exact hh.symm
  apply hR x.1 p (by omega)
  intro k
  let m := k % (p : ℤ)
  have hm0 : 0 ≤ m := Int.emod_nonneg k (by omega)
  have hmp : m < p := Int.emod_lt_of_pos k hpz
  refine ⟨translate X m x, ?_⟩
  intro i hi hi'
  change x.1 ((k + i) % (p : ℤ)) = x.1 (m + i)
  rw [← Int.emod_add_emod]
  exact hmod (m + i) (by omega) (by omega)

/-- Two points can be pasted at a cut when they agree on a sufficiently
wide neighborhood of the cut. -/
theorem finiteType_paste [Inhabited A] (X : Subshift A) (hf : FiniteType X) :
    ∃ R : ℕ, ∀ (x z : Point X) (c : ℤ),
      (∀ i : ℤ, -(R : ℤ) ≤ i → i ≤ R → x.1 (c + i) = z.1 (c + i)) →
      (fun j => if j < c then x.1 j else z.1 j) ∈ X.carrier := by
  classical
  obtain ⟨R, hR⟩ := mem_of_locally_realized X hf
  refine ⟨R, ?_⟩
  intro x z c heq
  apply hR
  intro k
  by_cases hk : k < c
  · refine ⟨translate X k x, ?_⟩
    intro i hi hj
    change (if k + i < c then x.1 (k + i) else z.1 (k + i)) = x.1 (k + i)
    by_cases h : k + i < c
    · simp [h]
    · simp only [h, ↓reduceIte]
      have he := heq (k + i - c) (by omega) (by omega)
      have hs : c + (k + i - c) = k + i := by omega
      rw [hs] at he
      exact he.symm
  · refine ⟨translate X k z, ?_⟩
    intro i hi hj
    change (if k + i < c then x.1 (k + i) else z.1 (k + i)) = z.1 (k + i)
    by_cases h : k + i < c
    · simp only [h, ↓reduceIte]
      have he := heq (k + i - c) (by omega) (by omega)
      have hs : c + (k + i - c) = k + i := by omega
      simpa [hs] using he
    · simp [h]

/-- Bounded periodic closing for a mixing two-sided finite-type subshift. -/
theorem mixing_finiteType_bounded_closing [Finite A] [Inhabited A]
    (X : Subshift A) (hm : Mixing X) (hf : FiniteType X) :
    ∃ C : ℕ, ∀ (x : Point X) (r : ℕ), ∃ (y : Point X) (p : ℕ),
      0 < p ∧ p ≤ 2 * r + 1 + C ∧ translate X (p : ℤ) y = y ∧
      ∀ i : ℤ, -(r : ℤ) ≤ i → i ≤ r → y.1 i = x.1 i := by
  classical
  obtain ⟨R₁, hrep⟩ := periodic_repeat_of_matching_endpoints X hf
  obtain ⟨R₂, hpaste⟩ := finiteType_paste X hf
  let R := max R₁ R₂
  let S : Finset ℤ := Finset.Icc (-(R : ℤ)) (R : ℤ)
  obtain ⟨N, hN⟩ := mixing_uniform_windows X hm S
  let D := N + 2 * R + 1
  refine ⟨2 * R + D, ?_⟩
  intro x r
  let L := 2 * r + 2 * R + 1
  let p := L + D
  let a := translate X (-(r : ℤ) - (R : ℤ)) x
  let b := translate X (L : ℤ) a
  have hD : N ≤ D := by dsimp [D]; omega
  obtain ⟨z, hzleft, hzright⟩ := hN D hD b a
  let z' := translate X (-(L : ℤ)) z
  have hR₁ : R₁ ≤ R := le_max_left _ _
  have hR₂ : R₂ ≤ R := le_max_right _ _
  have hLR : (R : ℤ) < L := by dsimp [L]; push_cast; omega
  have hDR : (R : ℤ) ≤ D := by dsimp [D]; push_cast; omega
  have hpR : (2 * R₁ : ℕ) < p := by dsimp [p, L, D]; omega
  have halign : ∀ i : ℤ, -(R : ℤ) ≤ i → i ≤ R →
      a.1 ((L : ℤ) + i) = z'.1 ((L : ℤ) + i) := by
    intro i hi hj
    have his : i ∈ S := Finset.mem_Icc.mpr ⟨hi,hj⟩
    have h := hzleft i his
    change z.1 i = a.1 ((L : ℤ) + i) at h
    change a.1 ((L : ℤ) + i) = z.1 (-(L : ℤ) + ((L : ℤ) + i))
    have : -(L : ℤ) + ((L : ℤ) + i) = i := by omega
    rw [this]
    exact h.symm
  let vfun : ℤ → A := fun j => if j < (L : ℤ) then a.1 j else z'.1 j
  have hv : vfun ∈ X.carrier := hpaste a z' L (by
    intro i hi hj
    apply halign i <;> omega)
  let v : Point X := ⟨vfun, hv⟩
  have hend : ∀ i : ℤ, -(R₁ : ℤ) ≤ i → i ≤ R₁ →
      v.1 ((p : ℤ) + i) = v.1 i := by
    intro i hi hj
    have hiR : -(R : ℤ) ≤ i := by omega
    have hjR : i ≤ R := by omega
    have his : i ∈ S := Finset.mem_Icc.mpr ⟨hiR,hjR⟩
    have hz := hzright i his
    have hleft : i < (L : ℤ) := by omega
    have hright : ¬ (p : ℤ) + i < L := by
      dsimp [p]; push_cast; omega
    change (if (p : ℤ) + i < L then a.1 ((p : ℤ) + i) else z'.1 ((p : ℤ) + i)) =
      (if i < L then a.1 i else z'.1 i)
    simp only [hleft, hright, ↓reduceIte]
    change z.1 (-(L : ℤ) + ((p : ℤ) + i)) = a.1 i
    have harg : -(L : ℤ) + ((p : ℤ) + i) = (D : ℤ) + i := by dsimp [p]; push_cast; omega
    rw [harg]
    exact hz
  obtain ⟨w, hw, hwagree⟩ := hrep v p hpR hend
  let t : ℤ := (r : ℤ) + R
  let y := translate X t w
  refine ⟨y, p, by dsimp [p,L,D]; omega, ?_, ?_, ?_⟩
  · dsimp [p,L]; omega
  · apply Subtype.ext
    funext i
    have heq := congrArg (fun q : Point X => q.1 (t + i)) hw
    change w.1 ((p : ℤ) + (t + i)) = w.1 (t + i) at heq
    change w.1 (t + ((p : ℤ) + i)) = w.1 (t + i)
    simpa only [add_assoc, add_left_comm, add_comm] using heq
  · intro i hi hj
    have h0 : 0 ≤ t + i := by dsimp [t]; omega
    have hL : t + i < (L : ℤ) := by dsimp [t,L]; push_cast; omega
    have hp : t + i < (p : ℤ) := by dsimp [p]; push_cast; omega
    change w.1 (t + i) = x.1 i
    rw [hwagree (t + i) h0 hp]
    change (if t + i < L then a.1 (t + i) else z'.1 (t + i)) = x.1 i
    simp only [hL, ↓reduceIte]
    change x.1 (-(r : ℤ) - (R : ℤ) + (t + i)) = x.1 i
    have ht : -(r : ℤ) - (R : ℤ) + (t + i) = i := by dsimp [t]; omega
    rw [ht]

/-- Least-period form of bounded closing, with density as a corollary. -/
theorem mixing_finiteType_leastPeriod_closing_and_dense [Finite A] [Inhabited A]
    (X : Subshift A) (hm : Mixing X) (hf : FiniteType X) :
    (∃ C : ℕ, ∀ (x : Point X) (r : ℕ), ∃ y : Point X,
      y ∈ PeriodAtMost X (2 * r + 1 + C) ∧
      ∀ i : ℤ, -(r : ℤ) ≤ i → i ≤ r → y.1 i = x.1 i) ∧
    Dense {y : Point X | Periodic X y} :=
  bounded_period_consequences X (mixing_finiteType_bounded_closing X hm hf)

/-- The periodic-density specialization stated in ShiftModel. -/
theorem bbPeriodicDensity [Finite A] [Inhabited A] (X : Subshift A) :
    BBPeriodicDensity X := by
  intro hm hf
  exact (mixing_finiteType_leastPeriod_closing_and_dense X hm hf).2

end ShiftModel
