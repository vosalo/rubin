import Mathlib

/-! Algebraic periodic cutoff and finite-index exponent correction. -/

namespace FirstOrderPeriodic

variable {G P Q A : Type*} [Group G] [Group P] [Group Q] [Group A]

/-- If a normal subgroup covers a perfect subgroup modulo an abelian normal
kernel, it contains the perfect subgroup already. -/
theorem perfect_le_of_abelian_kernel (π : P →* Q) (L : Subgroup P) [L.Normal]
    [IsMulCommutative π.ker] (s : A →* P) [Group.IsPerfect A]
    (hcover : ∀ a, ∃ l ∈ L, π l = π (s a)) : s.range ≤ L := by
  let K := π.ker
  have hle : s.range ≤ L ⊔ K := by
    rintro x ⟨a, rfl⟩
    obtain ⟨l, hl, he⟩ := hcover a
    have hk : l⁻¹ * s a ∈ K := by
      change π (l⁻¹ * s a) = 1
      simp [he]
    have hh := (L ⊔ K).mul_mem (show l ∈ L ⊔ K from (le_sup_left : L ≤ L ⊔ K) hl)
      (show l⁻¹ * s a ∈ L ⊔ K from (le_sup_right : K ≤ L ⊔ K) hk)
    simpa using hh
  have hcomm : ⁅L ⊔ K, L ⊔ K⁆ ≤ L := by
    rw [Subgroup.commutator_sup_right, Subgroup.commutator_sup_left,
      Subgroup.commutator_sup_left]
    apply sup_le <;> apply sup_le
    · exact Subgroup.commutator_le_left L L
    · exact Subgroup.commutator_le_left L K
    · exact Subgroup.commutator_le_right K L
    · have : ⁅K, K⁆ = ⊥ := Subgroup.commutator_self_eq_bot_iff.mpr inferInstance
      rw [this]; exact bot_le
  have : Group.IsPerfect s.range := Group.IsPerfect.range s
  have hp : ⁅s.range, s.range⁆ = s.range := Subgroup.commutator_eq_self
  calc
    s.range = ⁅s.range, s.range⁆ := hp.symm
    _ ≤ ⁅L ⊔ K, L ⊔ K⁆ := Subgroup.commutator_mono hle hle
    _ ≤ L := hcomm

/-- Products of law values and their inverses represent the verbal subgroup. -/
theorem exists_list_of_mem_closure (S : Set G) {g : G} (hg : g ∈ Subgroup.closure S) :
    ∃ xs : List G, (∀ x ∈ xs, x ∈ S ∨ x⁻¹ ∈ S) ∧ xs.prod = g := by
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact ⟨[x], by simpa using Or.inl hx, by simp⟩
  | one => exact ⟨[], by simp, by simp⟩
  | mul x y hx hy ihx ihy =>
    obtain ⟨xs, hxs, rfl⟩ := ihx
    obtain ⟨ys, hys, rfl⟩ := ihy
    refine ⟨xs ++ ys, ?_, by simp⟩
    intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact hxs z hz
    · exact hys z hz
  | inv x hx ih =>
    obtain ⟨xs, hxs, rfl⟩ := ih
    refine ⟨xs.reverse.map Inv.inv, ?_, ?_⟩
    · intro y hy
      simp only [List.mem_map, List.mem_reverse] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      simpa [or_comm] using hxs z hz
    · simpa only [List.map_reverse] using (List.prod_inv_reverse xs).symm

/-- Finite perfect sections admit a single bound on the number of law values
or inverses needed to reproduce their action on the larger periodic image.
`S` is the set of all values of any chosen family of group words; normality
of its generated subgroup is the standard verbal-subgroup property. -/
theorem bounded_law_cutoff (r : G →* P) (π : P →* Q)
    (S : Set G) [(Subgroup.closure S).Normal] (hr : Function.Surjective r)
    [IsMulCommutative π.ker] (s : A →* P) [Finite A] [Group.IsPerfect A]
    (hcover : ∀ a, ∃ g ∈ Subgroup.closure S, π (r g) = π (s a)) :
    ∃ N : ℕ, ∀ a : A, ∃ xs : List G, xs.length ≤ N ∧
      (∀ x ∈ xs, x ∈ S ∨ x⁻¹ ∈ S) ∧ r xs.prod = s a := by
  let L := (Subgroup.closure S).map r
  have : L.Normal := Subgroup.Normal.map inferInstance r hr
  have hle : s.range ≤ L := perfect_le_of_abelian_kernel π L s (by
    intro a
    obtain ⟨g, hg, he⟩ := hcover a
    exact ⟨r g, ⟨g, hg, rfl⟩, he⟩)
  have hw : ∀ a : A, ∃ xs : List G,
      (∀ x ∈ xs, x ∈ S ∨ x⁻¹ ∈ S) ∧ r xs.prod = s a := by
    intro a
    obtain ⟨g, hg, he⟩ := hle ⟨a, rfl⟩
    obtain ⟨xs, hxs, hprod⟩ := exists_list_of_mem_closure S hg
    exact ⟨xs, hxs, by rw [hprod]; exact he⟩
  classical
  choose xs hxs he using hw
  let := Fintype.ofFinite A
  refine ⟨Finset.univ.sup (fun a : A => (xs a).length), ?_⟩
  intro a
  exact ⟨xs a, Finset.le_sup (f := fun a : A => (xs a).length) (Finset.mem_univ a), hxs a, he a⟩

/-- A common exponent for a law and the coset action can be chosen congruent
 to one modulo a prime provided that prime is coprime to the common exponent. -/
theorem prime_coprime_exponent (p d : ℕ) (hp : p.Prime) (hc : d.Coprime p) :
    ∃ n : ℕ, d ∣ n ∧ n % p = 1 := by
  refine ⟨d ^ p.totient, dvd_pow_self d (Nat.totient_pos.mpr hp.pos).ne', ?_⟩
  exact Nat.pow_totient_mod_eq_one hp.one_lt hc

/-- A prime-order restriction of a global element is unchanged by a power
that is simultaneously a law exponent and a coset-action exponent. The
subgroup need not be normal. -/
theorem finite_index_prime_correction (ρ : G →* Q) (u : G) (H : Subgroup G)
    (hindex : H.index ≠ 0) (p d : ℕ) (hp : p.Prime)
    (hc : (d * H.index.factorial).Coprime p) (hcycle : (ρ u) ^ p = 1) :
    ∃ n : ℕ, d ∣ n ∧ u ^ n ∈ H ∧ ρ (u ^ n) = ρ u := by
  obtain ⟨n, hn, hmod⟩ := prime_coprime_exponent p (d * H.index.factorial) hp hc
  refine ⟨n, dvd_trans (dvd_mul_right d _) hn, ?_, ?_⟩
  · apply H.pow_mem_of_index_ne_zero_of_dvd hindex u
    intro k hk hki
    exact dvd_trans (Nat.dvd_factorial hk hki) (dvd_trans (dvd_mul_left _ _) hn)
  · rw [map_pow]
    have hmod' : n ≡ 1 [MOD p] := by
      change n % p = 1 % p
      rw [hmod, Nat.mod_eq_of_lt hp.one_lt]
    simpa using pow_eq_pow_of_modEq hmod' hcycle

/-- For all primes larger than both the symmetric degree and the subgroup
index, one power has the same prime-cycle restriction, belongs to the
finite-index subgroup, and is divisible by exp(Sym(m)). -/
theorem symmetric_finite_index_prime_correction (ρ : G →* Q) (u : G)
    (H : Subgroup G) (hindex : H.index ≠ 0) (m p : ℕ)
    (hp : p.Prime) (hm : m < p) (hi : H.index < p)
    (hcycle : (ρ u) ^ p = 1) :
    ∃ n : ℕ, Monoid.exponent (Equiv.Perm (Fin m)) ∣ n ∧
      u ^ n ∈ H ∧ ρ (u ^ n) = ρ u := by
  have hc : (m.factorial * H.index.factorial).Coprime p :=
    (hp.coprime_factorial_of_lt hm).symm.mul_left
      (hp.coprime_factorial_of_lt hi).symm
  obtain ⟨n, hn, hH, hρ⟩ := finite_index_prime_correction ρ u H hindex p
    m.factorial hp hc hcycle
  refine ⟨n, ?_, hH, hρ⟩
  have hd : Monoid.exponent (Equiv.Perm (Fin m)) ∣ m.factorial := by
    simpa [Nat.card_eq_fintype_card, Fintype.card_perm] using (Group.exponent_dvd_nat_card (G := Equiv.Perm (Fin m)))
  exact hd.trans hn

/-- The values of a family of free-group words, under arbitrary substitutions. -/
def wordValues {ι : Type*} (W : Set (FreeGroup ι)) : Set G :=
  {g | ∃ w ∈ W, ∃ f : ι → G, FreeGroup.lift f w = g}

/-- A word value remains a value of the same word under conjugation. -/
theorem conjugate_word_value {ι : Type*} (W : Set (FreeGroup ι))
    {x : G} (hx : x ∈ wordValues W) (g : G) : g * x * g⁻¹ ∈ wordValues W := by
  obtain ⟨w, hw, f, rfl⟩ := hx
  refine ⟨w, hw, fun i => g * f i * g⁻¹, ?_⟩
  let h := (MulAut.conj g).toMonoidHom.comp (FreeGroup.lift f)
  have he := FreeGroup.lift_unique h (f := fun i => g * f i * g⁻¹) (by
    intro i
    simp [h, MulAut.conj_apply]) (x := w)
  simpa [h, MulAut.conj_apply] using he.symm

/-- The subgroup generated by word values is normal, as needed by the cutoff. -/
theorem wordValues_normal {ι : Type*} (W : Set (FreeGroup ι)) :
    (Subgroup.closure (wordValues (G := G) W)).Normal := by
  constructor
  intro x hx g
  induction hx using Subgroup.closure_induction with
  | mem x hx => exact Subgroup.subset_closure (conjugate_word_value W hx g)
  | one => simp
  | mul x y hx hy ihx ihy =>
    rw [← conj_mul]
    exact Subgroup.mul_mem _ ihx ihy
  | inv x hx ih =>
    rw [← conj_inv]
    exact Subgroup.inv_mem _ ih

/-- Concrete word version: the bound counts individual values and their inverses. -/
theorem bounded_word_cutoff {ι : Type*} (r : G →* P) (π : P →* Q)
    (W : Set (FreeGroup ι)) (hr : Function.Surjective r)
    [IsMulCommutative π.ker] (s : A →* P) [Finite A] [Group.IsPerfect A]
    (hcover : ∀ a, ∃ g ∈ Subgroup.closure (wordValues (G := G) W),
      π (r g) = π (s a)) :
    ∃ N : ℕ, ∀ a : A, ∃ xs : List G, xs.length ≤ N ∧
      (∀ x ∈ xs, x ∈ wordValues W ∨ x⁻¹ ∈ wordValues W) ∧ r xs.prod = s a := by
  have := wordValues_normal (G := G) W
  exact bounded_law_cutoff r π (wordValues W) hr s hcover

/-- A bounded list of quotient-level law values (or inverses) can be upgraded
to a uniformly bounded list matching the section on the larger image. The
new bound may depend on the finite section and on the chosen witnesses. -/
theorem upgrade_bounded_word_witnesses {ι : Type*} (r : G →* P) (π : P →* Q)
    (W : Set (FreeGroup ι)) (hr : Function.Surjective r)
    [IsMulCommutative π.ker] (s : A →* P) [Finite A] [Group.IsPerfect A]
    (B : ℕ) (hcover : ∀ a : A, ∃ xs : List G, xs.length ≤ B ∧
      (∀ x ∈ xs, x ∈ wordValues W ∨ x⁻¹ ∈ wordValues W) ∧
      π (r xs.prod) = π (s a)) :
    ∃ N : ℕ, ∀ a : A, ∃ xs : List G, xs.length ≤ N ∧
      (∀ x ∈ xs, x ∈ wordValues W ∨ x⁻¹ ∈ wordValues W) ∧ r xs.prod = s a := by
  apply bounded_word_cutoff r π W hr s
  intro a
  obtain ⟨xs, _, hxs, he⟩ := hcover a
  refine ⟨xs.prod, ?_, he⟩
  apply (Subgroup.closure (wordValues W)).list_prod_mem
  intro x hx
  rcases hxs x hx with hx | hx
  · exact Subgroup.subset_closure hx
  · have hi := (Subgroup.closure (wordValues W)).inv_mem (Subgroup.subset_closure hx)
    simpa using hi

/-- The selected power itself is a law on the small symmetric group, in
addition to preserving the subsystem restriction and entering the subgroup. -/
theorem symmetric_law_finite_index_correction (ρ : G →* Q) (u : G)
    (H : Subgroup G) (hindex : H.index ≠ 0) (m p : ℕ)
    (hp : p.Prime) (hm : m < p) (hi : H.index < p)
    (hcycle : (ρ u) ^ p = 1) :
    ∃ n : ℕ, (∀ σ : Equiv.Perm (Fin m), σ ^ n = 1) ∧
      u ^ n ∈ H ∧ ρ (u ^ n) = ρ u := by
  obtain ⟨n, hn, hH, hρ⟩ :=
    symmetric_finite_index_prime_correction ρ u H hindex m p hp hm hi hcycle
  exact ⟨n, Monoid.exponent_dvd_iff_forall_pow_eq_one.mp hn, hH, hρ⟩

/-- At odd prime successor degrees, a single power word separates Sym(m)
from Alt(m+1): the full (m+1)-cycle is even and its order is prime. -/
theorem factorial_law_separates_prime_successor (m : ℕ)
    (hp : (m + 1).Prime) (hodd : m + 1 ≠ 2) :
    (∀ σ : Equiv.Perm (Fin m), σ ^ m.factorial = 1) ∧
    ∃ τ : alternatingGroup (Fin (m + 1)), τ ^ m.factorial ≠ 1 := by
  constructor
  · intro σ
    apply (orderOf_dvd_iff_pow_eq_one).mp
    simpa [Nat.card_eq_fintype_card, Fintype.card_perm] using
      (orderOf_dvd_natCard σ)
  · let σ : Equiv.Perm (Fin (m + 1)) := finRotate (m + 1)
    have hσ : σ ∈ alternatingGroup (Fin (m + 1)) := by
      rw [Equiv.Perm.mem_alternatingGroup]
      simp only [σ, sign_finRotate, Nat.add_sub_cancel]
      have he : Even m := by simpa using hp.even_sub_one hodd
      exact he.neg_one_pow
    let τ : alternatingGroup (Fin (m + 1)) := ⟨σ, hσ⟩
    refine ⟨τ, ?_⟩
    have ho : orderOf σ = m + 1 := by
      rw [(isCycle_finRotate_of_le hp.two_le).orderOf,
        support_finRotate_of_le hp.two_le, Finset.card_univ, Fintype.card_fin]
    intro h
    have hh : σ ^ m.factorial = 1 := congrArg Subtype.val h
    have hd : m + 1 ∣ m.factorial := by
      rw [← ho]
      exact orderOf_dvd_of_pow_eq_one hh
    have := hp.dvd_factorial.mp hd
    omega

end FirstOrderPeriodic
