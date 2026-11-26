/-!
The order-theoretic completion used in Brix--Bruce, Theorem 5.7.

For the subshift lattice, the intended basis consists of finite-type subshifts.
This file isolates the abstract completion from the dynamical proofs of meet
density, finite meet closure, and compactness in the dual order.
-/

namespace Rubin.MeetBasis

universe u v w

structure Infima (α : Type u) [LE α] where
  refl (a : α) : a ≤ a
  trans {a b c : α} : a ≤ b → b ≤ c → a ≤ c
  antisymm {a b : α} : a ≤ b → b ≤ a → a = b
  infimum : (α → Prop) → α
  le_infimum_iff (a : α) (S : α → Prop) :
    a ≤ infimum S ↔ ∀ b, S b → a ≤ b

structure Basis {α : Type u} [LE α] (I : Infima α) where
  member : α → Prop
  finite_infimum_mem (xs : List α) :
    (∀ x, x ∈ xs → member x) → member (I.infimum (fun x => x ∈ xs))
  meet_dense (a : α) : I.infimum (fun b => member b ∧ a ≤ b) = a
  dual_compact (b : α) (hb : member b) (S : α → Prop) :
    (∀ x, S x → member x) → I.infimum S ≤ b →
    ∃ xs : List α, (∀ x, x ∈ xs → S x) ∧ I.infimum (fun x => x ∈ xs) ≤ b

variable {α : Type u} {β : Type v} [LE α] [LE β]
variable {I : Infima α} {J : Infima β}

structure BasisIso (A : Basis I) (B : Basis J) where
  forward : {a // A.member a} → {b // B.member b}
  backward : {b // B.member b} → {a // A.member a}
  left_inv (a) : backward (forward a) = a
  right_inv (b) : forward (backward b) = b
  le_iff {a a'} : (forward a).val ≤ (forward a').val ↔ a.val ≤ a'.val

structure OrderIso (α : Type u) (β : Type v) [LE α] [LE β] where
  forward : α → β
  backward : β → α
  left_inv (a) : backward (forward a) = a
  right_inv (b) : forward (backward b) = b
  le_iff {a a'} : forward a ≤ forward a' ↔ a ≤ a'

variable {A : Basis I} {B : Basis J}

def BasisIso.symm (e : BasisIso A B) : BasisIso B A where
  forward := e.backward
  backward := e.forward
  left_inv := e.right_inv
  right_inv := e.left_inv
  le_iff := by
    intro b b'
    have h := e.le_iff (a := e.backward b) (a' := e.backward b')
    rw [e.right_inv, e.right_inv] at h
    exact h.symm

def BasisIso.extension (e : BasisIso A B) (x : α) : β :=
  J.infimum (fun b => ∃ a : {a // A.member a}, x ≤ a.val ∧ (e.forward a).val = b)

private def Basis.finiteInfimum (A : Basis I) (xs : List {a // A.member a}) :
    {a // A.member a} :=
  ⟨I.infimum (fun a => a ∈ xs.map Subtype.val),
    A.finite_infimum_mem _ (fun _ h => by
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp h
      exact a.property)⟩

private theorem BasisIso.finiteInfimum_val (e : BasisIso A B)
    (xs : List {a // A.member a}) :
    (e.forward (A.finiteInfimum xs)).val =
      J.infimum (fun b => b ∈ xs.map (fun a => (e.forward a).val)) := by
  let a := A.finiteInfimum xs
  let ys := xs.map (fun x => (e.forward x).val)
  let b : {b // B.member b} := ⟨J.infimum (fun y => y ∈ ys),
    B.finite_infimum_mem ys (fun _ h => by
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp h
      exact (e.forward x).property)⟩
  change (e.forward a).val = b.val
  apply J.antisymm
  · apply (J.le_infimum_iff _ _).2
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    apply e.le_iff.2
    exact (I.le_infimum_iff _ _).1 (I.refl _) x.val (List.mem_map_of_mem hx)
  · rw [← e.right_inv b]
    apply e.le_iff.2
    apply (I.le_infimum_iff _ _).2
    intro z hz
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
    apply e.le_iff.1
    rw [e.right_inv]
    exact (J.le_infimum_iff _ _).1 (J.refl _) _ (List.mem_map_of_mem hx)

private theorem BasisIso.liftList (e : BasisIso A B) (x : α) (ys : List β)
    (hys : ∀ y, y ∈ ys → ∃ a : {a // A.member a}, x ≤ a.val ∧ (e.forward a).val = y) :
    ∃ xs : List {a // A.member a}, (∀ a, a ∈ xs → x ≤ a.val) ∧
      xs.map (fun a => (e.forward a).val) = ys := by
  induction ys with
  | nil =>
    exact ⟨[], (by simp), rfl⟩
  | cons y ys ih =>
    obtain ⟨a, hxa, hya⟩ := hys y List.mem_cons_self
    obtain ⟨xs, hxs, heq⟩ := ih (fun b hb => hys b (List.mem_cons_of_mem y hb))
    refine ⟨a :: xs, ?_, ?_⟩
    · intro b hb
      rcases List.mem_cons.mp hb with h | h
      · rw [h]
        exact hxa
      · exact hxs b h
    · rw [List.map_cons, hya, heq]

theorem BasisIso.extension_le_image_iff (e : BasisIso A B) (x : α)
    (a : {a // A.member a}) : e.extension x ≤ (e.forward a).val ↔ x ≤ a.val := by
  constructor
  · intro h
    obtain ⟨ys, hys, hle⟩ := B.dual_compact _ (e.forward a).property
      (fun b => ∃ c : {c // A.member c}, x ≤ c.val ∧ (e.forward c).val = b)
      (fun _ hb => by
        obtain ⟨c, _, rfl⟩ := hb
        exact (e.forward c).property) h
    obtain ⟨xs, hxs, rfl⟩ := e.liftList x ys hys
    have hx : x ≤ (A.finiteInfimum xs).val := (I.le_infimum_iff _ _).2 (fun _ hz => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hz
      exact hxs c hc)
    rw [← e.finiteInfimum_val xs] at hle
    exact I.trans hx (e.le_iff.1 hle)
  · intro h
    exact (J.le_infimum_iff _ _).1 (J.refl _) _ ⟨a, h, rfl⟩

theorem BasisIso.extension_agrees (e : BasisIso A B) (a : {a // A.member a}) :
    e.extension a.val = (e.forward a).val := by
  apply J.antisymm
  · exact (e.extension_le_image_iff _ _).2 (I.refl _)
  · apply (J.le_infimum_iff _ _).2
    intro _ h
    obtain ⟨b, hab, rfl⟩ := h
    exact e.le_iff.2 hab

theorem BasisIso.extension_left_inv (e : BasisIso A B) (x : α) :
    e.symm.extension (e.extension x) = x := by
  have h :
      (fun a => ∃ b : {b // B.member b}, e.extension x ≤ b.val ∧ (e.backward b).val = a) =
        (fun a => A.member a ∧ x ≤ a) := by
    funext a
    apply propext
    constructor
    · rintro ⟨b, hb, rfl⟩
      refine ⟨(e.backward b).property, (e.extension_le_image_iff x (e.backward b)).1 ?_⟩
      simpa only [e.right_inv] using hb
    · rintro ⟨ha, hx⟩
      refine ⟨e.forward ⟨a, ha⟩, (e.extension_le_image_iff x ⟨a, ha⟩).2 hx, ?_⟩
      rw [e.left_inv]
  change I.infimum (fun a =>
    ∃ b : {b // B.member b}, e.extension x ≤ b.val ∧ (e.backward b).val = a) = x
  rw [h]
  exact A.meet_dense x

theorem BasisIso.extension_le_iff (e : BasisIso A B) {x x' : α} :
    e.extension x ≤ e.extension x' ↔ x ≤ x' := by
  constructor
  · intro h
    rw [← A.meet_dense x']
    apply (I.le_infimum_iff _ _).2
    rintro a ⟨ha, hx'⟩
    exact (e.extension_le_image_iff x ⟨a, ha⟩).1
      (J.trans h ((e.extension_le_image_iff x' ⟨a, ha⟩).2 hx'))
  · intro h
    apply (J.le_infimum_iff _ _).2
    rintro b ⟨a, ha, rfl⟩
    exact (e.extension_le_image_iff x a).2 (I.trans h ha)

/-- An isomorphism of meet bases with the stated dual compactness extends to the
ambient lattices. Its forward direction agrees with the original isomorphism on
the basis by `BasisIso.extension_agrees`. -/
def BasisIso.toOrderIso (e : BasisIso A B) : OrderIso α β where
  forward := e.extension
  backward := e.symm.extension
  left_inv := e.extension_left_inv
  right_inv b := e.symm.extension_left_inv b
  le_iff := e.extension_le_iff

theorem Basis.eq_of_same_upper_bounds (A : Basis I) {x x' : α}
    (h : ∀ a : {a // A.member a}, x ≤ a.val ↔ x' ≤ a.val) : x = x' := by
  have hcuts : (fun a => A.member a ∧ x ≤ a) = (fun a => A.member a ∧ x' ≤ a) := by
    funext a
    apply propext
    constructor
    · rintro ⟨ha, hx⟩
      exact ⟨ha, (h ⟨a, ha⟩).1 hx⟩
    · rintro ⟨ha, hx'⟩
      exact ⟨ha, (h ⟨a, ha⟩).2 hx'⟩
  calc
    x = I.infimum (fun a => A.member a ∧ x ≤ a) := (A.meet_dense x).symm
    _ = I.infimum (fun a => A.member a ∧ x' ≤ a) := congrArg I.infimum hcuts
    _ = x' := A.meet_dense x'

/-- Uniqueness among order isomorphisms that agree with the given basis map. -/
theorem BasisIso.extension_unique (e : BasisIso A B) (f : OrderIso α β)
    (hf : ∀ a : {a // A.member a}, f.forward a.val = (e.forward a).val) (x : α) :
    e.extension x = f.forward x := by
  apply B.eq_of_same_upper_bounds
  intro b
  let a := e.backward b
  have hb : (e.forward a).val = b.val := congrArg Subtype.val (e.right_inv b)
  rw [← hb, e.extension_le_image_iff, ← hf a, f.le_iff]

def Infima.top (I : Infima α) : α := I.infimum (fun _ => False)

theorem Infima.le_top (I : Infima α) (a : α) : a ≤ I.top :=
  (I.le_infimum_iff _ _).2 (fun _ h => h.elim)

def Infima.meet (I : Infima α) (a b : α) : α :=
  I.infimum (fun c => c = a ∨ c = b)

theorem Infima.le_meet_iff (I : Infima α) {a b c : α} :
    c ≤ I.meet a b ↔ c ≤ a ∧ c ≤ b := by
  rw [Infima.meet, I.le_infimum_iff]
  constructor
  · intro h
    exact ⟨h a (Or.inl rfl), h b (Or.inr rfl)⟩
  · intro h d hd
    rcases hd with rfl | rfl
    · exact h.1
    · exact h.2

/-- The upper element and pairwise meets of a family of proper elements
present the entire meet basis. In the shift application the proper elements
are mixing sub-SFTs, and the two systems use the same index type via the
already reconstructed correspondence on these sub-SFTs. -/
structure PairPresentation (A : Basis I) (W : Type w) where
  proper : W → α
  proper_ne_top (a) : proper a ≠ I.top
  top_mem : A.member I.top
  pair_mem (a b) : A.member (I.meet (proper a) (proper b))
  covers (x : {a // A.member a}) :
    x.val = I.top ∨ ∃ a b, x.val = I.meet (proper a) (proper b)

variable {W : Type w}

def PairPresentation.evaluate (P : PairPresentation A W) :
    Option (W × W) → {a // A.member a}
  | none => ⟨I.top, P.top_mem⟩
  | some (a, b) => ⟨I.meet (P.proper a) (P.proper b), P.pair_mem a b⟩

private theorem PairPresentation.surjective (P : PairPresentation A W)
    (x : {a // A.member a}) : ∃ p, P.evaluate p = x := by
  rcases P.covers x with h | ⟨a, b, h⟩
  · exact ⟨none, Subtype.ext h.symm⟩
  · exact ⟨some (a, b), Subtype.ext h.symm⟩

private noncomputable def PairPresentation.represent (P : PairPresentation A W)
    (x : {a // A.member a}) : Option (W × W) := Classical.choose (P.surjective x)

private theorem PairPresentation.evaluate_represent (P : PairPresentation A W)
    (x : {a // A.member a}) : P.evaluate (P.represent x) = x :=
  Classical.choose_spec (P.surjective x)

private theorem PairPresentation.top_not_le_pair (P : PairPresentation A W) (a b : W) :
    ¬ I.top ≤ I.meet (P.proper a) (P.proper b) := by
  intro h
  exact P.proper_ne_top a (I.antisymm (I.le_top _) (I.le_meet_iff.1 h).1)

section PairDescent

variable (P : PairPresentation A W) (Q : PairPresentation B W)
variable (test : ∀ a b c,
  I.meet (P.proper a) (P.proper b) ≤ P.proper c ↔
    J.meet (Q.proper a) (Q.proper b) ≤ Q.proper c)

include test

theorem PairPresentation.evaluate_le_iff (p q : Option (W × W)) :
    (P.evaluate p).val ≤ (P.evaluate q).val ↔ (Q.evaluate p).val ≤ (Q.evaluate q).val := by
  cases q with
  | none =>
    exact ⟨fun _ => J.le_top _, fun _ => I.le_top _⟩
  | some q =>
    obtain ⟨c, d⟩ := q
    cases p with
    | none =>
      exact ⟨fun h => (P.top_not_le_pair c d h).elim,
        fun h => (Q.top_not_le_pair c d h).elim⟩
    | some p =>
      obtain ⟨a, b⟩ := p
      change I.meet (P.proper a) (P.proper b) ≤ I.meet (P.proper c) (P.proper d) ↔
        J.meet (Q.proper a) (Q.proper b) ≤ J.meet (Q.proper c) (Q.proper d)
      rw [I.le_meet_iff, J.le_meet_iff]
      exact and_congr (test a b c) (test a b d)

theorem PairPresentation.evaluate_eq_iff (p q : Option (W × W)) :
    P.evaluate p = P.evaluate q ↔ Q.evaluate p = Q.evaluate q := by
  constructor
  · intro h
    apply Subtype.ext
    exact J.antisymm ((P.evaluate_le_iff Q test p q).1 (h ▸ I.refl _))
      ((P.evaluate_le_iff Q test q p).1 (h ▸ I.refl _))
  · intro h
    apply Subtype.ext
    exact I.antisymm ((P.evaluate_le_iff Q test p q).2 (h ▸ J.refl _))
      ((P.evaluate_le_iff Q test q p).2 (h ▸ J.refl _))

/-- A transported triple-inclusion test determines the order isomorphism on
all finite-type elements presented as pairs, with top handled separately. -/
noncomputable def PairPresentation.toBasisIso : BasisIso A B where
  forward x := Q.evaluate (P.represent x)
  backward y := P.evaluate (Q.represent y)
  left_inv x := by
    rw [(P.evaluate_eq_iff Q test _ _).2 (Q.evaluate_represent _), P.evaluate_represent]
  right_inv y := by
    rw [(P.evaluate_eq_iff Q test _ _).1 (P.evaluate_represent _), Q.evaluate_represent]
  le_iff {x x'} := by
    rw [← P.evaluate_le_iff Q test, P.evaluate_represent, P.evaluate_represent]

theorem PairPresentation.toBasisIso_evaluate (p : Option (W × W)) :
    (P.toBasisIso Q test).forward (P.evaluate p) = Q.evaluate p :=
  (P.evaluate_eq_iff Q test _ _).1 (P.evaluate_represent _)

/-- Reconstruction of the full lattice from the triple-inclusion test. -/
noncomputable def PairPresentation.toOrderIso : OrderIso α β :=
  (P.toBasisIso Q test).toOrderIso

theorem PairPresentation.toOrderIso_evaluate (p : Option (W × W)) :
    (P.toOrderIso Q test).forward (P.evaluate p).val = (Q.evaluate p).val := by
  calc
    (P.toOrderIso Q test).forward (P.evaluate p).val =
        ((P.toBasisIso Q test).forward (P.evaluate p)).val :=
      (P.toBasisIso Q test).extension_agrees _
    _ = (Q.evaluate p).val := congrArg Subtype.val (P.toBasisIso_evaluate Q test p)

end PairDescent

end Rubin.MeetBasis
