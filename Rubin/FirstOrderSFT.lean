import Mathlib

/-!
# A pure-group first-order separator

The construction is uniform in a finite group `F`, a subgroup `A`, a marked
nonidentity element `c`, a word and a product bound.  Instantiating `F` with
`Equiv.Perm (Fin m)` and `A` with its alternating subgroup gives the requested
finite table on `A` only. The larger `F` supplies the pigeonhole bound and the
target of the projection, not table variables. No geometric SFT assertion is built into the syntax.
-/

namespace Rubin.FirstOrderSFT

open FirstOrder FirstOrder.Language

/-- The usual one-sorted group language. -/
inductive GroupFunction : ℕ → Type
  | one : GroupFunction 0
  | inv : GroupFunction 1
  | mul : GroupFunction 2

abbrev groupLanguage : Language where
  Functions := GroupFunction
  Relations := fun _ => Empty

abbrev Tm (α : Type) := groupLanguage.Term α
abbrev Fm (α : Type) := groupLanguage.Formula α

def oneT {α : Type} : Tm α := Constants.term GroupFunction.one
def invT {α : Type} (t : Tm α) : Tm α := Functions.apply₁ GroupFunction.inv t
def mulT {α : Type} (s t : Tm α) : Tm α := Functions.apply₂ GroupFunction.mul s t

def commT {α : Type} (s t : Tm α) : Tm α :=
  mulT (mulT (mulT s t) (invT s)) (invT t)

/-- The group interpretation, deliberately not installed as a global instance. -/
@[instance_reducible]
def groupStructure (G : Type) [Group G] : groupLanguage.Structure G where
  RelMap := fun r => nomatch r
  funMap := fun {n} f => match n, f with
    | _, .one => fun _ => 1
    | _, .inv => fun x => (x 0)⁻¹
    | _, .mul => fun x => x 0 * x 1

section Syntax
variable (F : Type) [Group F] [Fintype F] (A : Subgroup F)
variable (E q : ℕ)

/-- A word is a term in the pure group language; no laws are assumed in the syntax. -/
abbrev Word := Tm (Fin q)

/-- The alleged bad-system variables: `v,a,r,t`, conjugating elements for the
single and double R-tests, and arguments of each of the E word factors. -/
abbrev CertIndex := Fin (Fintype.card F + 1) × (Fin 2 ⊕ (Fin 2 × A))
abbrev BadVar := (Fin (Fintype.card F + 1) × Fin 4) ⊕
  (Fin (Fintype.card F + 1) × Fin 2 × A) ⊕ (CertIndex F A × Fin E × Fin q)

variable {F A E q}

/-- A product of exactly E word values (padding is available if the word admits
an identity value). The factors may be inverse words by choosing the word accordingly. -/
def productTerm {α : Type} (w : Word q) (args : Fin E → Fin q → Tm α) : Tm α :=
  (List.ofFn fun k => w.subst (args k)).foldr mulT oneT

/-- Multiplication-table embedding of `A`, including distinctness of all entries. -/
noncomputable def tableFormula : Fm A := by
  classical
  exact (Formula.iInf fun p : A × A =>
    (mulT (Term.var p.1) (Term.var p.2)).equal (Term.var (p.1 * p.2))) ⊓
  (Formula.iInf fun p : {p : A × A // p.1 ≠ p.2} =>
    (Term.var p.1.1 : Tm A).equal (Term.var p.1.2) |>.not)

/-- Finite conjunction encoding the whole bad system, after all witnesses and
word arguments have been made variables. The table variables are the left block. -/
noncomputable def badFormula (w : Word q) (c : A) : Fm (A ⊕ BadVar F A E q) := by
  classical
  let x : A → Tm (A ⊕ BadVar F A E q) := fun g => Term.var (.inl g)
  let y : BadVar F A E q → Tm (A ⊕ BadVar F A E q) := fun v => Term.var (.inr v)
  let v : Fin (Fintype.card F + 1) → Fin 4 → Tm (A ⊕ BadVar F A E q) :=
    fun i j => y (.inl (i, j))
  let h : Fin (Fintype.card F + 1) → Fin 2 → A → Tm (A ⊕ BadVar F A E q) :=
    fun i j a => y (.inr (.inl (i, j, a)))
  let prod : CertIndex F A → Tm (A ⊕ BadVar F A E q) := fun k =>
    productTerm w (fun e z => y (.inr (.inr (k, e, z))))
  let first : Fin (Fintype.card F + 1) := ⟨0, Nat.zero_lt_succ _⟩
  exact (Formula.iInf fun a : A =>
      (mulT (x a) (invT (h first 0 a))).equal (prod (first, .inr (0, a)))) ⊓
    (Formula.iInf fun a : A => Formula.iInf fun ij :
        {p : Fin (Fintype.card F + 1) × Fin (Fintype.card F + 1) // p.1 < p.2} =>
      (commT (mulT (mulT (mulT (invT (h first 0 a)) (v ij.1.1 1))
        (h first 0 a)) (invT (v ij.1.1 1))) (v ij.1.2 1)).equal oneT) ⊓
    (Formula.iInf fun i : Fin (Fintype.card F + 1) =>
      (mulT (v i 0) (v i 1)).equal (x c) ⊓
      (Formula.iInf fun j : Fin 2 =>
        (mulT (v i 0) (invT (v i (if j = 0 then 2 else 3)))).equal
          (prod (i, .inl j))) ⊓
      (Formula.iInf fun a : A =>
        (mulT (x a) (invT (h i 1 a))).equal (prod (i, .inr (1, a)))) ⊓
      (Formula.iInf fun a : A =>
        (commT (mulT (mulT (mulT (invT (h i 1 a)) (v i 2)) (h i 1 a))
          (invT (v i 2))) (v i 3)).equal oneT))

/-- The existential table followed by universal bad-system candidates.
The matrix is quantifier-free: all finite conjunctions are expanded by Mathlib. -/
noncomputable def separator (w : Word q) (c : A) : groupLanguage.Sentence :=
  Formula.iExs A <| (tableFormula (A := A)).relabel Sum.inr ⊓
    Formula.iAlls (BadVar F A E q) ((badFormula (A := A) (E := E) w c).relabel
      (Sum.map Sum.inr id)).not

end Syntax

section Semantics
variable {G : Type} [Group G]
local instance : groupLanguage.Structure G := groupStructure G

@[simp] theorem realize_oneT {α : Type} (v : α → G) :
    (oneT : Tm α).realize v = 1 := by
  rfl

@[simp] theorem realize_invT {α : Type} (v : α → G) (t : Tm α) :
    (invT t).realize v = (t.realize v)⁻¹ := by
  change (Functions.apply₁ GroupFunction.inv t).realize v = _
  rw [Term.realize_functions_apply₁]
  rfl

@[simp] theorem realize_mulT {α : Type} (v : α → G) (s t : Tm α) :
    (mulT s t).realize v = s.realize v * t.realize v := by
  change (Functions.apply₂ GroupFunction.mul s t).realize v = _
  rw [Term.realize_functions_apply₂]
  rfl

@[simp] theorem realize_commT {α : Type} (v : α → G) (s t : Tm α) :
    (commT s t).realize v = s.realize v * t.realize v * (s.realize v)⁻¹ * (t.realize v)⁻¹ := by
  simp [commT]

/-- Evaluation of a word and of a fixed-length product of its values. -/
def wordValue {q : ℕ} (w : Word q) (a : Fin q → G) : G := w.realize a

def lawProduct {q E : ℕ} (w : Word q) (a : Fin E → Fin q → G) : G :=
  (List.ofFn fun k => wordValue w (a k)).foldr (· * ·) 1

@[simp] theorem realize_productTerm {α : Type} {q E : ℕ} (w : Word q)
    (args : Fin E → Fin q → Tm α) (v : α → G) :
    (productTerm w args).realize v = lawProduct w (fun k z => (args k z).realize v) := by
  have fold_eval (l : List (Tm α)) :
      (l.foldr mulT oneT).realize v = (l.map (Term.realize v)).foldr (· * ·) 1 := by
    induction l with
    | nil => simp
    | cons a l ih => simp [ih]
  simp only [productTerm, lawProduct, wordValue, fold_eval, List.map_ofFn,
    Term.realize_subst, Function.comp_def]

/-- The bounded law-product predicate. -/
def LawBound {q E : ℕ} (w : Word q) (g : G) : Prop :=
  ∃ a : Fin E → Fin q → G, lawProduct w a = g

variable {F : Type} [Group F] [Fintype F] {A : Subgroup F} {E q : ℕ}

/-- Realization-level bad system, including its explicit law-word arguments. -/
def BadSystem (w : Word q) (c : A) (x : A → G) (z : BadVar F A E q → G) : Prop :=
  let v := fun i j => z (.inl (i, j))
  let h := fun i j a => z (.inr (.inl (i, j, a)))
  let p := fun k : CertIndex F A => lawProduct w (fun e t => z (.inr (.inr (k, e, t))))
  let first : Fin (Fintype.card F + 1) := ⟨0, Nat.zero_lt_succ _⟩
  (∀ a : A, x a * (h first 0 a)⁻¹ = p (first, .inr (0, a))) ∧
  (∀ a : A, ∀ ij : {p : Fin (Fintype.card F + 1) × Fin (Fintype.card F + 1) // p.1 < p.2},
    let d := (h first 0 a)⁻¹ * v ij.1.1 1 * h first 0 a * (v ij.1.1 1)⁻¹
    d * v ij.1.2 1 * d⁻¹ * (v ij.1.2 1)⁻¹ = 1) ∧
  (∀ i : Fin (Fintype.card F + 1),
    v i 0 * v i 1 = x c ∧
    (∀ j : Fin 2, v i 0 * (v i (if j = 0 then 2 else 3))⁻¹ = p (i, .inl j)) ∧
    (∀ a : A, x a * (h i 1 a)⁻¹ = p (i, .inr (1, a))) ∧
    (∀ a : A, let d := (h i 1 a)⁻¹ * v i 2 * h i 1 a * (v i 2)⁻¹
      d * v i 3 * d⁻¹ * (v i 3)⁻¹ = 1))

/-- The finite multiplication table really says injective and multiplicative. -/
theorem realize_tableFormula (x : A → G) :
    (tableFormula (A := A)).Realize x ↔
      (∀ a b, x a * x b = x (a * b)) ∧ Function.Injective x := by
  classical
  simp only [tableFormula, Formula.realize_inf, Formula.realize_iInf,
    Formula.realize_not, Formula.realize_equal, realize_mulT, Term.realize_var]
  constructor
  · rintro ⟨h, hinj⟩
    refine ⟨fun a b => h (a, b), ?_⟩
    intro a b hab
    by_contra hn
    exact hinj ⟨(a,b), hn⟩ hab
  · rintro ⟨h, hinj⟩
    exact ⟨fun p => h p.1 p.2, fun p eq => p.2 (hinj eq)⟩

/-- The syntax of the bad system is exactly its intended group-theoretic interpretation. -/
theorem realize_badFormula (w : Word q) (c : A) (x : A → G)
    (z : BadVar F A E q → G) :
    (badFormula (A := A) (E := E) w c).Realize (Sum.elim x z) ↔ BadSystem w c x z := by
  classical
  simp only [badFormula, BadSystem, Formula.realize_iInf, Formula.realize_inf,
    Formula.realize_equal, realize_commT, realize_mulT, realize_invT, realize_oneT,
    realize_productTerm, Term.realize_var, Sum.elim_inl, Sum.elim_inr]
  simp only [and_assoc]

/-- The sentence says that a table copy exists for which the bad system has no solution. -/
theorem realize_separator (w : Word q) (c : A) :
    (separator (A := A) (E := E) w c).Realize G ↔
      ∃ x : A → G, (∀ a b, x a * x b = x (a * b)) ∧ Function.Injective x ∧
        ∀ z : BadVar F A E q → G, ¬ BadSystem w c x z := by
  classical
  simp only [separator, Sentence.Realize, Formula.realize_iExs,
    Formula.realize_inf, Formula.realize_iAlls, Formula.realize_not,
    Formula.realize_relabel, Function.comp_def, Sum.elim_inr, realize_tableFormula]
  have env_eq (x : A → G) (z : BadVar F A E q → G) :
      (fun t => Sum.elim (Sum.elim (default : Empty → G) x) z (Sum.map Sum.inr id t)) = Sum.elim x z := by
    funext t
    cases t <;> rfl
  simp only [env_eq, realize_badFormula, and_assoc]

/-- Pigeonhole provides two *ordered* indices carrying the same value. -/
theorem duplicate {H : Type} [Fintype H] (f : Fin (Fintype.card H + 1) → H) :
    ∃ i j, i < j ∧ f i = f j := by
  have hn : ¬ Function.Injective f := Fintype.not_injective_of_card_lt f (by simp)
  classical
  simp only [Function.Injective, not_forall] at hn
  obtain ⟨i, j, heq, hij⟩ := hn
  rcases lt_or_gt_of_ne hij with h | h
  · exact ⟨i, j, h, heq⟩
  · exact ⟨j, i, h, heq.symm⟩

/-- The finite-group input needed for the diagonal of R.  For alternating
subgroups this is a separate finite group-theoretic obligation. -/
def DiagonalRigid (F : Type) [Group F] (A : Subgroup F) : Prop :=
  ∀ d : F, (∀ a : A,
    let u := a.1⁻¹ * d * a.1 * d⁻¹
    u * d * u⁻¹ * d⁻¹ = 1) → d = 1

omit [Fintype F] in
/-- A diagonal R-test makes `d` commute with every A-conjugate of `d`.
This is the exact finite-group fact behind the rigidity hypothesis. -/
theorem diagonal_centralizes_conjugates (d : F)
    (hd : ∀ a : A, let u := a.1⁻¹ * d * a.1 * d⁻¹
      u * d * u⁻¹ * d⁻¹ = 1) :
    ∀ a : A, Commute (a.1⁻¹ * d * a.1) d := by
  intro a
  have hcomm : Commute (a.1⁻¹ * d * a.1 * d⁻¹) d := by
    apply commutatorElement_eq_one_iff_commute.mp
    simpa only [commutatorElement_def] using hd a
  have := (hcomm.symm.mul_right (Commute.refl d)).symm
  simpa only [mul_assoc, inv_mul_cancel, mul_one] using this

omit [Fintype F] in
/-- Isolated finite-group criterion: it suffices to know that only the
identity centralizes all its A-conjugates. For `A = Alt(m)` this criterion is
the remaining simplicity/trivial-centralizer input. -/
theorem diagonalRigid_of_conjugate_centralizer
    (h : ∀ d : F, (∀ a : A, Commute (a.1⁻¹ * d * a.1) d) → d = 1) :
    DiagonalRigid F A := by
  intro d hd
  exact h d (diagonal_centralizes_conjugates d hd)

omit [Fintype F] in
/-- A word law on the finite group automatically kills its values after any
homomorphism into that group. -/
theorem map_wordValue (π : G →* F) (w : Word q) (a : Fin q → G) :
    π (wordValue w a) = @wordValue F _ _ w (π ∘ a) := by
  change π (w.realize a) = w.realize (π ∘ a)
  induction w with
  | var x => rfl
  | @func n f ts ih =>
    cases f with
    | one =>
      change π 1 = 1
      exact map_one π
    | inv =>
      change π ((ts 0).realize a)⁻¹ = ((ts 0).realize (π ∘ a))⁻¹
      rw [map_inv, ih]
    | mul =>
      change π ((ts 0).realize a * (ts 1).realize a) =
        (ts 0).realize (π ∘ a) * (ts 1).realize (π ∘ a)
      rw [map_mul, ih, ih]

omit [Fintype F] in
/-- A projection kills all word products whenever it kills each word value. -/
theorem projection_kills_product (π : G →* F) (w : Word q)
    (hw : ∀ a : Fin q → G, π (wordValue w a) = 1)
    (a : Fin E → Fin q → G) : π (lawProduct w a) = 1 := by
  unfold lawProduct
  have aux (l : List G) (hl : ∀ x ∈ l, π x = 1) : π (l.foldr (· * ·) 1) = 1 := by
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldr_cons, map_mul]
      rw [hl x (by simp), ih (by intro y hy; exact hl y (by simp [hy]))]
      simp
  apply aux
  intro y hy
  simp only [List.mem_ofFn] at hy
  obtain ⟨i, rfl⟩ := hy
  exact hw _

/-- The bad system cannot project to the table in a rigid finite group when
the word is a law there. The law is stated on projected word values so this
also applies to arbitrary homomorphisms, not just surjections. -/
theorem projection_obstruction (w : Word q) (c : A) (hc : c ≠ 1)
    (rigid : DiagonalRigid F A) (π : G →* F) (x : A → G)
    (hx : ∀ a : A, π (x a) = a.1)
    (hw : ∀ a : Fin q → G, π (wordValue w a) = 1)
    (z : BadVar F A E q → G) : ¬ BadSystem w c x z := by
  intro bad
  let v := fun i j => z (.inl (i, j))
  let h := fun i j a => z (.inr (.inl (i, j, a)))
  let p := fun k : CertIndex F A => lawProduct w (fun e t => z (.inr (.inr (k, e, t))))
  let first : Fin (Fintype.card F + 1) := ⟨0, Nat.zero_lt_succ _⟩
  change (∀ a : A, x a * (h first 0 a)⁻¹ = p (first, .inr (0, a))) ∧
    (∀ a : A, ∀ ij : {p : Fin (Fintype.card F + 1) × Fin (Fintype.card F + 1) // p.1 < p.2},
      let d := (h first 0 a)⁻¹ * v ij.1.1 1 * h first 0 a * (v ij.1.1 1)⁻¹
      d * v ij.1.2 1 * d⁻¹ * (v ij.1.2 1)⁻¹ = 1) ∧
    (∀ i, v i 0 * v i 1 = x c ∧
      (∀ j : Fin 2, v i 0 * (v i (if j = 0 then 2 else 3))⁻¹ = p (i, .inl j)) ∧
      (∀ a : A, x a * (h i 1 a)⁻¹ = p (i, .inr (1, a))) ∧
      (∀ a : A, let d := (h i 1 a)⁻¹ * v i 2 * h i 1 a * (v i 2)⁻¹
        d * v i 3 * d⁻¹ * (v i 3)⁻¹ = 1)) at bad
  have pk : ∀ k, π (p k) = 1 := fun k => projection_kills_product π w hw _
  have halpha (a : A) : π (h first 0 a) = a.1 := by
    have h' := congrArg π (bad.1 a)
    simp only [map_mul, map_inv, hx, pk] at h'
    exact (mul_inv_eq_one.mp h').symm
  obtain ⟨i, j, hij, heq⟩ := duplicate (fun i => π (v i 1))
  have di : π (v i 1) = 1 := by
    apply rigid
    intro a
    have h' := congrArg π (bad.2.1 a ⟨(i,j), hij⟩)
    simpa only [map_mul, map_inv, map_one, halpha, ← heq] using h'
  have hv2 (k : Fin 2) : π (v i 0) = π (v i (if k = 0 then 2 else 3)) := by
    have h' := congrArg π ((bad.2.2 i).2.1 k)
    simp only [map_mul, map_inv, pk] at h'
    exact mul_inv_eq_one.mp h'
  have hpair (g : A) : π (h i 1 g) = g.1 := by
    have h' := congrArg π ((bad.2.2 i).2.2.1 g)
    simp only [map_mul, map_inv, hx, pk] at h'
    exact (mul_inv_eq_one.mp h').symm
  have hv : π (v i 0) = 1 := by
    apply rigid
    intro g
    have h' := congrArg π ((bad.2.2 i).2.2.2 g)
    have hr : π (v i 2) = π (v i 0) := by simpa using (hv2 0).symm
    have ht : π (v i 3) = π (v i 0) := by simpa using (hv2 1).symm
    simpa only [map_mul, map_inv, map_one, hpair, hr, ht] using h'
  have hc' := congrArg π (bad.2.2 i).1
  simp only [map_mul, hx, hv, di, one_mul] at hc'
  exact hc (Subtype.ext hc'.symm)

/-- The semantic R-test. The witnesses are uniform over the finite tuple. -/
def RTest (w : Word q) (x : A → G) {ι : Type} [LinearOrder ι]
    (b : ι → G) : Prop :=
  ∀ a : A, ∃ h : G, LawBound (E := E) w (x a * h⁻¹) ∧
    ∀ i j, i < j →
      let d := h⁻¹ * b i * h * (b i)⁻¹
      d * b j * d⁻¹ * (b j)⁻¹ = 1

/-- Assemble the finite bad system from the R-tests and bounded-product
estimates. This is the algebraic endpoint of a dynamical construction. -/
theorem assemble_badSystem (w : Word q) (c : A) (x : A → G)
    (a v r t : Fin (Fintype.card F + 1) → G)
    (hall : RTest (A := A) (E := E) w x a)
    (heq : ∀ i, v i * a i = x c)
    (hvr : ∀ i, LawBound (E := E) w (v i * (r i)⁻¹))
    (hvt : ∀ i, LawBound (E := E) w (v i * (t i)⁻¹))
    (hrt : ∀ i, RTest (A := A) (E := E) w x (![r i, t i])) :
    ∃ z : BadVar F A E q → G, BadSystem w c x z := by
  classical
  let first : Fin (Fintype.card F + 1) := ⟨0, Nat.zero_lt_succ _⟩
  let hh : Fin (Fintype.card F + 1) → Fin 2 → A → G := fun i j g =>
    if j = 0 then Classical.choose (hall g) else Classical.choose (hrt i g)
  have h0 (g : A) : LawBound (E := E) w (x g * (hh first 0 g)⁻¹) ∧
      ∀ i j, i < j →
        let d := (hh first 0 g)⁻¹ * a i * hh first 0 g * (a i)⁻¹
        d * a j * d⁻¹ * (a j)⁻¹ = 1 := by
    simpa [hh] using Classical.choose_spec (hall g)
  have h1 (i) (g : A) : LawBound (E := E) w (x g * (hh i 1 g)⁻¹) ∧
      ∀ k l, k < l →
        let d := (hh i 1 g)⁻¹ * (![r i, t i] : Fin 2 → G) k * hh i 1 g *
          ((![r i, t i] : Fin 2 → G) k)⁻¹
        d * (![r i, t i] : Fin 2 → G) l * d⁻¹ * ((![r i, t i] : Fin 2 → G) l)⁻¹ = 1 := by
    simpa [hh] using Classical.choose_spec (hrt i g)
  let vv : Fin (Fintype.card F + 1) → Fin 4 → G := fun i j =>
    if j = 0 then v i else if j = 1 then a i else if j = 2 then r i else t i
  have bounds (k : CertIndex F A) : LawBound (E := E) w
      (match k.2 with
      | .inl j => vv k.1 0 * (vv k.1 (if j = 0 then 2 else 3))⁻¹
      | .inr (j,g) => x g * (hh k.1 j g)⁻¹) := by
    rcases k with ⟨i, j | ⟨j,g⟩⟩
    · fin_cases j <;> simp [vv, hvr i, hvt i]
    · fin_cases j
      · simpa [hh] using (Classical.choose_spec (hall g)).1
      · exact (h1 i g).1
  let args : CertIndex F A → Fin E → Fin q → G := fun k => Classical.choose (bounds k)
  have args_spec (k : CertIndex F A) := Classical.choose_spec (bounds k)
  let z : BadVar F A E q → G := Sum.elim (fun ij => vv ij.1 ij.2)
    (Sum.elim (fun ijg => hh ijg.1 ijg.2.1 ijg.2.2)
      (fun keg => args keg.1 keg.2.1 keg.2.2))
  refine ⟨z, ?_⟩
  dsimp only [BadSystem, z, Sum.elim_inl, Sum.elim_inr]
  refine ⟨?_, ?_, ?_⟩
  · intro g
    exact (args_spec (first, .inr (0,g))).symm
  · intro g ij
    simpa [vv, first] using (h0 g).2 ij.1.1 ij.1.2 ij.2
  · intro i
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [vv] using heq i
    · intro j
      exact (args_spec (i, .inl j)).symm
    · intro g
      exact (args_spec (i, .inr (1,g))).symm
    · intro g
      have h := (h1 i g).2 0 1 (by decide)
      simpa [vv] using h

/-- A section of the inclusion `A → F` along the projection suffices; no
section of all of `F` is required. -/
theorem separator_of_projection (w : Word q) (c : A) (hc : c ≠ 1)
    (rigid : DiagonalRigid F A) (π : G →* F) (s : A →* G)
    (hs : ∀ a : A, π (s a) = a.1)
    (hw : ∀ a : Fin q → G, π (wordValue w a) = 1) :
    (separator (A := A) (E := E) w c).Realize G := by
  apply (realize_separator w c).2
  refine ⟨s, fun a b => (map_mul s a b).symm, ?_, ?_⟩
  · intro a b e
    have := congrArg π e
    exact Subtype.ext (by simpa only [hs] using this)
  · exact projection_obstruction w c hc rigid π s hs hw

/-- Version using a genuine word law of the finite target. -/
theorem separator_of_finite_law (w : Word q) (c : A) (hc : c ≠ 1)
    (rigid : DiagonalRigid F A) (π : G →* F) (s : A →* G)
    (hs : ∀ a : A, π (s a) = a.1)
    (law : ∀ a : Fin q → F, @wordValue F _ _ w a = 1) :
    (separator (A := A) (E := E) w c).Realize G := by
  apply separator_of_projection w c hc rigid π s hs
  intro a
  rw [map_wordValue, law]

/-- A constructive interface isolating the dynamical work. `proper` is the
class of proper stabilizers and `supported` means membership in one. The
interface does not assert that such stabilizers exist in any SFT: its fields
are precisely the local construction and commutation estimates to be proved
by a dynamical argument. -/
structure DynamicalInterface (w : Word q) (c : A) (x : A → G) where
  Stabilizer : Type
  proper : Stabilizer → Prop
  supported : Stabilizer → G → Prop
  tuple : Fin (Fintype.card F + 1) → G
  v : Fin (Fintype.card F + 1) → G
  r : Fin (Fintype.card F + 1) → G
  t : Fin (Fintype.card F + 1) → G
  stabilizer : Fin (Fintype.card F + 1) → Stabilizer
  proper_stabilizer : ∀ i, proper (stabilizer i)
  support_tuple : ∀ i, supported (stabilizer i) (tuple i)
  support_r : ∀ i, supported (stabilizer i) (r i)
  support_t : ∀ i, supported (stabilizer i) (t i)
  factor : ∀ i, v i * tuple i = x c
  close_r : ∀ i, LawBound (E := E) w (v i * (r i)⁻¹)
  close_t : ∀ i, LawBound (E := E) w (v i * (t i)⁻¹)
  conjugator_tuple : A → G
  approx_tuple : ∀ g, LawBound (E := E) w (x g * (conjugator_tuple g)⁻¹)
  commute_tuple : ∀ g i j, i < j →
    let d := (conjugator_tuple g)⁻¹ * tuple i * conjugator_tuple g * (tuple i)⁻¹
    d * tuple j * d⁻¹ * (tuple j)⁻¹ = 1
  conjugator_pair : Fin (Fintype.card F + 1) → A → G
  approx_pair : ∀ i g, LawBound (E := E) w (x g * (conjugator_pair i g)⁻¹)
  commute_pair : ∀ i g,
    let d := (conjugator_pair i g)⁻¹ * r i * conjugator_pair i g * (r i)⁻¹
    d * t i * d⁻¹ * (t i)⁻¹ = 1

/-- The interface actually constructs a solution, rather than postulating one. -/
theorem DynamicalInterface.build_badSystem (w : Word q) (c : A) (x : A → G)
    (D : DynamicalInterface (A := A) (E := E) w c x) :
    ∃ z : BadVar F A E q → G, BadSystem w c x z := by
  apply assemble_badSystem w c x D.tuple D.v D.r D.t
  · intro g
    exact ⟨D.conjugator_tuple g, D.approx_tuple g, D.commute_tuple g⟩
  · exact D.factor
  · exact D.close_r
  · exact D.close_t
  · intro i g
    refine ⟨D.conjugator_pair i g, D.approx_pair i g, ?_⟩
    intro k l hkl
    fin_cases k <;> fin_cases l <;> simp_all
    simpa using D.commute_pair i g

/-- Abstract recognition: if every table copy without the desired projection
admits the constructive interface, the sentence recognizes that projection. -/
theorem abstract_recognition (w : Word q) (c : A) (hc : c ≠ 1)
    (rigid : DiagonalRigid F A)
    (hw : ∀ π : G →* F, ∀ a : Fin q → G, π (wordValue w a) = 1)
    (construct : ∀ x : A → G, (∀ a b, x a * x b = x (a * b)) →
      Function.Injective x →
      (¬ ∃ π : G →* F, ∀ a : A, π (x a) = a.1) →
      Nonempty (DynamicalInterface (A := A) (E := E) w c x)) :
    (separator (A := A) (E := E) w c).Realize G ↔
      ∃ x : A → G, (∀ a b, x a * x b = x (a * b)) ∧ Function.Injective x ∧
        ∃ π : G →* F, ∀ a : A, π (x a) = a.1 := by
  constructor
  · intro h
    obtain ⟨x, hm, hi, no⟩ := (realize_separator w c).1 h
    refine ⟨x, hm, hi, ?_⟩
    by_contra hn
    obtain ⟨D⟩ := construct x hm hi hn
    obtain ⟨z, hz⟩ := D.build_badSystem w c x
    exact no z hz
  · rintro ⟨x, hm, hi, π, hπ⟩
    apply (realize_separator w c).2
    exact ⟨x, hm, hi, projection_obstruction w c hc rigid π x hπ (hw π)⟩

/-- Recognition with a law on the finite target, rather than a law hypothesis
quantified over all maps into it. -/
theorem abstract_recognition_of_finite_law (w : Word q) (c : A) (hc : c ≠ 1)
    (rigid : DiagonalRigid F A)
    (law : ∀ a : Fin q → F, @wordValue F _ _ w a = 1)
    (construct : ∀ x : A → G, (∀ a b, x a * x b = x (a * b)) →
      Function.Injective x →
      (¬ ∃ π : G →* F, ∀ a : A, π (x a) = a.1) →
      Nonempty (DynamicalInterface (A := A) (E := E) w c x)) :
    (separator (A := A) (E := E) w c).Realize G ↔
      ∃ x : A → G, (∀ a b, x a * x b = x (a * b)) ∧ Function.Injective x ∧
        ∃ π : G →* F, ∀ a : A, π (x a) = a.1 := by
  apply abstract_recognition w c hc rigid _ construct
  intro π a
  rw [map_wordValue, law]

/-- The recognition conclusion can be expressed using an actual subgroup
section. The construction hypothesis is the remaining dynamical input. -/
theorem abstract_recognition_of_finite_law_section (w : Word q) (c : A) (hc : c ≠ 1)
    (rigid : DiagonalRigid F A)
    (law : ∀ a : Fin q → F, @wordValue F _ _ w a = 1)
    (construct : ∀ x : A → G, (∀ a b, x a * x b = x (a * b)) →
      Function.Injective x →
      (¬ ∃ π : G →* F, ∀ a : A, π (x a) = a.1) →
      Nonempty (DynamicalInterface (A := A) (E := E) w c x)) :
    (separator (A := A) (E := E) w c).Realize G ↔
      ∃ (π : G →* F) (s : A →* G), ∀ a : A, π (s a) = a.1 := by
  constructor
  · intro h
    obtain ⟨x, hm, _, π, hπ⟩ :=
      (abstract_recognition_of_finite_law w c hc rigid law construct).1 h
    exact ⟨π, MonoidHom.mk' x (fun a b => (hm a b).symm), hπ⟩
  · rintro ⟨π, s, hs⟩
    exact separator_of_finite_law w c hc rigid π s hs law

end Semantics
end Rubin.FirstOrderSFT
