import Mathlib

/-!
# Controlled intersection words (Brix–Bruce, Lemma 7.3)

This file isolates the algebra and word accounting.  The geometric construction
of the sweeper (the disjoint-pattern sliding block code on the SFT), its
membership in the finite-index subgroup, and its index-transport property are
inputs, not proved here.  Multiplication of permutations is composition, right
factor first.  Words are literal lists of signed generators.
-/

namespace BrixBruce

noncomputable section Local
open scoped Classical
variable {B I L : Type*}

/-- Relabel selected indices, with the selection depending only on the unchanged
skeleton. This includes the run predicates of the paper. -/
noncomputable def controlled (P : B → I → Prop) (σ : Equiv.Perm L) :
    Equiv.Perm (B × (I → L)) := by
  classical
  exact {
    toFun := fun x => (x.1, fun i => if P x.1 i then σ (x.2 i) else x.2 i)
    invFun := fun x => (x.1, fun i => if P x.1 i then σ⁻¹ (x.2 i) else x.2 i)
    left_inv := by intro x; cases x with | mk b f => apply Prod.ext <;> simp; funext i; by_cases h : P b i <;> simp [h]
    right_inv := by intro x; cases x with | mk b f => apply Prod.ext <;> simp; funext i; by_cases h : P b i <;> simp [h] }

@[simp] theorem controlled_apply (P : B → I → Prop) (σ : Equiv.Perm L)
    (x : B × (I → L)) (i : I) :
    (controlled P σ x).2 i = if P x.1 i then σ (x.2 i) else x.2 i := by
  classical rfl

@[simp] theorem controlled_skeleton (P : B → I → Prop) (σ : Equiv.Perm L)
    (x : B × (I → L)) : (controlled P σ x).1 = x.1 := by classical rfl

theorem controlled_mul (P : B → I → Prop) (σ τ : Equiv.Perm L) :
    controlled P (σ * τ) = controlled P σ * controlled P τ := by
  classical
  ext x i <;> simp [controlled, Equiv.Perm.mul_apply]
  split <;> simp_all

theorem controlled_inv (P : B → I → Prop) (σ : Equiv.Perm L) :
    controlled P σ⁻¹ = (controlled P σ)⁻¹ := by
  classical
  ext x i <;> simp [controlled]

def comm [Group G] (x y : G) : G := x * y * x⁻¹ * y⁻¹

/-- Barrington's commutator acts exactly on the intersection. The two tests
are taken on the same unchanged skeleton, including after inverses. -/
theorem controlled_comm (P Q : B → I → Prop) (σ τ : Equiv.Perm L) :
    comm (controlled P σ) (controlled Q τ) =
      controlled (fun b i => P b i ∧ Q b i) (comm σ τ) := by
  classical
  rw [comm, ← controlled_inv, ← controlled_inv]
  ext x i
  · rfl
  · by_cases hp : P x.1 i <;> by_cases hq : Q x.1 i <;>
      simp [controlled, comm, Equiv.Perm.mul_apply, hp, hq]



/-- A skeleton transformation transports index sites bijectively, without
changing their labels. This models the index-forgetting analysis of U. -/
noncomputable def transport (s : Equiv.Perm B) (κ : B → Equiv.Perm I) :
    Equiv.Perm (B × (I → L)) where
  toFun x := (s x.1, fun i => x.2 ((κ x.1)⁻¹ i))
  invFun x := (s⁻¹ x.1, fun i => x.2 (κ (s⁻¹ x.1) i))
  left_inv := by
    intro x
    cases x with
    | mk b f =>
      apply Prod.ext <;> simp
  right_inv := by
    intro x
    cases x with
    | mk b f =>
      apply Prod.ext <;> simp

/-- Pulling a test back through a sweeper tests the image site in the
image skeleton, exactly as in the proof. -/
theorem transport_controlled (s : Equiv.Perm B) (κ : B → Equiv.Perm I)
    (Q : B → I → Prop) (τ : Equiv.Perm L) :
    (transport (L := L) s κ)⁻¹ * controlled Q τ * transport s κ =
      controlled (fun b i => Q (s b) (κ b i)) τ := by
  classical
  ext x i
  · simp [transport, controlled, Equiv.Perm.mul_apply]
  · simp [transport, controlled, Equiv.Perm.mul_apply]

/-- If sweeping transports the right test to `R`, the commutator tests precisely
`P ∧ R`.  The displayed hypothesis is the abstract geometric input. -/
theorem swept_intersection (P Q R : B → I → Prop) (σ τ : Equiv.Perm L)
    (U : Equiv.Perm (B × (I → L))) (a : ℕ)
    (transport : (U ^ a)⁻¹ * controlled Q τ * U ^ a = controlled R τ) :
    comm (controlled P σ) ((U ^ a)⁻¹ * controlled Q τ * U ^ a) =
      controlled (fun b i => P b i ∧ R b i) (comm σ τ) := by
  rw [transport, controlled_comm]

/-- The exact run test used in (7.2); no assertion is made about what happens
under the sweeper to sites failing the first test. -/
theorem run_test (d a b : ℕ) : a ≤ d ∧ b ≤ d - a ↔ a + b ≤ d := by omega


/-- The mechanism of (7.2), reduced to the precise site-motion input: after
`a` sweeps the label is still F and has the residual run exactly `d-a`.
No condition is imposed on sites that do not satisfy the first test. -/
theorem transported_run_addition (F : B → I → Prop) (d : B → I → ℕ)
    (s : Equiv.Perm B) (κ : B → Equiv.Perm I) (a b : ℕ)
    (move : ∀ x i, F x i → a ≤ d x i →
      F (s x) (κ x i) ∧ d (s x) (κ x i) = d x i - a)
    (σ τ : Equiv.Perm L) :
    comm (controlled (fun x i => F x i ∧ a ≤ d x i) σ)
      ((transport (L := L) s κ)⁻¹ *
        controlled (fun x i => F x i ∧ b ≤ d x i) τ * transport s κ) =
    controlled (fun x i => F x i ∧ a+b ≤ d x i) (comm σ τ) := by
  rw [transport_controlled, controlled_comm]
  congr 1
  funext x i
  apply propext
  constructor
  · rintro ⟨⟨hf, ha⟩, _, hb⟩
    have hm := move x i hf ha
    exact ⟨hf, by rw [hm.2] at hb; omega⟩
  · rintro ⟨hf, hab⟩
    have ha : a ≤ d x i := by omega
    have hm := move x i hf ha
    exact ⟨⟨hf, ha⟩, hm.1, by rw [hm.2]; omega⟩

/-- The precise intersection criterion is enough: no claim is needed about
transport at sites which fail the first test. -/
theorem swept_sum_test (P Q R Target : B → I → Prop) (σ τ : Equiv.Perm L)
    (U : Equiv.Perm (B × (I → L))) (a : ℕ)
    (transport : (U ^ a)⁻¹ * controlled Q τ * U ^ a = controlled R τ)
    (test : ∀ b i, (P b i ∧ R b i) ↔ Target b i) :
    comm (controlled P σ) ((U ^ a)⁻¹ * controlled Q τ * U ^ a) =
      controlled Target (comm σ τ) := by
  rw [swept_intersection P Q R σ τ U a transport]
  congr 1
  funext b i
  exact propext (test b i)

/-- A run of length at least a, transported a steps with residual length
exactly d-a, passes a b-run test iff it originally had a+b laps. -/
theorem run_test_predicate (F : B → I → Prop) (d : B → I → ℕ) (a b : ℕ) :
    (fun x i => (F x i ∧ a ≤ d x i) ∧ b ≤ d x i - a) =
      (fun x i => F x i ∧ a+b ≤ d x i) := by
  funext x i
  apply propext
  have h := run_test (d x i) a b
  tauto

end Local

end BrixBruce

namespace BrixBruce

section Words
variable {T G : Type*} [Group G]

/-- A fixed generator: the sweeper or one of the two base controlled maps. -/
abbrev Gen (T : Type*) := Option (Fin 2 × T)
abbrev Letter (T : Type*) := Gen T × Bool
abbrev Word (T : Type*) := List (Letter T)

def evalLetter (U : G) (base : Fin 2 → T → G) (x : Letter T) : G :=
  let g := match x.1 with | none => U | some (j, t) => base j t
  if x.2 then g⁻¹ else g

def evalWord (U : G) (base : Fin 2 → T → G) (w : Word T) : G :=
  (w.map (evalLetter U base)).prod

def invWord (w : Word T) : Word T := w.reverse.map (fun x => (x.1, !x.2))

def sweep (a : ℕ) (inverse : Bool) : Word T := List.replicate a (none, inverse)

@[simp] theorem length_invWord (w : Word T) : (invWord w).length = w.length := by simp [invWord]
@[simp] theorem length_sweep (a : ℕ) (b : Bool) : (sweep (T := T) a b).length = a := by simp [sweep]
@[simp] theorem eval_append (U : G) (base : Fin 2 → T → G) (x y : Word T) :
    evalWord U base (x ++ y) = evalWord U base x * evalWord U base y := by
  simp [evalWord]

@[simp] theorem eval_invWord (U : G) (base : Fin 2 → T → G) (w : Word T) :
    evalWord U base (invWord w) = (evalWord U base w)⁻¹ := by
  induction w with
  | nil => simp [invWord, evalWord]
  | cons x xs ih =>
    simp only [invWord, List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
    change evalWord U base (invWord xs ++ [(x.1, !x.2)]) = _
    rw [eval_append, ih]
    cases x with
    | mk g b => cases g <;> cases b <;> simp [evalWord, evalLetter, mul_inv_rev]

@[simp] theorem eval_sweep (U : G) (base : Fin 2 → T → G) (a : ℕ) (b : Bool) :
    evalWord U base (sweep a b) = (if b then U⁻¹ else U) ^ a := by
  simp [evalWord, sweep, evalLetter, List.prod_replicate]

/-- Explicit balanced recursion, with the paper's order of commutator factors.
Fuel is a dyadic height; at insufficient fuel the word is merely a base word. -/
def build (left right : T → T) : ℕ → ℕ → T → Word T
  | 0, n, t => [(some (if n = 0 then 0 else 1, t), false)]
  | k + 1, n, t =>
    if n ≤ 1 then [(some (if n = 0 then 0 else 1, t), false)]
    else
      let a := n / 2
      let b := n - a
      let x := build left right k a (left t)
      let y := build left right k b (right t)
      x ++ sweep a true ++ y ++ sweep a false ++ invWord x ++
        sweep a true ++ invWord y ++ sweep a false

theorem half_le_pow (k n : ℕ) (hn : n ≤ 2 ^ (k + 1)) :
    n / 2 ≤ 2 ^ k ∧ n - n / 2 ≤ 2 ^ k := by
  have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by simp [pow_succ]; omega
  have hd := Nat.mod_add_div n 2
  have hm := Nat.mod_lt n (by omega : 0 < 2)
  omega

/-- Exact length accounting for one recurrence node, before any inequality. -/
theorem build_length_step (left right : T → T) (k n : ℕ) (t : T) (hn : 1 < n) :
    (build left right (k+1) n t).length =
      2 * (build left right k (n/2) (left t)).length +
      2 * (build left right k (n-n/2) (right t)).length + 4 * (n/2) := by
  simp only [build, show ¬ n ≤ 1 by omega, ↓reduceIte, List.length_append,
    length_sweep, length_invWord]
  omega

/-- Integral version of the proof's dyadic recurrence, with its accumulated
geometric-series slack: Dₖ + 2·2ᵏ ≤ 3·4ᵏ. -/
theorem build_dyadic (left right : T → T) : ∀ k n t,
    n ≤ 2 ^ k → (build left right k n t).length + 2 * 2 ^ k ≤ 3 * 4 ^ k := by
  intro k
  induction k with
  | zero =>
    intro n t hn
    simp [build]
  | succ k ih =>
    intro n t hn
    by_cases h : n ≤ 1
    · simp [build, h]
      have hp : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by omega)
      have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by simp [pow_succ]; omega
      have h4 : 4 ^ (k + 1) = 4 * 4 ^ k := by simp [pow_succ]; omega
      have bound := ih 0 t (by positivity)
      omega
    · have hhalf := half_le_pow k n hn
      have hx := ih (n / 2) (left t) hhalf.1
      have hy := ih (n - n / 2) (right t) hhalf.2
      simp only [build, h, ↓reduceIte, List.length_append, length_sweep, length_invWord]
      have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by simp [pow_succ]; omega
      have h4 : 4 ^ (k + 1) = 4 * 4 ^ k := by simp [pow_succ]; omega
      omega

/-- If the base maps and the commutator identity (7.2) are supplied by the
geometric construction, the literal word evaluates to the intended map. -/
theorem build_correct (U : G) (base : Fin 2 → T → G)
    (A : ℕ → T → G) (left right : T → T)
    (base0 : ∀ t, base 0 t = A 0 t) (base1 : ∀ t, base 1 t = A 1 t)
    (step : ∀ a b t, comm (A a (left t)) ((U ^ a)⁻¹ * A b (right t) * U ^ a) = A (a+b) t) :
    ∀ k n t, n ≤ 2 ^ k → evalWord U base (build left right k n t) = A n t := by
  intro k
  induction k with
  | zero =>
    intro n t hn
    have : n = 0 ∨ n = 1 := by simp at hn; omega
    rcases this with rfl | rfl <;> simp [build, evalWord, evalLetter, base0, base1]
  | succ k ih =>
    intro n t hn
    by_cases h : n ≤ 1
    · have : n = 0 ∨ n = 1 := by omega
      rcases this with rfl | rfl <;> simp [build, evalWord, evalLetter, base0, base1]
    · have hab := half_le_pow k n hn
      have hx := ih (n / 2) (left t) hab.1
      have hy := ih (n - n / 2) (right t) hab.2
      simp only [build, h, ↓reduceIte, eval_append, eval_sweep, eval_invWord, hx, hy,
        Bool.false_eq_true, ↓reduceIte, inv_pow]
      have hstep := step (n / 2) (n - n / 2) t
      have heq : n / 2 + (n - n / 2) = n := by omega
      rw [heq] at hstep
      convert hstep using 1
      simp only [comm, mul_inv_rev, inv_inv]
      group

/-- Padding to the next dyadic power, including n = 0. -/
def height (n : ℕ) : ℕ := (n + 1).log2 + 1

theorem height_bounds (n : ℕ) : n ≤ 2 ^ height n ∧ 2 ^ height n ≤ 2 * (n + 1) := by
  have hpos : n + 1 ≠ 0 := by omega
  have hlow := Nat.log2_self_le hpos
  have hhigh := Nat.lt_log2_self (n := n + 1)
  dsimp [height]
  rw [pow_succ]
  constructor <;> omega

theorem build_quadratic (left right : T → T) (n : ℕ) (t : T) :
    (build left right (height n) n t).length ≤ 12 * (n + 1) ^ 2 := by
  have hd := build_dyadic left right (height n) n t (height_bounds n).1
  have hp := (height_bounds n).2
  have hpow : 4 ^ height n = (2 ^ height n) ^ 2 := by
    calc
      4 ^ height n = (2 ^ 2) ^ height n := by norm_num
      _ = (2 ^ height n) ^ 2 := by rw [← pow_mul, ← pow_mul]; congr 1; omega
  rw [hpow] at hd
  have hsq : (2 ^ height n) ^ 2 ≤ (2 * (n + 1)) ^ 2 := Nat.pow_le_pow_left hp _
  have hsq2 : (2 ^ height n) ^ 2 ≤ 4 * (n + 1) ^ 2 := by
    convert hsq using 1
    ring
  omega

/-- The eight-factor word for two independent left/right conditions. -/
def intersectionWord (x y : Word T) : Word T :=
  x ++ y ++ invWord x ++ invWord y

@[simp] theorem eval_intersectionWord (U : G) (base : Fin 2 → T → G)
    (x y : Word T) :
    evalWord U base (intersectionWord x y) = comm (evalWord U base x) (evalWord U base y) := by
  simp [intersectionWord, comm, mul_assoc]

@[simp] theorem length_intersectionWord (x y : Word T) :
    (intersectionWord x y).length = 2 * x.length + 2 * y.length := by
  simp [intersectionWord]; omega

/-- The common alphabet distinguishes both base maps and the two sweepers. -/
abbrev MixedLetter (T : Type*) := Bool × Letter T
abbrev MixedWord (T : Type*) := List (MixedLetter T)

def mixedEval (U : Bool → G) (base : Bool → Fin 2 → T → G)
    (w : MixedWord T) : G :=
  (w.map fun x => evalLetter (U x.1) (base x.1) x.2).prod

def tag (side : Bool) (w : Word T) : MixedWord T := w.map (fun x => (side, x))

def mixedInv (w : MixedWord T) : MixedWord T :=
  w.reverse.map (fun x => (x.1, (x.2.1, !x.2.2)))

@[simp] theorem mixedEval_tag (U : Bool → G) (base : Bool → Fin 2 → T → G)
    (side : Bool) (w : Word T) : mixedEval U base (tag side w) = evalWord (U side) (base side) w := by
  unfold mixedEval tag evalWord
  rw [List.map_map]
  rfl

@[simp] theorem mixedEval_append (U : Bool → G) (base : Bool → Fin 2 → T → G)
    (x y : MixedWord T) : mixedEval U base (x ++ y) = mixedEval U base x * mixedEval U base y := by
  simp [mixedEval]

@[simp] theorem mixedEval_tag_inv (U : Bool → G) (base : Bool → Fin 2 → T → G)
    (side : Bool) (w : Word T) :
    mixedEval U base (tag side (invWord w)) = (mixedEval U base (tag side w))⁻¹ := by
  simp

/-- The literal left/right word, with both sweeper generators retained. -/
def bothWord (left right : T → T) (n : ℕ) (α β : T) : MixedWord T :=
  let x := build left right (height n) n α
  let y := build left right (height n) n β
  tag false x ++ tag true y ++ tag false (invWord x) ++ tag true (invWord y)

theorem bothWord_length (left right : T → T) (n : ℕ) (α β : T) :
    (bothWord left right n α β).length ≤ 48 * (n + 1) ^ 2 := by
  have hx := build_quadratic left right n α
  have hy := build_quadratic left right n β
  unfold bothWord tag
  simp only [List.length_append, List.length_map, length_invWord]
  omega

theorem bothWord_correct (U : Bool → G) (base : Bool → Fin 2 → T → G)
    (A : Bool → ℕ → T → G) (left right : T → T)
    (base0 : ∀ s t, base s 0 t = A s 0 t)
    (base1 : ∀ s t, base s 1 t = A s 1 t)
    (step : ∀ s a b t, comm (A s a (left t))
      (((U s) ^ a)⁻¹ * A s b (right t) * (U s) ^ a) = A s (a+b) t)
    (n : ℕ) (α β : T) :
    mixedEval U base (bothWord left right n α β) = comm (A false n α) (A true n β) := by
  have hx := build_correct (U false) (base false) (A false) left right
    (base0 false) (base1 false) (step false) (height n) n α (height_bounds n).1
  have hy := build_correct (U true) (base true) (A true) left right
    (base0 true) (base1 true) (step true) (height n) n β (height_bounds n).1
  simp [bothWord, comm, hx, hy, mul_assoc]

/-- Concatenating at most two three-cycle words gives 96(n+1)² in the
both-sides case (or 24(n+1)² for one side). -/
theorem two_word_bound (x y : MixedWord T) (C n : ℕ)
    (hx : x.length ≤ C * (n+1)^2) (hy : y.length ≤ C * (n+1)^2) :
    (x ++ y).length ≤ (2*C) * (n+1)^2 := by
  simp only [List.length_append]; nlinarith

theorem finite_alphabet [Finite T] : Finite (MixedLetter T) := by
  unfold MixedLetter Letter Gen
  infer_instance

/-- The concrete five-label commutator displayed in the paper (labels 0–4
instead of 1–5).  `cycle3 a b c` sends a to b, b to c, c to a. -/
def cycle3 (a b c : Fin 5) : Equiv.Perm (Fin 5) :=
  Equiv.swap a c * Equiv.swap a b

theorem five_label_commutator :
    comm (cycle3 0 1 2) (cycle3 0 3 4) = cycle3 0 1 3 := by
  ext i
  fin_cases i <;> decide

theorem five_label_factors_are_three_cycles :
    (cycle3 0 1 2).IsThreeCycle ∧ (cycle3 0 3 4).IsThreeCycle ∧
      (cycle3 0 1 3).IsThreeCycle := by
  unfold cycle3
  constructor
  · apply Equiv.Perm.isThreeCycle_swap_mul_swap_same <;> decide
  constructor
  · apply Equiv.Perm.isThreeCycle_swap_mul_swap_same <;> decide
  · apply Equiv.Perm.isThreeCycle_swap_mul_swap_same <;> decide

/-- Relabeling the checked five-label identity yields every three-cycle as
a commutator of three-cycles. -/
theorem all_three_cycles_commutators (τ : Equiv.Perm (Fin 5)) (hτ : τ.IsThreeCycle) :
    ∃ α β : Equiv.Perm (Fin 5), α.IsThreeCycle ∧ β.IsThreeCycle ∧ comm α β = τ := by
  have hbase := five_label_factors_are_three_cycles
  have hc : IsConj (cycle3 0 1 3) τ :=
    Equiv.Perm.isConj_of_cycleType_eq (hbase.2.2.cycleType.trans hτ.cycleType.symm)
  obtain ⟨c, hc⟩ := isConj_iff.mp hc
  refine ⟨c * cycle3 0 1 2 * c⁻¹, c * cycle3 0 3 4 * c⁻¹, ?_, ?_, ?_⟩
  · change (c * cycle3 0 1 2 * c⁻¹).cycleType = {3}
    simpa only [Equiv.Perm.cycleType_conj] using hbase.1.cycleType
  · change (c * cycle3 0 3 4 * c⁻¹).cycleType = {3}
    simpa only [Equiv.Perm.cycleType_conj] using hbase.2.1.cycleType
  · rw [← hc, ← five_label_commutator]
    simp only [comm, mul_inv_rev, inv_inv]
    group

/-- The finite index set of all three-cycles on the five labels. -/
abbrev ThreeCycle5 := {p : Equiv.Perm (Fin 5) // p.IsThreeCycle}

noncomputable def splitCycle (t : ThreeCycle5) : ThreeCycle5 × ThreeCycle5 := by
  let h := all_three_cycles_commutators t.val t.property
  let a := Classical.choose h
  let b := Classical.choose (Classical.choose_spec h)
  have hab := Classical.choose_spec (Classical.choose_spec h)
  exact (⟨a, hab.1⟩, ⟨b, hab.2.1⟩)

theorem splitCycle_comm (t : ThreeCycle5) :
    comm (splitCycle t).1.val (splitCycle t).2.val = t.val := by
  exact (Classical.choose_spec (Classical.choose_spec
    (all_three_cycles_commutators t.val t.property))).2.2

theorem finite_three_cycles : Finite ThreeCycle5 := inferInstance

/-- A padded, literal word and its evaluation/length guarantee in one theorem.
`T` may be taken as the finite type of three-cycles on five labels. -/
theorem bounded_controlled_word [Finite T] (U : G) (base : Fin 2 → T → G)
    (A : ℕ → T → G) (left right : T → T)
    (base0 : ∀ t, base 0 t = A 0 t) (base1 : ∀ t, base 1 t = A 1 t)
    (step : ∀ a b t, comm (A a (left t)) ((U ^ a)⁻¹ * A b (right t) * U ^ a) = A (a+b) t)
    (n : ℕ) (t : T) :
    ∃ w : Word T, evalWord U base w = A n t ∧ w.length ≤ 12 * (n+1)^2 := by
  exact ⟨build left right (height n) n t,
    build_correct U base A left right base0 base1 step (height n) n t (height_bounds n).1,
    build_quadratic left right n t⟩

/-- Corresponding both-sides word: the final commutator is exactly the
intersection operation when the two families are conditional relabelings. -/
theorem bounded_both_word [Finite T] (U : Bool → G) (base : Bool → Fin 2 → T → G)
    (A : Bool → ℕ → T → G) (left right : T → T)
    (base0 : ∀ s t, base s 0 t = A s 0 t)
    (base1 : ∀ s t, base s 1 t = A s 1 t)
    (step : ∀ s a b t, comm (A s a (left t))
      (((U s) ^ a)⁻¹ * A s b (right t) * (U s) ^ a) = A s (a+b) t)
    (n : ℕ) (α β : T) :
    ∃ w : MixedWord T, mixedEval U base w = comm (A false n α) (A true n β) ∧
      w.length ≤ 48 * (n+1)^2 := by
  exact ⟨bothWord left right n α β,
    bothWord_correct U base A left right base0 base1 step n α β,
    bothWord_length left right n α β⟩

/-- Specialization of the recursion to the actual finite family of all
three-cycles. The sole dynamical identity required is the sweep commutator. -/
theorem three_cycle_word (U : G) (A : ℕ → Equiv.Perm (Fin 5) → G)
    (step : ∀ a b (α β : Equiv.Perm (Fin 5)),
      comm (A a α) ((U ^ a)⁻¹ * A b β * U ^ a) = A (a+b) (comm α β))
    (n : ℕ) (τ : ThreeCycle5) :
    ∃ w : Word ThreeCycle5,
      evalWord U (fun j t => A j.val t.val) w = A n τ.val ∧
      w.length ≤ 12 * (n+1)^2 := by
  apply bounded_controlled_word U (fun j t => A j.val t.val)
    (fun n t => A n t.val) (fun t => (splitCycle t).1) (fun t => (splitCycle t).2)
  · intro; rfl
  · intro; rfl
  · intro a b t
    rw [step, splitCycle_comm]

/-- The same specialization for simultaneous left and right tests. -/
theorem three_cycle_both_word (U : Bool → G)
    (A : Bool → ℕ → Equiv.Perm (Fin 5) → G)
    (step : ∀ s a b (α β : Equiv.Perm (Fin 5)),
      comm (A s a α) (((U s) ^ a)⁻¹ * A s b β * (U s) ^ a) =
        A s (a+b) (comm α β))
    (n : ℕ) (τ : ThreeCycle5) :
    ∃ w : MixedWord ThreeCycle5,
      mixedEval U (fun s j t => A s j.val t.val) w =
        comm (A false n (splitCycle τ).1.val) (A true n (splitCycle τ).2.val) ∧
      w.length ≤ 48 * (n+1)^2 := by
  apply bounded_both_word U (fun s j t => A s j.val t.val)
    (fun s n t => A s n t.val) (fun t => (splitCycle t).1) (fun t => (splitCycle t).2)
  · intros; rfl
  · intros; rfl
  · intro s a b t
    rw [step, splitCycle_comm]

end Words
end BrixBruce
