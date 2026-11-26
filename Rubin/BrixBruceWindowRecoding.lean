import Rubin.ShiftModel
import Rubin.BrixBruceFiberProduct
import Rubin.BrixBrucePeriodicCollision

/-! Concrete higher-block recoding by realized words. -/
open ShiftModel FiberProduct
namespace WindowRecoding

variable {A : Type*}

theorem overlapping_windows_reconstruct {k : Nat}
    (blocks : Int → Fin (k + 1) → A)
    (overlap : ∀ i : Int, ∀ j : Fin k, blocks i j.succ = blocks (i+1) j.castSucc) :
    ∀ i j, blocks i j = blocks (i + (j.val : Int)) 0 := by
  have aux (n : Nat) : ∀ (hn : n < k + 1) (i : Int),
      blocks i ⟨n, hn⟩ = blocks (i + (n : Int)) 0 := by
    induction n with
    | zero => intro hn i; simp
    | succ n ih =>
      intro hn i
      let j : Fin k := ⟨n, by omega⟩
      have step := overlap i j
      have hright : (i + 1) + (n : Int) = i + ((n + 1 : Nat) : Int) := by omega
      calc
        blocks i ⟨n+1, hn⟩ = blocks (i+1) ⟨n, by omega⟩ := step
        _ = blocks ((i+1) + (n : Int)) 0 := ih (by omega) (i+1)
        _ = blocks (i + ((n+1 : Nat) : Int)) 0 := congrArg (fun m => blocks m 0) hright
  intro i j
  exact aux j.val j.isLt i

variable [TopologicalSpace A]

def window (k : ℕ) (x : ℤ → A) (i : ℤ) : Fin (k+1) → A :=
  fun j => x (i + j.val)

def Edge (X : Subshift A) (k : ℕ) :=
  {w : Fin (k+1) → A // ∃ x : Point X, window k x.1 0 = w}

def src {X : Subshift A} {k : ℕ} (e : Edge X k) : Fin k → A :=
  fun j => e.1 j.castSucc

def dst {X : Subshift A} {k : ℕ} (e : Edge X k) : Fin k → A :=
  fun j => e.1 j.succ

/-- Every configuration whose (k+1)-windows are realized lies in X. This is
an explicit finite-memory presentation hypothesis. -/
def WindowComplete (X : Subshift A) (k : ℕ) : Prop :=
  ∀ x : ℤ → A, (∀ i, ∃ y : Point X, window k y.1 0 = window k x i) → x ∈ X.carrier

def edgeAt (X : Subshift A) (k : ℕ) (x : Point X) (i : ℤ) : Edge X k :=
  ⟨window k x.1 i, ⟨translate X i x, by funext j; simp [window]⟩⟩

theorem edgeAt_path (X : Subshift A) (k : ℕ) (x : Point X) :
    Path (@src A _ X k) (@dst A _ X k) (edgeAt X k x) := by
  intro i
  funext j
  simp [src, dst, edgeAt, window, add_comm, add_left_comm]

/-- The realized-window graph is exactly the shift, under the finite-memory
hypothesis. -/
def recoding (X : Subshift A) (k : ℕ) (hmem : WindowComplete X k) :
    Point X ≃ {p : ℤ → Edge X k // Path (@src A _ X k) (@dst A _ X k) p} where
  toFun x := ⟨edgeAt X k x, edgeAt_path X k x⟩
  invFun p := by
    let x : ℤ → A := fun i => (p.1 i).1 0
    have hov : ∀ i : ℤ, ∀ j : Fin k, (p.1 i).1 j.succ = (p.1 (i+1)).1 j.castSucc := by
      intro i j
      have he := p.2 i
      exact congrFun he j
    have hr := overlapping_windows_reconstruct (fun i => (p.1 i).1) hov
    have hreal : ∀ i, ∃ y : Point X, window k y.1 0 = window k x i := by
      intro i
      obtain ⟨y, hy⟩ := (p.1 i).2
      refine ⟨y, hy.trans ?_⟩
      funext j
      exact hr i j
    exact ⟨x, hmem x hreal⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    simp [edgeAt, window]
  right_inv p := by
    apply Subtype.ext
    funext i
    apply Subtype.ext
    funext j
    have hov : ∀ i : ℤ, ∀ j : Fin k, (p.1 i).1 j.succ = (p.1 (i+1)).1 j.castSucc := by
      intro i j
      exact congrFun (p.2 i) j
    exact (overlapping_windows_reconstruct (fun i => (p.1 i).1) hov i j).symm

theorem recoding_shift (X : Subshift A) (k : ℕ) (hmem : WindowComplete X k)
    (x : Point X) (n i : ℤ) :
    (recoding X k hmem (translate X n x)).1 i = (recoding X k hmem x).1 (n+i) := by
  apply Subtype.ext
  funext j
  simp [recoding, edgeAt, window, add_assoc]

/-- Discreteness makes each realized-window cylinder open. -/
theorem cylinder_open [DiscreteTopology A] (X : Subshift A) (k : ℕ)
    (w : Fin (k+1) → A) : IsOpen {x : Point X | window k x.1 0 = w} := by
  have heq : {x : Point X | window k x.1 0 = w} =
      ⋂ j : Fin (k+1), {x : Point X | x.1 j.val = w j} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro h j
      simpa [window] using congrFun h j
    · intro h
      funext j
      simpa [window] using h j
  rw [heq]
  apply isOpen_iInter_of_finite
  intro j
  have hc : Continuous (fun x : Point X => x.1 (j.val : ℤ)) :=
    (continuous_apply (j.val : ℤ)).comp continuous_subtype_val
  exact hc.isOpen_preimage {w j} (isOpen_discrete _)

/-- Topological mixing implies the precise edge-irreducibility hypothesis,
without needing any appeal to an unformalized graph theorem. -/
theorem irreducible_of_mixing [DiscreteTopology A] (X : Subshift A) (k : ℕ)
    (hmix : Mixing X) : Irreducible (@src A _ X k) (@dst A _ X k) := by
  intro e f
  let U : Set (Point X) := {x | window k x.1 0 = e.1}
  let V : Set (Point X) := {x | window k x.1 0 = f.1}
  have hU : IsOpen U := cylinder_open X k e.1
  have hV : IsOpen V := cylinder_open X k f.1
  have hu : U.Nonempty := e.2
  have hv : V.Nonempty := f.2
  obtain ⟨N, hN⟩ := hmix U V hU hV hu hv
  obtain ⟨x, hxU, hxV⟩ := hN N (le_refl N)
  refine ⟨N, by positivity, fun i => edgeAt X k x i, ?_, ?_, ?_⟩
  · apply Subtype.ext
    exact hxU
  · apply Subtype.ext
    change window k x.1 N = f.1
    have h : window k (translate X N x).1 0 = f.1 := hxV
    simpa [window, funext_iff, add_assoc] using h
  · intro i _ _
    exact edgeAt_path X k x i

/-- Recenter the concrete higher-block conjugacy by an arbitrary memory. -/
def centeredRecoding (X : Subshift A) (k : ℕ) (r : ℤ) (hmem : WindowComplete X k) :
    Point X ≃ {p : ℤ → Edge X k // Path (@src A _ X k) (@dst A _ X k) p} :=
  (translate X (-r)).toEquiv.trans (recoding X k hmem)

theorem centeredRecoding_shift (X : Subshift A) (k : ℕ) (r : ℤ)
    (hmem : WindowComplete X k) (x : Point X) (n i : ℤ) :
    (centeredRecoding X k r hmem (translate X n x)).1 i =
      (centeredRecoding X k r hmem x).1 (n+i) := by
  apply Subtype.ext
  funext j
  change x.1 (n + (-r + (i + j.val))) = x.1 (-r + (n+i + j.val))
  apply congrArg x.1
  omega

/-- Concrete finite-memory version of Proposition 2.9 for the actual
ShiftModel subshift. The coordinate rule uses the window starting at `i-r`;
`WindowComplete` asserts exactly that these realized windows determine X. -/
theorem embedding_iff_periodic_injective
    {B : Type*} [TopologicalSpace B] [Finite A] [DiscreteTopology A]
    (X : Subshift A) (Y : Subshift B)
    [CompactSpace (Point X)] [T2Space (Point Y)]
    (k : ℕ) (r : ℤ) (hmem : WindowComplete X k) (hmix : Mixing X)
    (F : Point X → Point Y) (hcont : Continuous F)
    (rule : (Fin (k+1) → A) → B)
    (hcode : ∀ x i, (F x).1 i = rule (window k x.1 (i-r))) :
    Topology.IsEmbedding F ↔
      ∀ p q : Point X, (∃ n : ℤ, 0 < n ∧ translate X n p = p) →
        (∃ n : ℤ, 0 < n ∧ translate X n q = q) → F p = F q → p = q := by
  let : Finite (Edge X k) := Finite.of_injective Subtype.val Subtype.val_injective
  let label : Edge X k → B := fun e => rule e.1
  apply ShiftModelCollision.embedding_iff_periodic_injective_of_recoding
    (@src A _ X k) (@dst A _ X k) label X Y (irreducible_of_mixing X k hmix)
    (centeredRecoding X k r hmem) (centeredRecoding_shift X k r hmem) F hcont
  intro x i
  rw [hcode]
  congr 1
  funext j
  change x.1 (i-r + j.val) = x.1 (-r + (i + j.val))
  apply congrArg x.1
  omega

/-- A uniform bound on the supports of the forbidden patterns gives an
explicit local membership criterion. Uses Mathlib's actual forbidden-pattern
semantics, including noncontiguous supports. -/
theorem windowComplete_of_forbidden_bounded [Inhabited A]
    (X : Subshift A) (patterns : Set (SymbolicDynamics.FullShift.Pattern A ℤ))
    (R : ℕ)
    (hbound : ∀ p ∈ patterns, ∀ t ∈ p.support, -(R : ℤ) ≤ t ∧ t ≤ R)
    (hX : X.carrier = SymbolicDynamics.FullShift.forbidden patterns) :
    WindowComplete X (2*R) := by
  intro x hreal
  rw [hX]
  change ∀ p ∈ patterns, ∀ g : ℤ, ¬ p.occursInAt x g
  intro p hp g hocc
  obtain ⟨y, hy⟩ := hreal (g-R)
  have hyavoid : y.1 ∈ SymbolicDynamics.FullShift.forbidden patterns := by
    rw [← hX]; exact y.2
  change ∀ p ∈ patterns, ∀ g : ℤ, ¬ p.occursInAt y.1 g at hyavoid
  apply hyavoid p hp R
  intro t ht
  have hb := hbound p hp t ht
  let j : Fin (2*R+1) := ⟨(t+R).toNat, by
    have h1 : 0 ≤ t + R := by omega
    have h2 : (t+R).toNat ≤ 2*R := by omega
    omega⟩
  have hj : (j.val : ℤ) = t+R := Int.toNat_of_nonneg (by omega)
  have he := congrFun hy j
  have he' : y.1 (R+t) = x (g+t) := by
    simpa [window, hj, show (g - (R : ℤ)) + (R+t) = g+t by omega,
      show t+(R : ℤ) = R+t by omega] using he
  exact he'.trans (hocc t ht)

/-- Every finite collection of Mathlib forbidden patterns has uniformly
bounded support and therefore supplies the window completeness hypothesis. -/
theorem exists_windowComplete_of_finite_forbidden [Inhabited A]
    (X : Subshift A) (patterns : Set (SymbolicDynamics.FullShift.Pattern A ℤ))
    (hfin : patterns.Finite)
    (hX : X.carrier = SymbolicDynamics.FullShift.forbidden patterns) :
    ∃ R : ℕ, WindowComplete X (2*R) := by
  classical
  let U : Finset ℤ := hfin.toFinset.biUnion (fun p => p.support)
  let R : ℕ := U.sup Int.natAbs
  have hbound : ∀ p ∈ patterns, ∀ t ∈ p.support, -(R : ℤ) ≤ t ∧ t ≤ R := by
    intro p hp t ht
    have htU : t ∈ U := Finset.mem_biUnion.mpr ⟨p, hfin.mem_toFinset.mpr hp, ht⟩
    have hr : t.natAbs ≤ R := Finset.le_sup htU
    have ht1 : t ≤ (t.natAbs : ℤ) := Int.le_natAbs
    have ht2 : -t ≤ (t.natAbs : ℤ) := by simpa using (Int.le_natAbs (a := -t))
    have hr' : (t.natAbs : ℤ) ≤ R := by exact_mod_cast hr
    constructor <;> omega
  exact ⟨R, windowComplete_of_forbidden_bounded X patterns R hbound hX⟩

/-- Enlarging the realized-word memory retains the membership criterion. -/
theorem windowComplete_mono (X : Subshift A) {k l : ℕ} (hkl : k ≤ l)
    (hmem : WindowComplete X k) : WindowComplete X l := by
  intro x hx
  apply hmem x
  intro i
  obtain ⟨y, hy⟩ := hx i
  refine ⟨y, ?_⟩
  funext j
  let j' : Fin (l+1) := ⟨j.val, by omega⟩
  exact congrFun hy j'

/-- Explicit common radius: a finite forbidden list and a centered block rule
of radius `s` imply the periodic-point embedding criterion for a mixing SFT. -/
theorem embedding_iff_periodic_injective_of_finite_forbidden
    {B : Type*} [TopologicalSpace B] [Finite A] [DiscreteTopology A] [Inhabited A]
    (X : Subshift A) (Y : Subshift B)
    [CompactSpace (Point X)] [T2Space (Point Y)]
    (patterns : Set (SymbolicDynamics.FullShift.Pattern A ℤ))
    (hfin : patterns.Finite)
    (hX : X.carrier = SymbolicDynamics.FullShift.forbidden patterns)
    (hmix : Mixing X) (F : Point X → Point Y) (hcont : Continuous F)
    (s : ℕ) (rule : (Fin (2*s+1) → A) → B)
    (hcode : ∀ x i, (F x).1 i = rule (window (2*s) x.1 (i-s))) :
    Topology.IsEmbedding F ↔
      ∀ p q : Point X, (∃ n : ℤ, 0 < n ∧ translate X n p = p) →
        (∃ n : ℤ, 0 < n ∧ translate X n q = q) → F p = F q → p = q := by
  obtain ⟨R, hmem⟩ := exists_windowComplete_of_finite_forbidden X patterns hfin hX
  let T := max R s
  have hR : R ≤ T := le_max_left _ _
  have hs : s ≤ T := le_max_right _ _
  have hm : WindowComplete X (2*T) := windowComplete_mono X (by omega) hmem
  let cut : (Fin (2*T+1) → A) → (Fin (2*s+1) → A) := fun w j =>
    w ⟨T-s+j.val, by omega⟩
  have hcode' : ∀ x i, (F x).1 i = (rule ∘ cut) (window (2*T) x.1 (i-T)) := by
    intro x i
    rw [hcode]
    congr 1
    funext j
    change x.1 (i-(s : ℤ)+j.val) = x.1 (i-(T : ℤ)+((T-s+j.val : ℕ) : ℤ))
    have hcast : ((T-s : ℕ) : ℤ) = (T : ℤ)-s := by omega
    apply congrArg x.1
    simp only [Nat.cast_add, hcast]
    omega
  exact embedding_iff_periodic_injective X Y (2*T) T hm hmix F hcont (rule ∘ cut) hcode'

end WindowRecoding
