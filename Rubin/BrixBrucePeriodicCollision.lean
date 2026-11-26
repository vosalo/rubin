import Rubin.ShiftModel
import Rubin.BrixBruceFiberProduct

/-! Corollary for the supplied ShiftModel, when the subshift itself is
presented as an edge shift and the code is one-block. -/
namespace ShiftModelCollision

open ShiftModel FiberProduct

variable {V E B : Type*} [Finite E] [TopologicalSpace B]

/-- Injectivity on periodic points implies injectivity of a one-block map on
an irreducible finite edge shift.  The subshift membership hypothesis is an
actual presentation of the supplied `ShiftModel.Subshift`, not a new shift
structure.  No hypothesis is made on the topology of the range or on F
beyond its coordinate rule. -/
theorem injective_of_periodic_injective [TopologicalSpace E]
    (src dst : E → V) (label : E → B) (X : Subshift E) (Y : Subshift B)
    (hgraph : ∀ x : ℤ → E, x ∈ X.carrier ↔ Path src dst x)
    (hconn : Irreducible src dst)
    (F : Point X → Point Y)
    (hcode : ∀ x i, (F x).1 i = label (x.1 i))
    (hperinj : ∀ p q : Point X, (∃ n : ℤ, 0 < n ∧ translate X n p = p) →
      (∃ n : ℤ, 0 < n ∧ translate X n q = q) → F p = F q → p = q) :
    Function.Injective F := by
  intro x y hxy
  by_contra hne
  have hne' : x.1 ≠ y.1 := by
    intro he; apply hne; exact Subtype.ext he
  have hout : SameOutput label x.1 y.1 := by
    intro i
    rw [← hcode x i, ← hcode y i, hxy]
  obtain ⟨p, q, hp, hq, hlab, hneq, n, hn, hpp, hqp⟩ :=
    periodic_collision src dst label hconn x.1 y.1
      ((hgraph x.1).mp x.2) ((hgraph y.1).mp y.2) hout hne'
  let P : Point X := ⟨p, (hgraph p).mpr hp⟩
  let Q : Point X := ⟨q, (hgraph q).mpr hq⟩
  have hpper : translate X n P = P := by
    apply Subtype.ext
    funext i
    simpa [P, add_comm] using hpp i
  have hqper : translate X n Q = Q := by
    apply Subtype.ext
    funext i
    simpa [Q, add_comm] using hqp i
  have heq : F P = F Q := by
    apply Subtype.ext
    funext i
    rw [hcode, hcode]
    exact hlab i
  have he := hperinj P Q ⟨n, hn, hpper⟩ ⟨n, hn, hqper⟩ heq
  exact hneq (congrArg Subtype.val he)

/-- Interface for a higher-block graph recoding of an actual ShiftModel
subshift. `rec` is a bijection onto the path space, intertwines every integer
shift, and makes the code one-block. Constructing such a recoding from the SFT
and sliding-block hypotheses is a separate theorem, not assumed to have been
proved here. -/
theorem injective_of_graph_recoding
    {A : Type*} [TopologicalSpace A]
    (src dst : E → V) (label : E → B) (X : Subshift A) (Y : Subshift B)
    (hconn : Irreducible src dst)
    (rec : Point X ≃ {p : ℤ → E // Path src dst p})
    (hrec : ∀ (x : Point X) (n i : ℤ), (rec (translate X n x)).1 i = (rec x).1 (n+i))
    (F : Point X → Point Y)
    (hcode : ∀ x i, (F x).1 i = label ((rec x).1 i))
    (hperinj : ∀ p q : Point X, (∃ n : ℤ, 0 < n ∧ translate X n p = p) →
      (∃ n : ℤ, 0 < n ∧ translate X n q = q) → F p = F q → p = q) :
    Function.Injective F := by
  intro x y hxy
  by_contra hne
  have hne' : (rec x).1 ≠ (rec y).1 := by
    intro he
    apply hne
    apply rec.injective
    exact Subtype.ext he
  have hout : SameOutput label (rec x).1 (rec y).1 := by
    intro i
    rw [← hcode x i, ← hcode y i, hxy]
  obtain ⟨p, q, hp, hq, hlab, hneq, n, hn, hpp, hqp⟩ :=
    periodic_collision src dst label hconn (rec x).1 (rec y).1
      (rec x).2 (rec y).2 hout hne'
  let P : Point X := rec.symm ⟨p, hp⟩
  let Q : Point X := rec.symm ⟨q, hq⟩
  have hP : (rec P).1 = p := by simp [P]
  have hQ : (rec Q).1 = q := by simp [Q]
  have hpper : translate X n P = P := by
    apply rec.injective
    apply Subtype.ext
    funext i
    rw [hrec, hP]
    simpa [add_comm] using hpp i
  have hqper : translate X n Q = Q := by
    apply rec.injective
    apply Subtype.ext
    funext i
    rw [hrec, hQ]
    simpa [add_comm] using hqp i
  have heq : F P = F Q := by
    apply Subtype.ext
    funext i
    rw [hcode, hcode, hP, hQ]
    exact hlab i
  have he := hperinj P Q ⟨n, hn, hpper⟩ ⟨n, hn, hqper⟩ heq
  apply hneq
  have := congrArg (fun z : Point X => (rec z).1) he
  simpa [hP, hQ] using this

/-- Proposition 2.9 for any actual ShiftModel subshift equipped with an
explicit irreducible graph recoding that makes the continuous code one-block.
The compactness and Hausdorff assumptions are stated at the point-space level. -/
theorem embedding_iff_periodic_injective_of_recoding
    {A : Type*} [TopologicalSpace A]
    (src dst : E → V) (label : E → B) (X : Subshift A) (Y : Subshift B)
    [CompactSpace (Point X)] [T2Space (Point Y)]
    (hconn : Irreducible src dst)
    (rec : Point X ≃ {p : ℤ → E // Path src dst p})
    (hrec : ∀ (x : Point X) (n i : ℤ), (rec (translate X n x)).1 i = (rec x).1 (n+i))
    (F : Point X → Point Y) (hcont : Continuous F)
    (hcode : ∀ x i, (F x).1 i = label ((rec x).1 i)) :
    Topology.IsEmbedding F ↔
      ∀ p q : Point X, (∃ n : ℤ, 0 < n ∧ translate X n p = p) →
        (∃ n : ℤ, 0 < n ∧ translate X n q = q) → F p = F q → p = q := by
  constructor
  · intro h p q _ _ he; exact h.injective he
  · intro h
    exact (hcont.isClosedEmbedding
      (injective_of_graph_recoding src dst label X Y hconn rec hrec F hcode h)).isEmbedding

end ShiftModelCollision
