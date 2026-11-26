import Rubin.PeriodicWindow

/-! Brix–Bruce, §7.4. A configuration of positive period `p` contains at most
`p` words of a fixed length. Two configurations of period at most `n` therefore
omit a common member of any list of more than `2 * n` distinct words. In the
paper the list comes from the binary writers of the ambient shift. -/

namespace BrixBruceWordOmission

universe u v w z

variable {A : Type u}

/-- The length-`l` word starting at position `i`. -/
def wordAt (l : Nat) (x : Int → A) (i : Int) : Fin l → A :=
  fun j => x (i + (j.val : Int))

private theorem periodic_mul (x : Int → A) (p : Nat)
    (periodic : ∀ i, x (i + (p : Int)) = x i) (i k : Int) :
    x (i + k * (p : Int)) = x i := by
  have positive (n : Nat) (i : Int) : x (i + (n : Int) * (p : Int)) = x i := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Int.natCast_succ, Int.add_mul, Int.one_mul, ← Int.add_assoc, periodic, ih]
  cases k with
  | ofNat n => exact positive n i
  | negSucc n =>
    have hneg : Int.negSucc n = -((n + 1 : Nat) : Int) := by omega
    rw [hneg, Int.neg_mul]
    let v := ((n + 1 : Nat) : Int) * (p : Int)
    have h := positive (n + 1) (i + -v)
    change x (i + -v + v) = x (i + -v) at h
    have hzero : i + -v + v = i := by omega
    rw [hzero] at h
    exact h.symm

/-- Starts at residues `0, …, p - 1` enumerate every word of `x`. -/
def periodWords (l p : Nat) (x : Int → A) : List (Fin l → A) :=
  (List.finRange p).map (fun i => wordAt l x (i.val : Int))

@[simp] theorem length_periodWords (l p : Nat) (x : Int → A) :
    (periodWords l p x).length = p := by
  simp [periodWords]

theorem wordAt_mem_periodWords (l p : Nat) (x : Int → A) (hp : 0 < p)
    (periodic : ∀ i, x (i + (p : Int)) = x i) (i : Int) :
    wordAt l x i ∈ periodWords l p x := by
  let r : Int := i % (p : Int)
  have hnonneg : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hlt : r < (p : Int) := Int.emod_lt_of_pos _ (by omega)
  let j : Fin p := ⟨r.toNat, by omega⟩
  have hj : (j.val : Int) = r := Int.toNat_of_nonneg hnonneg
  apply List.mem_map.mpr
  refine ⟨j, List.mem_finRange j, ?_⟩
  funext k
  change x ((j.val : Int) + (k.val : Int)) = x (i + (k.val : Int))
  rw [hj]
  have hdivision : i = r + (i / (p : Int)) * (p : Int) :=
    (Int.emod_add_ediv_mul i (p : Int)).symm
  have hstart : i + (k.val : Int) = r + (k.val : Int) + (i / (p : Int)) * (p : Int) := by
    omega
  rw [hstart, periodic_mul x p periodic]

/-- A family of distinct words longer than the sum of the two periods
contains a common omission. Least periods need not be supplied. -/
theorem exists_common_omitted_word {l p q : Nat} (x y : Int → A)
    (hp : 0 < p) (hq : 0 < q)
    (periodicX : ∀ i, x (i + (p : Int)) = x i)
    (periodicY : ∀ i, y (i + (q : Int)) = y i)
    (words : List (Fin l → A)) (distinct : words.Nodup)
    (hcount : p + q < words.length) :
    ∃ w ∈ words, (∀ i, wordAt l x i ≠ w) ∧ (∀ i, wordAt l y i ≠ w) := by
  classical
  apply Classical.byContradiction
  intro h
  have hsub : words ⊆ periodWords l p x ++ periodWords l q y := by
    intro w hw
    by_cases hx : ∃ i, wordAt l x i = w
    · obtain ⟨i, rfl⟩ := hx
      exact List.mem_append_left _ (wordAt_mem_periodWords l p x hp periodicX i)
    · have hy : ∃ i, wordAt l y i = w := by
        apply Classical.byContradiction
        intro hy
        exact h ⟨w, hw, fun i hi => hx ⟨i, hi⟩, fun i hi => hy ⟨i, hi⟩⟩
      obtain ⟨i, rfl⟩ := hy
      exact List.mem_append_right _ (wordAt_mem_periodWords l q y hq periodicY i)
  have hle := distinct.length_le_of_subset hsub
  rw [List.length_append, length_periodWords, length_periodWords] at hle
  exact (Nat.not_lt_of_ge hle) hcount

private def prependBit {k : Nat} (b : Bool) (w : Fin k → Bool) : Fin (k + 1) → Bool :=
  Fin.cases b w

private def bitVectors : (k : Nat) → List (Fin k → Bool)
  | 0 => [fun _ => false]
  | k + 1 => (bitVectors k).map (prependBit false) ++ (bitVectors k).map (prependBit true)

private theorem nodup_map_of_injective {α : Type u} {β : Type v} (f : α → β)
    (hf : Function.Injective f)
    {xs : List α} (hxs : xs.Nodup) : (xs.map f).Nodup := by
  apply List.pairwise_map.mpr
  exact hxs.imp (fun h he => h (hf he))

private theorem bitVectors_nodup (k : Nat) : (bitVectors k).Nodup := by
  induction k with
  | zero => simp [bitVectors]
  | succ k ih =>
    have hi (b : Bool) : Function.Injective (@prependBit k b) := by
      intro x y he
      funext i
      have hz := congrFun he i.succ
      simpa [prependBit] using hz
    apply List.nodup_append.mpr
    refine ⟨nodup_map_of_injective _ (hi false) ih, nodup_map_of_injective _ (hi true) ih, ?_⟩
    intro x hx y hy he
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
    have hz := congrFun he 0
    simp [prependBit] at hz

private theorem bitVectors_length (k : Nat) : (bitVectors k).length = 2 ^ k := by
  induction k with
  | zero => simp [bitVectors]
  | succ k ih => simp [bitVectors, ih, Nat.pow_succ, Nat.mul_two]

/-- Specialization to the `2^k` distinct words produced by the binary
writers. Their injectivity is the fact that the written bits are readable. -/
theorem exists_common_omitted_writer {l k n p q : Nat} (x y : Int → A)
    (hp : 0 < p) (hq : 0 < q) (hpn : p ≤ n) (hqn : q ≤ n)
    (periodicX : ∀ i, x (i + (p : Int)) = x i)
    (periodicY : ∀ i, y (i + (q : Int)) = y i)
    (writtenWord : (Fin k → Bool) → (Fin l → A))
    (distinct : Function.Injective writtenWord) (hcount : 2 * n < 2 ^ k) :
    ∃ input : Fin k → Bool, (∀ i, wordAt l x i ≠ writtenWord input) ∧
      (∀ i, wordAt l y i ≠ writtenWord input) := by
  have hlength : p + q < ((bitVectors k).map writtenWord).length := by
    rw [List.length_map, bitVectors_length]
    omega
  obtain ⟨w, hw, hx, hy⟩ := exists_common_omitted_word x y hp hq periodicX periodicY
    ((bitVectors k).map writtenWord) (nodup_map_of_injective _ distinct (bitVectors_nodup k)) hlength
  obtain ⟨input, _, rfl⟩ := List.mem_map.mp hw
  exact ⟨input, hx, hy⟩

open Rubin.PeriodicWindow

/-- The radius estimate after a common omitted word has been chosen. The
input and output automorphisms for a word are `pull w` and `push w`. The
geometric part of §7.4 supplies `cover`, and Lemma 7.10 supplies the window
bound on `Z`. The proof retains the order of the three radii in the paper. -/
theorem radius_of_writer_cover {X : Type v} {Y : Type w} {B : Type z}
    {l n a b c : Nat} (coordX : X → Int → A) (coordY : Y → Int → B)
    (P Z : X → Prop) (h : X → Y) (words : List (Fin l → A))
    (distinct : words.Nodup) (hcount : 2 * n < words.length)
    (periods : ∀ x, P x → ∃ p : Nat, 0 < p ∧ p ≤ n ∧
      ∀ i, coordX x (i + (p : Int)) = coordX x i)
    (pull : (Fin l → A) → X → X) (push : (Fin l → A) → Y → Y)
    (cover : ∀ w ∈ words, ∀ x, P x → (∀ i, wordAt l (coordX x) i ≠ w) → Z (pull w x))
    (intertwines : ∀ w ∈ words, ∀ x, P x → h x = push w (h (pull w x)))
    (pullWindow : ∀ w ∈ words, ∀ x y, IntWindow coordX (a + b + c) x y →
      IntWindow coordX (b + c) (pull w x) (pull w y))
    (restrictedWindow : ∀ x y, Z x → Z y → IntWindow coordX (b + c) x y →
      IntWindow coordY c (h x) (h y))
    (pushWindow : ∀ w ∈ words, ∀ x y, IntWindow coordY c x y →
      coordY (push w x) 0 = coordY (push w y) 0) :
    HasRadius (IntWindow coordX) P (fun x => coordY (h x) 0) (a + b + c) := by
  intro x y hx hy hxy
  obtain ⟨p, hp, hpn, hperiodX⟩ := periods x hx
  obtain ⟨q, hq, hqn, hperiodY⟩ := periods y hy
  obtain ⟨w, hw, hmissX, hmissY⟩ := exists_common_omitted_word (coordX x) (coordX y)
    hp hq hperiodX hperiodY words distinct (by omega)
  change coordY (h x) 0 = coordY (h y) 0
  rw [intertwines w hw x hx, intertwines w hw y hy]
  apply pushWindow w hw
  exact restrictedWindow (pull w x) (pull w y) (cover w hw x hx hmissX)
    (cover w hw y hy hmissY) (pullWindow w hw x y hxy)

end BrixBruceWordOmission

#print axioms BrixBruceWordOmission.wordAt_mem_periodWords
#print axioms BrixBruceWordOmission.exists_common_omitted_word
#print axioms BrixBruceWordOmission.exists_common_omitted_writer
#print axioms BrixBruceWordOmission.radius_of_writer_cover
