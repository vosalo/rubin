import Mathlib

/-! Uniform alternating word width: independent block evaluations and the batch count.
The decomposition into layers and the padding of triples to blocks are not assumed proved here.
-/

namespace FirstOrderAlternatingWidth

/-- Evaluating a word after a homomorphism is the same as mapping its evaluation. -/
theorem eval_map {ι G H : Type*} [Group G] [Group H] (f : G →* H)
    (v : ι → G) (w : FreeGroup ι) :
    FreeGroup.lift (fun x => f (v x)) w = f (FreeGroup.lift v w) := by
  symm
  exact FreeGroup.lift_unique (f.comp (FreeGroup.lift v)) (by intro x; simp)

/-- A word evaluated on a finite family of commuting actions is the ordered-independent
product of the separate evaluations. The actions need not be faithful or isomorphic. -/
theorem eval_commuting_family {ι J G : Type*} [Fintype J] [Group G]
    {H : J → Type*} [∀ j, Group (H j)] (f : ∀ j, H j →* G)
    (hc : Pairwise fun i j => ∀ x y, Commute (f i x) (f j y))
    (v : ∀ j, ι → H j) (w : FreeGroup ι) :
    FreeGroup.lift (fun x => MonoidHom.noncommPiCoprod f hc (fun j => v j x)) w =
      MonoidHom.noncommPiCoprod f hc (fun j => FreeGroup.lift (v j) w) := by
  rw [eval_map]
  congr 1
  funext j
  exact FreeGroup.lift_unique (f := v j) ((Pi.evalMonoidHom H j).comp
    (FreeGroup.lift (fun x j => v j x))) (by intro x; simp)

/-- Extensions by the identity along disjoint embeddings commute. -/
theorem embeddings_commute {A B : Type*} (e f : A ↪ B)
    (h : Disjoint (Set.range e) (Set.range f)) (x y : Equiv.Perm A) :
    Commute (Equiv.Perm.viaEmbeddingHom e x) (Equiv.Perm.viaEmbeddingHom f y) := by
  classical
  apply Equiv.Perm.Disjoint.commute
  intro z
  by_cases hz : z ∈ Set.range e
  · right
    apply Equiv.Perm.viaEmbedding_apply_of_notMem
    exact fun hf => Set.disjoint_left.mp h hz hf
  · left
    exact Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ hz

/-- The concrete block diagonal evaluation: each permutation is extended by the identity
outside its block. The result is one word value, not a product of word values. -/
theorem eval_disjoint_blocks {ι J A B : Type*} [Fintype J]
    (e : J → A ↪ B) (he : Pairwise fun i j => Disjoint (Set.range (e i)) (Set.range (e j)))
    (v : J → ι → Equiv.Perm A) (w : FreeGroup ι) :
    ∃ args : ι → Equiv.Perm B,
      FreeGroup.lift args w =
        MonoidHom.noncommPiCoprod (fun j => Equiv.Perm.viaEmbeddingHom (e j))
          (fun i j hij x y => embeddings_commute (e i) (e j) (he hij) x y)
          (fun j => FreeGroup.lift (v j) w) := by
  let hc : Pairwise fun i j => ∀ x y, Commute
      (Equiv.Perm.viaEmbeddingHom (e i) x) (Equiv.Perm.viaEmbeddingHom (e j) y) :=
    fun i j hij x y => embeddings_commute (e i) (e j) (he hij) x y
  exact ⟨fun x => MonoidHom.noncommPiCoprod
    (fun j => Equiv.Perm.viaEmbeddingHom (e j)) hc (fun j => v j x),
    eval_commuting_family _ hc v w⟩

/-- Extension by identity preserves sign, so it restricts to alternating groups. -/
noncomputable def alternatingBlock {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (e : A ↪ B) :
    alternatingGroup A →* alternatingGroup B := by
  classical
  refine (Equiv.Perm.viaEmbeddingHom e).comp (alternatingGroup A).subtype |>.codRestrict
    (alternatingGroup B) ?_
  intro x
  apply Equiv.Perm.mem_alternatingGroup.mpr
  simp only [MonoidHom.coe_comp, Function.comp_apply, Subgroup.subtype_apply,
    Equiv.Perm.viaEmbeddingHom_apply, Equiv.Perm.viaEmbedding, Equiv.Perm.sign_extendDomain]
  exact Equiv.Perm.mem_alternatingGroup.mp x.property

/-- In particular the single block-diagonal evaluation can be made inside `A_B`.
Each block may have a different local evaluation of the same word. -/
theorem eval_alternating_blocks {ι J A B : Type*} [Fintype J] [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    (e : J → A ↪ B) (he : Pairwise fun i j => Disjoint (Set.range (e i)) (Set.range (e j)))
    (v : J → ι → alternatingGroup A) (w : FreeGroup ι) :
    ∃ args : ι → alternatingGroup B,
      FreeGroup.lift args w =
        MonoidHom.noncommPiCoprod (fun j => alternatingBlock (e j))
          (fun i j hij x y => Subtype.ext (embeddings_commute (e i) (e j)
            (he hij) x.val y.val).eq)
          (fun j => FreeGroup.lift (v j) w) := by
  let hc : Pairwise fun i j => ∀ x y, Commute
      (alternatingBlock (e i) x) (alternatingBlock (e j) y) :=
    fun i j hij x y => Subtype.ext (embeddings_commute (e i) (e j)
      (he hij) x.val y.val).eq
  exact ⟨fun x => MonoidHom.noncommPiCoprod
    (fun j => alternatingBlock (e j)) hc (fun j => v j x),
    eval_commuting_family _ hc v w⟩

/-- `ceil(2d/3)` batches of capacity `floor(N/d)` suffice for at most `N/3`
triples when `d ≤ N`. -/
theorem batch_capacity (d N t : ℕ) (hd : 0 < d) (hN : d ≤ N)
    (ht : 3 * t ≤ N) :
    t ≤ ((2 * d + 2) / 3) * (N / d) := by
  have hq : 1 ≤ N / d := (Nat.le_div_iff_mul_le hd).2 (by simpa using hN)
  have hdiv := Nat.div_add_mod N d
  have hmod := Nat.mod_lt N hd
  have hbdiv := Nat.div_add_mod (2*d+2) 3
  have hbmod := Nat.mod_lt (2*d+2) (by decide : 0 < 3)
  have hb : 2*d ≤ 3*((2*d+2)/3) := by omega
  nlinarith

/-- Every triple index can be encoded by a batch number and a slot number,
with the fixed number of batches and the claimed capacity. This is an actual
partition scheme, independent of the permutation decomposition. -/
theorem batch_assignment (d N t : ℕ) (hd : 0 < d) (hN : d ≤ N)
    (ht : 3 * t ≤ N) :
    ∃ assign : Fin t → Fin ((2*d+2)/3) × Fin (N/d), Function.Injective assign := by
  let q := N / d
  let b := (2*d+2)/3
  have hq : 0 < q := (Nat.le_div_iff_mul_le hd).2 (by simpa [q] using hN)
  have hcap : t ≤ b*q := batch_capacity d N t hd hN ht
  let assign : Fin t → Fin b × Fin q := fun i =>
    (⟨i.val / q, (Nat.div_lt_iff_lt_mul hq).2 (lt_of_lt_of_le i.isLt hcap)⟩,
     ⟨i.val % q, Nat.mod_lt _ hq⟩)
  refine ⟨assign, ?_⟩
  intro i j hij
  apply Fin.ext
  have h1 := congrArg (fun x : Fin b × Fin q => x.1.val) hij
  have h2 := congrArg (fun x : Fin b × Fin q => x.2.val) hij
  dsimp [assign] at h1 h2
  have hi := Nat.div_add_mod i.val q
  have hj := Nat.div_add_mod j.val q
  rw [h1, h2] at hi
  omega

/-- The assignment gives a genuine partition: each triple belongs to exactly
one batch and every batch contains at most `floor(N/d)` triples. -/
theorem batch_partition (d N t : ℕ) (hd : 0 < d) (hN : d ≤ N)
    (ht : 3*t ≤ N) :
    ∃ batch : Fin t → Fin ((2*d+2)/3),
      ∀ j, (Finset.univ.filter (fun i => batch i = j)).card ≤ N/d := by
  classical
  obtain ⟨assign, hinj⟩ := batch_assignment d N t hd hN ht
  refine ⟨fun i => (assign i).1, fun j => ?_⟩
  have hcard := Finset.card_le_card_of_injOn (s := Finset.univ.filter
      (fun i : Fin t => (assign i).1 = j)) (t := (Finset.univ : Finset (Fin (N/d))))
      (fun i => (assign i).2) (by intro i hi; simp) (by
        intro a ha b hb hab
        apply hinj
        apply Prod.ext
        · exact (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm
        · exact hab)
  simpa using hcard

/-- A batch is a product of copies of the same local value on pairwise disjoint
blocks. No existence of such a padding is asserted here. -/
def IsBlockBatch (m N : ℕ) (y : alternatingGroup (Fin (m+1)))
    (g : alternatingGroup (Fin N)) : Prop :=
  ∃ k : ℕ, k ≤ N / (m+1) ∧
    ∃ (e : Fin k → Fin (m+1) ↪ Fin N)
      (he : Pairwise fun i j => Disjoint (Set.range (e i)) (Set.range (e j))),
      g = MonoidHom.noncommPiCoprod (fun j => alternatingBlock (e j))
        (fun i j hij x z => Subtype.ext (embeddings_commute (e i) (e j)
          (he hij) x.val z.val).eq) (fun _ => y)

/-- A padded batch of copies of a prescribed local word value is itself a
single value of the same word in the larger alternating group. -/
theorem block_batch_is_word {ι : Type*} (m N : ℕ)
    (w : FreeGroup ι) (v : ι → alternatingGroup (Fin (m+1)))
    (y : alternatingGroup (Fin (m+1))) (hy : FreeGroup.lift v w = y)
    (g : alternatingGroup (Fin N)) (hg : IsBlockBatch m N y g) :
    ∃ args : ι → alternatingGroup (Fin N), FreeGroup.lift args w = g := by
  obtain ⟨k, _, e, he, rfl⟩ := hg
  obtain ⟨args, hargs⟩ := eval_alternating_blocks e he (fun _ => v) w
  exact ⟨args, by simpa only [hy] using hargs⟩

/-- Disjoint three-cycles really occupy three distinct letters each. -/
theorem disjoint_three_cycles_card (N k : ℕ) (c : Fin k → Equiv.Perm (Fin N))
    (hc : Pairwise fun i j => Equiv.Perm.Disjoint (c i) (c j))
    (hthree : ∀ i, Equiv.Perm.IsThreeCycle (c i)) : 3*k ≤ N := by
  classical
  let S : Fin k → Finset (Fin N) := fun i => (c i).support
  have hd : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint S := by
    intro i _ j _ hij
    exact Equiv.Perm.disjoint_iff_disjoint_support.mp (hc hij)
  have hcard : (Finset.univ.biUnion S).card = 3*k := by
    rw [Finset.card_biUnion hd]
    simp [S, fun i => (hthree i).card_support, Nat.mul_comm]
  have hle := Finset.card_le_univ (Finset.univ.biUnion S)
  simp only [Fintype.card_fin] at hle
  omega

/-- A three-cycle layer, with its disjoint triples indexed explicitly. The
bound `3k ≤ N` follows from disjointness. -/
def IsThreeCycleLayer (N : ℕ) (g : alternatingGroup (Fin N)) : Prop :=
  ∃ k : ℕ, ∃ (c : Fin k → alternatingGroup (Fin N))
    (hc : Pairwise fun i j => Equiv.Perm.Disjoint (c i).val (c j).val),
    (∀ i, Equiv.Perm.IsThreeCycle (c i).val) ∧
      g = Finset.univ.noncommProd c
        (fun _ _ _ _ hij => Subtype.ext (hc hij).commute.eq)

/-- Regroup a finite commuting family by the fibers of any labeling. This
separates regrouping from the geometric padding problem. -/
theorem regroup_fibers {I J G : Type*} [Fintype I] [DecidableEq J] [Group G]
    (v : I → G) (hc : Pairwise fun i j => Commute (v i) (v j))
    (p : I → J) (s : Finset J) :
    ∃ xs : List G, xs.length = s.card ∧
      xs.prod = (Finset.univ.filter (fun i => p i ∈ s)).noncommProd v
        (fun _ _ _ _ hij => hc hij) ∧
      ∀ x ∈ xs, ∃ j ∈ s, x = (Finset.univ.filter (fun i => p i = j)).noncommProd v
        (fun _ _ _ _ hij => hc hij) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨[], by simp, ?_, by simp⟩
    simp
  | @insert a s ha ih =>
    obtain ⟨xs, hlen, hprod, hmem⟩ := ih
    let u := Finset.univ.filter (fun i => p i = a)
    let t := Finset.univ.filter (fun i => p i ∈ s)
    have hdis : Disjoint u t := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      have hxa : p x = a := (Finset.mem_filter.mp hx).2
      have hxs : p x ∈ s := (Finset.mem_filter.mp hy).2
      exact ha (hxa ▸ hxs)
    have hunion : u ∪ t = Finset.univ.filter (fun i => p i ∈ insert a s) := by
      ext x
      simp [u, t, eq_comm]
    refine ⟨u.noncommProd v (fun _ _ _ _ hij => hc hij) :: xs, ?_, ?_, ?_⟩
    · simp [hlen, ha]
    · simp only [List.prod_cons, hprod]
      calc
        _ = (u ∪ t).noncommProd v (fun _ _ _ _ hij => hc hij) :=
          (Finset.noncommProd_union_of_disjoint hdis v _).symm
        _ = _ := Finset.noncommProd_congr hunion (by intro x hx; rfl) _
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨a, Finset.mem_insert_self _ _, rfl⟩
      · obtain ⟨j, hj, h⟩ := hmem x hx
        exact ⟨j, Finset.mem_insert_of_mem hj, h⟩

/-- A product of at most `floor(N/(m+1))` disjoint three-cycles. -/
def IsSmallThreeBatch (m N : ℕ) (a : alternatingGroup (Fin N)) : Prop :=
  ∃ k : ℕ, ∃ (s : Finset (Fin k)), s.card ≤ N/(m+1) ∧
    ∃ (c : Fin k → alternatingGroup (Fin N))
      (hc : Pairwise fun i j => Equiv.Perm.Disjoint (c i).val (c j).val),
      (∀ i ∈ s, Equiv.Perm.IsThreeCycle (c i).val) ∧
      a = s.noncommProd c (fun _ _ _ _ hij => Subtype.ext (hc hij).commute.eq)

/-- A layer splits, with no additional assumptions, into the advertised
number of commuting triple-products, each having the advertised capacity. -/
theorem layer_batches (m N : ℕ) (hN : m+1 ≤ N)
    (z : alternatingGroup (Fin N)) (hz : IsThreeCycleLayer N z) :
    ∃ batches : List (alternatingGroup (Fin N)),
      batches.length ≤ (2*(m+1)+2)/3 ∧ batches.prod = z ∧
      ∀ a ∈ batches, IsSmallThreeBatch m N a := by
  classical
  obtain ⟨k, c, hc, hthree, rfl⟩ := hz
  have hk : 3*k ≤ N := disjoint_three_cycles_card N k (fun i => (c i).val) hc hthree
  obtain ⟨p, hp⟩ := batch_partition (m+1) N k (by omega) hN hk
  let cc : Pairwise fun i j => Commute (c i) (c j) :=
    fun _ _ hij => Subtype.ext (hc hij).commute.eq
  obtain ⟨bs, hlen, hprod, hmem⟩ := regroup_fibers c cc p Finset.univ
  refine ⟨bs, ?_, ?_, ?_⟩
  · simpa using hlen.le
  · simpa using hprod
  · intro a ha
    obtain ⟨j, _, hj⟩ := hmem a ha
    exact ⟨k, Finset.univ.filter (fun i => p i = j), hp j,
      c, hc, (fun i _ => hthree i), hj⟩

/-- Combine bounded layer and padding hypotheses into a bounded list of word
arguments. The only unproved inputs are the six-layer decomposition and the
production of disjoint padded blocks for each layer. See `layer_batches` for the
already verified regrouping and cardinality estimates. -/
theorem conditional_word_width {ι : Type*} (m N : ℕ)
    (w : FreeGroup ι) (v : ι → alternatingGroup (Fin (m+1)))
    (y : alternatingGroup (Fin (m+1))) (hy : FreeGroup.lift v w = y)
    (hdecomp : ∀ g : alternatingGroup (Fin N), ∃ layers : List (alternatingGroup (Fin N)),
      layers.length ≤ 6 ∧ layers.prod = g ∧ ∀ z ∈ layers, IsThreeCycleLayer N z)
    (hpad : ∀ z : alternatingGroup (Fin N), IsThreeCycleLayer N z →
      ∃ batches : List (alternatingGroup (Fin N)),
        batches.length ≤ (2*(m+1)+2)/3 ∧ batches.prod = z ∧
        ∀ a ∈ batches, IsBlockBatch m N y a)
    (g : alternatingGroup (Fin N)) :
    ∃ args : List (ι → alternatingGroup (Fin N)),
      args.length ≤ 6 * ((2*(m+1)+2)/3) ∧
      (args.map (fun a => FreeGroup.lift a w)).prod = g := by
  classical
  let b := (2*(m+1)+2)/3
  have hlist : ∀ layers : List (alternatingGroup (Fin N)),
      (∀ z ∈ layers, IsThreeCycleLayer N z) →
      ∃ args : List (ι → alternatingGroup (Fin N)),
        args.length ≤ layers.length*b ∧
        (args.map (fun a => FreeGroup.lift a w)).prod = layers.prod := by
    intro layers
    induction layers with
    | nil => intro _; exact ⟨[], by simp, by simp⟩
    | cons z zs ih =>
      intro hz
      obtain ⟨bs, hbs, hp, hb⟩ := hpad z (hz z (by simp))
      have hex : ∀ a ∈ bs, ∃ f : ι → alternatingGroup (Fin N), FreeGroup.lift f w = a :=
        fun a ha => block_batch_is_word m N w v y hy a (hb a ha)
      choose f hf using hex
      let fs := bs.attach.map (fun a => f a.val a.property)
      have hfs : fs.map (fun a => FreeGroup.lift a w) = bs := by
        dsimp [fs]
        rw [List.map_map]
        calc
          bs.attach.map ((fun a => FreeGroup.lift a w) ∘ fun a => f a.val a.property) =
              bs.attach.map Subtype.val := by
                apply List.map_congr_left
                intro a _
                exact hf a.val a.property
          _ = bs := List.attach_map_subtype_val bs
      obtain ⟨rest, hr, he⟩ := ih (fun a ha => hz a (by simp [ha]))
      refine ⟨fs ++ rest, ?_, ?_⟩
      · simp only [List.length_append, fs, List.length_map, List.length_attach,
          List.length_cons, Nat.succ_mul]
        dsimp [b] at *
        omega
      · simp only [List.map_append, List.prod_append, hfs, hp, he, List.prod_cons]
  obtain ⟨layers, hl, hp, hz⟩ := hdecomp g
  obtain ⟨args, ha, he⟩ := hlist layers hz
  exact ⟨args, ha.trans (Nat.mul_le_mul_right b hl), he.trans hp⟩

/-- The length bound can be padded with evaluations at the identity, giving a
single literal template with exactly `K` positive copies of the same word. -/
theorem pad_word_template {ι G : Type*} [Group G] (w : FreeGroup ι) (K : ℕ)
    (args : List (ι → G)) (h : args.length ≤ K) :
    ∃ f : Fin K → (ι → G),
      (List.ofFn (fun i => FreeGroup.lift (f i) w)).prod =
        (args.map (fun a => FreeGroup.lift a w)).prod := by
  let padded := args ++ List.replicate (K - args.length) (fun _ : ι => (1 : G))
  have hlen : padded.length = K := by simp [padded, Nat.add_sub_of_le h]
  let f : Fin K → (ι → G) := fun i => padded.get (i.cast hlen.symm)
  refine ⟨f, ?_⟩
  have heq : List.ofFn f = padded := by
    change List.ofFn (fun i => padded.get (i.cast hlen.symm)) = padded
    exact (List.ofFn_congr hlen padded.get).symm.trans (List.ofFn_get padded)
  rw [List.ofFn_comp' f (fun a => FreeGroup.lift a w), heq]
  have hone : FreeGroup.lift (fun _ : ι => (1 : G)) w = 1 := by
    exact (FreeGroup.lift_unique (f := fun _ : ι => (1 : G))
      (1 : FreeGroup ι →* G) (by intro x; simp)).symm
  simp [padded, List.prod_append, hone]

/-- Conditional uniform template over all `N ≥ m+1`: the word and the number
and order of its occurrences do not depend on `N` or on the target. The two
explicit hypotheses are, respectively, the six-layer decomposition and
padding each small batch into disjoint blocks. -/
theorem conditional_uniform_template {ι : Type*} (m : ℕ)
    (w : FreeGroup ι) (v : ι → alternatingGroup (Fin (m+1)))
    (y : alternatingGroup (Fin (m+1))) (hy : FreeGroup.lift v w = y)
    (hdecomp : ∀ N, m+1 ≤ N → ∀ g : alternatingGroup (Fin N),
      ∃ layers : List (alternatingGroup (Fin N)),
        layers.length ≤ 6 ∧ layers.prod = g ∧ ∀ z ∈ layers, IsThreeCycleLayer N z)
    (hpad : ∀ N, m+1 ≤ N → ∀ a : alternatingGroup (Fin N),
      IsSmallThreeBatch m N a → IsBlockBatch m N y a) :
    ∀ N, m+1 ≤ N → ∀ g : alternatingGroup (Fin N),
      ∃ f : Fin (6*((2*(m+1)+2)/3)) → ι → alternatingGroup (Fin N),
        (List.ofFn (fun i => FreeGroup.lift (f i) w)).prod = g := by
  intro N hN g
  obtain ⟨args, hlen, hprod⟩ := conditional_word_width m N w v y hy
    (hdecomp N hN) (by
      intro z hz
      obtain ⟨bs, hlen, hprod, hsmall⟩ := layer_batches m N hN z hz
      exact ⟨bs, hlen, hprod, fun a ha => hpad N hN a (hsmall a ha)⟩) g
  obtain ⟨f, hf⟩ := pad_word_template w _ args hlen
  exact ⟨f, hf.trans hprod⟩

end FirstOrderAlternatingWidth
