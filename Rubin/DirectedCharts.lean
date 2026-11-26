/-!
The set-level gluing step in Brix--Bruce, Theorem 6.8.

The two covers use the same index system. Local bijections and their forward
compatibility give a global bijection on the covered subsets, with no topology
or continuity assumed. A separate lemma checks compatibility of normalized
marked charts using a reference chart and its faithful shift powers.
-/

namespace Rubin.DirectedCharts

universe u v w

structure Bijection (α : Type u) (β : Type v) where
  forward : α → β
  backward : β → α
  left_inv (a : α) : backward (forward a) = a
  right_inv (b : β) : forward (backward b) = b

def Bijection.symm {α : Type u} {β : Type v} (f : Bijection α β) : Bijection β α where
  forward := f.backward
  backward := f.forward
  left_inv := f.right_inv
  right_inv := f.left_inv

theorem Bijection.forward_injective {α : Type u} {β : Type v} (f : Bijection α β)
    {a a' : α} (h : f.forward a = f.forward a') : a = a' := by
  rw [← f.left_inv a, ← f.left_inv a', h]

structure Cover (ι : Type w) (α : Type u) (Rel : ι → ι → Prop) where
  member : ι → α → Prop
  monotone {i j} (h : Rel i j) {x} : member i x → member j x

variable {ι : Type w} {α : Type u} {β : Type v} {Rel : ι → ι → Prop}

def Cover.Chart (X : Cover ι α Rel) (i : ι) := {x // X.member i x}

def Cover.Covered (X : Cover ι α Rel) := {x // ∃ i, X.member i x}

def Cover.include (X : Cover ι α Rel) {i j : ι} (h : Rel i j) (x : X.Chart i) : X.Chart j :=
  ⟨x.val, X.monotone h x.property⟩

def Cover.intoCovered (X : Cover ι α Rel) {i : ι} (x : X.Chart i) : X.Covered :=
  ⟨x.val, ⟨i, x.property⟩⟩

def IsDirected (Rel : ι → ι → Prop) : Prop :=
  ∀ i j, ∃ k, Rel i k ∧ Rel j k

structure Charts (X : Cover ι α Rel) (Y : Cover ι β Rel) where
  localBij (i : ι) : Bijection (X.Chart i) (Y.Chart i)
  compatible {i j} (h : Rel i j) (x : X.Chart i) :
    (localBij j).forward (X.include h x) = Y.include h ((localBij i).forward x)

variable {X : Cover ι α Rel} {Y : Cover ι β Rel}

def Charts.symm (c : Charts X Y) : Charts Y X where
  localBij i := (c.localBij i).symm
  compatible {i j} h y := by
    apply (c.localBij j).forward_injective
    change (c.localBij j).forward ((c.localBij j).backward (Y.include h y)) =
      (c.localBij j).forward (X.include h ((c.localBij i).backward y))
    rw [(c.localBij j).right_inv, c.compatible, (c.localBij i).right_inv]

noncomputable def Charts.glueForward (c : Charts X Y) (x : X.Covered) : Y.Covered :=
  let i := Classical.choose x.property
  Y.intoCovered ((c.localBij i).forward ⟨x.val, Classical.choose_spec x.property⟩)

theorem Charts.glueForward_on_chart (c : Charts X Y) (directed : IsDirected Rel)
    (i : ι) (x : X.Chart i) :
    c.glueForward (X.intoCovered x) = Y.intoCovered ((c.localBij i).forward x) := by
  let i' := Classical.choose (X.intoCovered x).property
  let x' : X.Chart i' := ⟨x.val, Classical.choose_spec (X.intoCovered x).property⟩
  change Y.intoCovered ((c.localBij i').forward x') = Y.intoCovered ((c.localBij i).forward x)
  obtain ⟨k, h', h⟩ := directed i' i
  have hInputs : X.include h' x' = X.include h x := Subtype.ext rfl
  have hOutputs := congrArg (c.localBij k).forward hInputs
  rw [c.compatible, c.compatible] at hOutputs
  exact Subtype.ext (congrArg (fun y : Y.Chart k => y.val) hOutputs)

/-- A common upper chart makes the local choices independent of the chosen
chart containing a point. Backward compatibility follows from forward
compatibility, and the two resulting maps are inverse. -/
noncomputable def Charts.glue (c : Charts X Y) (directed : IsDirected Rel) :
    Bijection X.Covered Y.Covered where
  forward := c.glueForward
  backward := c.symm.glueForward
  left_inv x := by
    obtain ⟨i, hi⟩ := x.property
    let xi : X.Chart i := ⟨x.val, hi⟩
    have hx : X.intoCovered xi = x := Subtype.ext rfl
    rw [← hx, c.glueForward_on_chart directed, c.symm.glueForward_on_chart directed]
    change X.intoCovered ((c.localBij i).backward ((c.localBij i).forward xi)) = X.intoCovered xi
    rw [(c.localBij i).left_inv]
  right_inv y := by
    obtain ⟨i, hi⟩ := y.property
    let yi : Y.Chart i := ⟨y.val, hi⟩
    have hy : Y.intoCovered yi = y := Subtype.ext rfl
    rw [← hy, c.symm.glueForward_on_chart directed]
    change c.glueForward (X.intoCovered ((c.localBij i).backward yi)) = Y.intoCovered yi
    rw [c.glueForward_on_chart directed, (c.localBij i).right_inv]

theorem Charts.glue_forward_on_chart (c : Charts X Y) (directed : IsDirected Rel)
    (i : ι) (x : X.Chart i) :
    (c.glue directed).forward (X.intoCovered x) = Y.intoCovered ((c.localBij i).forward x) :=
  c.glueForward_on_chart directed i x

theorem Charts.glue_backward_on_chart (c : Charts X Y) (directed : IsDirected Rel)
    (i : ι) (y : Y.Chart i) :
    (c.glue directed).backward (Y.intoCovered y) = X.intoCovered ((c.localBij i).backward y) :=
  c.symm.glueForward_on_chart directed i y

theorem Charts.glue_forward_unique (c : Charts X Y) (directed : IsDirected Rel)
    (f : X.Covered → Y.Covered)
    (agrees : ∀ i (x : X.Chart i), f (X.intoCovered x) = Y.intoCovered ((c.localBij i).forward x)) :
    f = (c.glue directed).forward := by
  funext x
  obtain ⟨i, hi⟩ := x.property
  let xi : X.Chart i := ⟨x.val, hi⟩
  have hx : X.intoCovered xi = x := Subtype.ext rfl
  rw [← hx, agrees, c.glue_forward_on_chart directed]

/-- Two charts normalized to the same reference are compatible if the larger
one admits a restriction and that restriction is unique up to a target shift.
`faithful` means that a shift fixing the entire target reference chart has
exponent zero. These are the marked-chart inputs from Brix--Bruce. -/
theorem compatible_of_reference {r i j : ι} (hi : Rel r i) (hj : Rel r j) (hij : Rel i j)
    (ref : Bijection (X.Chart r) (Y.Chart r))
    (a : Bijection (X.Chart i) (Y.Chart i)) (b : Bijection (X.Chart j) (Y.Chart j))
    (shiftPower : Int → β → β) (shiftZero : ∀ y, shiftPower 0 y = y)
    (faithful : ∀ n, (∀ y : Y.Chart r, shiftPower n y.val = y.val) → n = 0)
    (agreesA : ∀ x : X.Chart r, (a.forward (X.include hi x)).val = (ref.forward x).val)
    (agreesB : ∀ x : X.Chart r, (b.forward (X.include hj x)).val = (ref.forward x).val)
    (restricts : ∃ d : Bijection (X.Chart i) (Y.Chart i),
      (∀ x, b.forward (X.include hij x) = Y.include hij (d.forward x)) ∧
      ∃ n, ∀ x, (d.forward x).val = shiftPower n (a.forward x).val)
    (x : X.Chart i) : b.forward (X.include hij x) = Y.include hij (a.forward x) := by
  obtain ⟨d, hRestrict, n, hShift⟩ := restricts
  have hn : n = 0 := by
    apply faithful
    intro y
    let z := ref.backward y
    have hz : ref.forward z = y := ref.right_inv y
    have hIncludes : X.include hij (X.include hi z) = X.include hj z := Subtype.ext rfl
    have hValue := congrArg Subtype.val (hRestrict (X.include hi z))
    change (b.forward (X.include hij (X.include hi z))).val = (d.forward (X.include hi z)).val at hValue
    rw [hIncludes, agreesB, hShift, agreesA, hz] at hValue
    exact hValue.symm
  have hSame : d.forward x = a.forward x := Subtype.ext (by rw [hShift, hn, shiftZero])
  rw [hRestrict, hSame]

end Rubin.DirectedCharts
