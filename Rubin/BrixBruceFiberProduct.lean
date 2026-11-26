import Mathlib

/-! Finite directed edge graphs, one-block labels, and periodic collisions. -/
namespace FiberProduct

variable {V E L : Type*}
variable (src dst : E → V) (label : E → L)

def Adj (e f : E) : Prop := dst e = src f

def Path (x : ℤ → E) : Prop := ∀ i, Adj src dst (x i) (x (i+1))

def SameOutput (x y : ℤ → E) : Prop := ∀ i, label (x i) = label (y i)

/-- Edge irreducibility: any edge can be followed by a finite directed walk to
any other edge.  This is the usual strong connectivity on the edge graph. -/
def Irreducible : Prop := ∀ e f : E, ∃ n : ℤ, 0 ≤ n ∧ ∃ c : ℤ → E,
  c 0 = e ∧ c n = f ∧ ∀ i, 0 ≤ i → i < n → Adj src dst (c i) (c (i+1))

/-- A synchronized finite segment whose endpoints agree in the fiber product
can be repeated exactly. -/
theorem repeat_segment (x y : ℤ → E) (n : ℤ) (hn : 0 < n)
    (hx : ∀ i, 0 ≤ i → i < n → Adj src dst (x i) (x (i+1)))
    (hy : ∀ i, 0 ≤ i → i < n → Adj src dst (y i) (y (i+1)))
    (hxx : x n = x 0) (hyy : y n = y 0)
    (hlab : ∀ i, 0 ≤ i → i < n → label (x i) = label (y i))
    (hm : ∃ i, 0 ≤ i ∧ i < n ∧ x i ≠ y i) :
    ∃ p q : ℤ → E, Path src dst p ∧ Path src dst q ∧
      SameOutput label p q ∧ p ≠ q ∧ Function.Periodic p n ∧ Function.Periodic q n := by
  let p : ℤ → E := fun i => x (i % n)
  let q : ℤ → E := fun i => y (i % n)
  have hn0 : n ≠ 0 := by omega
  have bounds (i : ℤ) : 0 ≤ i % n ∧ i % n < n := ⟨Int.emod_nonneg i hn0, Int.emod_lt_of_pos i hn⟩
  have step (i : ℤ) : (i+1) % n = if i % n + 1 = n then 0 else i % n + 1 := by
    have h := bounds i
    rw [Int.add_emod]
    by_cases he : i % n + 1 = n
    · simp [he]
    · have h1 : 1 % n = 1 ∨ n = 1 := by
        by_cases hn1 : n = 1
        · exact Or.inr hn1
        · left; apply Int.emod_eq_of_lt <;> omega
      rcases h1 with h1 | hn1
      · rw [h1, Int.emod_eq_of_lt (by omega) (by omega)]; simp [he]
      · subst n
        simp at he
  have hxp : Path src dst p := by
    intro i
    have hi := bounds i
    have h := hx (i % n) hi.1 hi.2
    change Adj src dst (x (i % n)) (x ((i+1) % n))
    rw [step]
    split_ifs with he
    · have hh : x (i % n + 1) = x 0 := (congrArg x he).trans hxx
      rw [hh] at h; exact h
    · exact h
  have hyp : Path src dst q := by
    intro i
    have hi := bounds i
    have h := hy (i % n) hi.1 hi.2
    change Adj src dst (y (i % n)) (y ((i+1) % n))
    rw [step]
    split_ifs with he
    · have hh : y (i % n + 1) = y 0 := (congrArg y he).trans hyy
      rw [hh] at h; exact h
    · exact h
  refine ⟨p, q, hxp, hyp, ?_, ?_, ?_, ?_⟩
  · intro i; exact hlab _ (bounds i).1 (bounds i).2
  · obtain ⟨i, hi, hin, hm⟩ := hm
    intro he; apply hm
    have := congrFun he i
    simpa [p, q, Int.emod_eq_of_lt hi hin] using this
  · intro i; simp [p]
  · intro i; simp [q]

/-- Repeat a fiber-product segment starting and ending at the same pair of
edges, retaining the mismatch at its first edge. -/
theorem periodic_of_repeated_mismatch (x y : ℤ → E)
    (hx : Path src dst x) (hy : Path src dst y) (hout : SameOutput label x y)
    (a b : ℤ) (hab : a < b) (hxa : x a ≠ y a)
    (hxb : x a = x b) (hyb : y a = y b) :
    ∃ p q : ℤ → E, Path src dst p ∧ Path src dst q ∧
      SameOutput label p q ∧ p ≠ q ∧ ∃ n : ℤ, 0 < n ∧
      Function.Periodic p n ∧ Function.Periodic q n := by
  let n := b - a
  have hn : 0 < n := by dsimp [n]; omega
  obtain ⟨p, q, hp, hq, hs, hne, hpp, hqp⟩ :=
    repeat_segment src dst label (fun i => x (a+i)) (fun i => y (a+i)) n hn
      (by intro i _ _; simpa [add_assoc] using hx (a+i))
      (by intro i _ _; simpa [add_assoc] using hy (a+i))
      (by dsimp [n]; simpa using hxb.symm)
      (by dsimp [n]; simpa using hyb.symm)
      (by intro i _ _; exact hout (a+i))
      ⟨0, by omega, hn, by simpa using hxa⟩
  exact ⟨p, q, hp, hq, hs, hne, n, hn, hpp, hqp⟩

/-- Close a synchronized pair of finite paths between matched edges using one
common return walk. The mismatch lies strictly before the matched right edge. -/
theorem periodic_of_bracketed_mismatch (hconn : Irreducible src dst)
    (x y : ℤ → E) (hx : Path src dst x) (hy : Path src dst y)
    (hout : SameOutput label x y) (a b m : ℤ) (ham : a ≤ m) (hmb : m < b)
    (ha : x a = y a) (hb : x b = y b) (hm : x m ≠ y m) :
    ∃ p q : ℤ → E, Path src dst p ∧ Path src dst q ∧
      SameOutput label p q ∧ p ≠ q ∧ ∃ n : ℤ, 0 < n ∧
      Function.Periodic p n ∧ Function.Periodic q n := by
  obtain ⟨k, hk, c, hc0, hck, hc⟩ := hconn (x b) (x a)
  let d := b-a
  let n := d+k
  have hd : 0 < d := by dsimp [d]; omega
  have hn : 0 < n := by dsimp [n]; omega
  let u : ℤ → E := fun i => if i ≤ d then x (a+i) else c (i-d)
  let v : ℤ → E := fun i => if i ≤ d then y (a+i) else c (i-d)
  have hleft : ∀ i, 0 ≤ i → i < n → Adj src dst (u i) (u (i+1)) := by
    intro i hi hin
    by_cases h : i < d
    · have hi1 : i+1 ≤ d := by omega
      simp only [u, ite_eq_left (by omega : i ≤ d), ite_eq_left hi1]
      simpa [add_assoc] using hx (a+i)
    · by_cases he : i = d
      · subst i
        have hcstep := hc 0 (by omega) (by dsimp [n] at hin; omega)
        have hadd : a+d = b := by dsimp [d]; omega
        simpa [u, hc0, hadd, show ¬ d+1 ≤ d by omega] using hcstep
      · have hlt : d < i := by omega
        have hcstep := hc (i-d) (by omega) (by dsimp [n] at hin; omega)
        simpa [u, show ¬ i ≤ d by omega, show ¬ i+1 ≤ d by omega,
          show i+1-d = i-d+1 by omega] using hcstep
  have hright : ∀ i, 0 ≤ i → i < n → Adj src dst (v i) (v (i+1)) := by
    intro i hi hin
    by_cases h : i < d
    · have hi1 : i+1 ≤ d := by omega
      simp only [v, ite_eq_left (by omega : i ≤ d), ite_eq_left hi1]
      simpa [add_assoc] using hy (a+i)
    · by_cases he : i = d
      · subst i
        have hcstep := hc 0 (by omega) (by dsimp [n] at hin; omega)
        have hadd : a+d = b := by dsimp [d]; omega
        simpa [v, hc0, hadd, hb, show ¬ d+1 ≤ d by omega] using hcstep
      · have hlt : d < i := by omega
        have hcstep := hc (i-d) (by omega) (by dsimp [n] at hin; omega)
        simpa [v, show ¬ i ≤ d by omega, show ¬ i+1 ≤ d by omega,
          show i+1-d = i-d+1 by omega] using hcstep
  have hzero : u 0 = x a := by simp [u, show 0 ≤ d by omega]
  have hzero' : v 0 = y a := by simp [v, show 0 ≤ d by omega]
  have hend : u n = x a := by
    by_cases hk0 : k = 0
    · have hn' : n = d := by dsimp [n]; omega
      have hba : x b = x a := by simpa [hk0, hc0] using hck
      simp [u, hn', show a+d = b by dsimp [d]; omega, hba]
    · have hn' : ¬ n ≤ d := by dsimp [n]; omega
      simp [u, hn', show n-d = k by dsimp [n]; omega, hck]
  have hend' : v n = y a := by
    by_cases hk0 : k = 0
    · have hn' : n = d := by dsimp [n]; omega
      have hba : x b = x a := by simpa [hk0, hc0] using hck
      simp [v, hn', show a+d = b by dsimp [d]; omega, ← hb, hba, ha]
    · have hn' : ¬ n ≤ d := by dsimp [n]; omega
      simp [v, hn', show n-d = k by dsimp [n]; omega, hck, ha]
  obtain ⟨p, q, hp, hq, hs, hne, hpp, hqp⟩ :=
    repeat_segment src dst label u v n hn hleft hright (hend.trans hzero.symm)
      (hend'.trans hzero'.symm)
      (by
        intro i hi hin
        by_cases h : i ≤ d
        · simpa [u, v, h] using hout (a+i)
        · simp [u, v, h])
      ⟨m-a, by omega, by dsimp [n, d]; omega, by
        have hmd : m-a ≤ d := by dsimp [d]; omega
        simpa [u, v, hmd, show a+(m-a)=m by omega] using hm⟩
  exact ⟨p, q, hp, hq, hs, hne, n, hn, hpp, hqp⟩

/-- Finite graph collision theorem. A one-block code on an irreducible finite
edge graph that identifies two distinct bi-infinite paths also identifies two
distinct paths with a common positive period. -/
theorem periodic_collision [Finite E] (hconn : Irreducible src dst)
    (x y : ℤ → E) (hx : Path src dst x) (hy : Path src dst y)
    (hout : SameOutput label x y) (hne : x ≠ y) :
    ∃ p q : ℤ → E, Path src dst p ∧ Path src dst q ∧
      SameOutput label p q ∧ p ≠ q ∧ ∃ n : ℤ, 0 < n ∧
      Function.Periodic p n ∧ Function.Periodic q n := by
  classical
  have hm : ∃ m, x m ≠ y m := by
    by_contra h
    apply hne
    funext i
    by_contra hi
    exact h ⟨i, hi⟩
  let S : Set ℤ := {i | x i ≠ y i}
  by_cases hrep : ∃ a b : ℤ, a < b ∧ a ∈ S ∧
      x a = x b ∧ y a = y b
  · obtain ⟨a, b, hab, ha, hxb, hyb⟩ := hrep
    exact periodic_of_repeated_mismatch src dst label x y hx hy hout a b hab ha hxb hyb
  · have hinj : Set.InjOn (fun i => (x i, y i)) S := by
      intro a ha b hb he
      have hxa : x a = x b := congrArg Prod.fst he
      have hya : y a = y b := congrArg Prod.snd he
      rcases lt_trichotomy a b with hab | hab | hab
      · exact False.elim (hrep ⟨a, b, hab, ha, hxa, hya⟩)
      · exact hab
      · exact False.elim (hrep ⟨b, a, hab, hb, hxa.symm, hya.symm⟩)
    have hfin : S.Finite := Set.Finite.of_injOn (Set.mapsTo_univ _ _) hinj Set.finite_univ
    obtain ⟨lo, hlo⟩ := hfin.bddBelow
    obtain ⟨hi, hhi⟩ := hfin.bddAbove
    obtain ⟨m, hm⟩ := hm
    have hmS : m ∈ S := hm
    have hma : lo ≤ m := hlo hmS
    have hmb : m ≤ hi := hhi hmS
    have ha : x (lo-1) = y (lo-1) := by
      by_contra h
      have hh : lo ≤ lo-1 := hlo h
      omega
    have hb : x (hi+1) = y (hi+1) := by
      by_contra h
      have hh : hi+1 ≤ hi := hhi h
      omega
    exact periodic_of_bracketed_mismatch src dst label hconn x y hx hy hout
      (lo-1) (hi+1) m (by omega) (by omega) ha hb hm

end FiberProduct
