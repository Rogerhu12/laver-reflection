import LTF.EXPORT.TranslationTrace
import LTF.A.DefTerm

/-! Compositional term definitions for the fixed set-theoretic templates.
Each large graph is assembled from named smaller templates, so the PA
definability proofs never unfold an entire arithmetic graph at once. -/
namespace LTF.EXPORT.Translation
open LTF.A.Model
open LTF.B.FromTape
open LTF.B.FromTape.Translate

namespace Polynomial
variable {M : Type} [Ops M] {n : Nat}
variable {x y z f g i : (Fin n → M) → M}

theorem successor (h : DT x) : DT (fun e => S (x e)) :=
  dt_add h (dt_const (num 1))

theorem node (k : Nat) (h : DT x) (j : DT y) :
    DT (fun e => A.Model.node k (x e) (y e)) :=
  dt_pair (dt_const (num k)) (dt_pair h j)

theorem equal (h : DT x) (j : DT y) :
    DT (fun e => Source.equal (x e) (y e)) :=
  dt_pair (dt_const (num 0)) (dt_pair h (dt_pair j (dt_const (num 0))))

theorem member (h : DT x) (j : DT y) :
    DT (fun e => Source.member (x e) (y e)) :=
  dt_pair (dt_const (num 1)) (dt_pair h (dt_pair j (dt_const (num 0))))

theorem neg (h : DT f) : DT (fun e => Source.negS (f e)) :=
  dt_pair (dt_const (num 2)) (dt_pair h (dt_const (num 0)))

theorem imp (h : DT f) (j : DT g) :
    DT (fun e => Source.impS (f e) (g e)) :=
  dt_pair (dt_const (num 3)) (dt_pair h (dt_pair j (dt_const (num 0))))

theorem all (h : DT x) (j : DT f) :
    DT (fun e => Source.allS (x e) (f e)) :=
  dt_pair (dt_const (num 4)) (dt_pair h (dt_pair j (dt_const (num 0))))

theorem conj (h : DT f) (j : DT g) :
    DT (fun e => Source.andS (f e) (g e)) := neg (imp h (neg j))

theorem disj (h : DT f) (j : DT g) :
    DT (fun e => Source.orS (f e) (g e)) := imp (neg h) j

theorem iff (h : DT f) (j : DT g) :
    DT (fun e => Source.iffS (f e) (g e)) := conj (imp h j) (imp j h)

theorem ex (h : DT x) (j : DT f) :
    DT (fun e => Source.exS (x e) (f e)) := neg (all h (neg j))

private def Template (p : (Fin n → M) → Graph.Z M) :=
  ∀ i : (Fin n → M) → M, DT i → DT (fun e => p e (i e))

private theorem eqT (h : DT x) (j : DT y) :
    Template (fun e => Graph.eqZ (x e) (y e)) := fun _ _ => equal h j

private theorem memT (h : DT x) (j : DT y) :
    Template (fun e => Graph.memZ (x e) (y e)) := fun _ _ => member h j

private theorem negT {p : (Fin n → M) → Graph.Z M} (h : Template p) :
    Template (fun e => Graph.notZ (p e)) := fun i di => neg (h i di)

private theorem impT {p q : (Fin n → M) → Graph.Z M}
    (h : Template p) (j : Template q) :
    Template (fun e => Graph.joinZ Source.impS (p e) (q e)) :=
  fun i di => imp (h i di) (j i di)

private theorem andT {p q : (Fin n → M) → Graph.Z M}
    (h : Template p) (j : Template q) :
    Template (fun e => Graph.joinZ Source.andS (p e) (q e)) :=
  fun i di => conj (h i di) (j i di)

private theorem orT {p q : (Fin n → M) → Graph.Z M}
    (h : Template p) (j : Template q) :
    Template (fun e => Graph.joinZ Source.orS (p e) (q e)) :=
  fun i di => disj (h i di) (j i di)

private theorem iffT {p q : (Fin n → M) → Graph.Z M}
    (h : Template p) (j : Template q) :
    Template (fun e => Graph.joinZ Source.iffS (p e) (q e)) :=
  fun i di => iff (h i di) (j i di)

private theorem allT {p : (Fin n → M) → M → Graph.Z M}
    (h : ∀ x : (Fin n → M) → M, DT x → Template (fun e => p e (x e))) :
    Template (fun e => Graph.allZ (p e)) := by
  intro i di
  exact all di (h i di (fun e => S (i e)) (successor di))

private theorem exT {p : (Fin n → M) → M → Graph.Z M}
    (h : ∀ x : (Fin n → M) → M, DT x → Template (fun e => p e (x e))) :
    Template (fun e => Graph.exZ (p e)) := by
  intro i di
  exact ex di (h i di (fun e => S (i e)) (successor di))

private theorem e2T {p : (Fin n → M) → M → M → Graph.Z M}
    (h : ∀ x : (Fin n → M) → M, DT x →
      ∀ y : (Fin n → M) → M, DT y → Template (fun e => p e (x e) (y e))) :
    Template (fun e => Graph.ex₂ (p e)) :=
  exT fun x dx => exT (h x dx)

private theorem e3T {p : (Fin n → M) → M → M → M → Graph.Z M}
    (h : ∀ x : (Fin n → M) → M, DT x →
      ∀ y : (Fin n → M) → M, DT y →
      ∀ z : (Fin n → M) → M, DT z → Template (fun e => p e (x e) (y e) (z e))) :
    Template (fun e => Graph.ex₃ (p e)) :=
  exT fun x dx => e2T (h x dx)

private theorem onT {p : (Fin n → M) → M → Graph.Z M}
    (dx : DT x)
    (h : ∀ y : (Fin n → M) → M, DT y → Template (fun e => p e (y e))) :
    Template (fun e => Graph.onSet (x e) (p e)) :=
  allT fun y dy => impT (memT dy dx) (h y dy)

private theorem inT {p : (Fin n → M) → M → Graph.Z M}
    (dx : DT x)
    (h : ∀ y : (Fin n → M) → M, DT y → Template (fun e => p e (y e))) :
    Template (fun e => Graph.inSet (x e) (p e)) :=
  exT fun y dy => andT (memT dy dx) (h y dy)

private theorem emptyT (dx : DT x) :
    Template (fun e => Graph.emptyZ (x e)) :=
  allT fun y dy => negT (memT dy dx)

private theorem succT (dx : DT x) (dy : DT y) :
    Template (fun e => Graph.succZ (x e) (y e)) :=
  allT fun z dz => iffT (memT dz dy) (orT (memT dz dx) (eqT dz dx))

private theorem pairT (dx : DT x) (dy : DT y) (dz : DT z) :
    Template (fun e => Graph.pairZ (x e) (y e) (z e)) :=
  allT fun a da => iffT (memT da dx) (orT (eqT da dy) (eqT da dz))

private theorem orderedT (dx : DT x) (dy : DT y) (dz : DT z) :
    Template (fun e => Graph.ordered (x e) (y e) (z e)) :=
  e2T fun a da b db => andT (pairT da dy dy)
    (andT (pairT db dy dz) (pairT dx da db))

private theorem atT (dx : DT x) (dy : DT y) (dz : DT z) :
    Template (fun e => Graph.atZ (x e) (y e) (z e)) :=
  inT dx fun a da => orderedT da dy dz

private theorem functionT (dx : DT x) (dy : DT y) :
    Template (fun e => Graph.functionOn (x e) (y e)) :=
  andT
    (onT dx fun a da => inT dy fun b db => exT fun c dc => orderedT da db dc)
    (onT dy fun a da => exT fun b db => andT (atT dx da db)
      (allT fun c dc => impT (atT dx da dc) (eqT db dc)))

private theorem inductiveT (dx : DT x) :
    Template (fun e => Graph.inductiveSet (x e)) :=
  andT (inT dx fun a da => emptyT da)
    (onT dx fun a da => inT dx fun b db => succT da db)

private theorem natT (dx : DT x) :
    Template (fun e => Graph.natZ (x e)) :=
  allT fun a da => impT (inductiveT da) (memT dx da)

private theorem iterateT
    {base : (Fin n → M) → M → Graph.Z M}
    {step : (Fin n → M) → M → M → Graph.Z M}
    (hb : ∀ a : (Fin n → M) → M, DT a → Template (fun e => base e (a e)))
    (hs : ∀ a : (Fin n → M) → M, DT a →
      ∀ b : (Fin n → M) → M, DT b → Template (fun e => step e (a e) (b e)))
    (dy : DT y) (dz : DT z) :
    Template (fun e => Graph.iterateZ (base e) (step e) (y e) (z e)) :=
  e3T fun D dD f df o dO =>
    andT (succT dy dD) (andT (functionT df dD)
    (andT (emptyT dO)
    (andT (exT fun b db => andT (hb b db) (atT df dO db))
    (andT (atT df dy dz)
      (onT dy fun a da => e3T fun j dj u du v dv =>
        andT (succT da dj) (andT (atT df da du)
          (andT (atT df dj dv) (hs u du v dv))))))))

private theorem addT (dx : DT x) (dy : DT y) (dz : DT z) :
    Template (fun e => Graph.addZ (x e) (y e) (z e)) :=
  iterateT (fun a da => eqT dx da) (fun a da b db => succT da db) dy dz

private theorem mulT (dx : DT x) (dy : DT y) (dz : DT z) :
    Template (fun e => Graph.mulZ (x e) (y e) (z e)) :=
  iterateT (fun a da => emptyT da) (fun a da b db => addT da dx db) dy dz

private theorem powT (dx : DT x) (dy : DT y) (dz : DT z) :
    Template (fun e => Graph.powZ (x e) (y e) (z e)) :=
  iterateT (fun a da => exT fun o dO => andT (emptyT dO) (succT dO da))
    (fun a da b db => mulT da dx db) dy dz

theorem empty (dx : DT x) (di : DT i) :
    DT (fun e => Graph.emptyZ (x e) (i e)) := emptyT dx i di

theorem succ (dx : DT x) (dy : DT y) (di : DT i) :
    DT (fun e => Graph.succZ (x e) (y e) (i e)) := succT dx dy i di

theorem natural (dx : DT x) (di : DT i) :
    DT (fun e => Graph.natZ (x e) (i e)) := natT dx i di

theorem addition (dx : DT x) (dy : DT y) (dz : DT z) (di : DT i) :
    DT (fun e => Graph.addZ (x e) (y e) (z e) (i e)) := addT dx dy dz i di

theorem multiplication (dx : DT x) (dy : DT y) (dz : DT z) (di : DT i) :
    DT (fun e => Graph.mulZ (x e) (y e) (z e) (i e)) := mulT dx dy dz i di

theorem exponentiation (dx : DT x) (dy : DT y) (dz : DT z) (di : DT i) :
    DT (fun e => Graph.powZ (x e) (y e) (z e) (i e)) := powT dx dy dz i di

theorem zeroValue (dz : DT z) :
    DT (fun e => Translate.emptyAt (z e)) :=
  all (successor dz) (neg (member (successor dz) dz))

theorem nextValue (dz : DT z) (dg : DT g) :
    DT (fun e => Graph.nextValue (z e) (g e)) :=
  ex (successor dz) (conj dg (succ (successor dz) dz (successor (successor dz))))

private theorem binaryValue {op : M → M → M → Graph.Z M}
    (h : ∀ {x y z i : (Fin n → M) → M}, DT x → DT y → DT z → DT i →
      DT (fun e => op (x e) (y e) (z e) (i e)))
    (dz : DT z) (df : DT f) (dg : DT g) :
    DT (fun e => Graph.binaryValue op (z e) (f e) (g e)) :=
  ex (successor dz) (ex (successor (successor dz)) (conj df (conj dg
    (h (successor dz) (successor (successor dz)) dz (successor (successor (successor dz)))))))

theorem addValue (dz : DT z) (df : DT f) (dg : DT g) :
    DT (fun e => Graph.binaryValue Graph.addZ (z e) (f e) (g e)) :=
  binaryValue addition dz df dg

theorem mulValue (dz : DT z) (df : DT f) (dg : DT g) :
    DT (fun e => Graph.binaryValue Graph.mulZ (z e) (f e) (g e)) :=
  binaryValue multiplication dz df dg

theorem powValue (dz : DT z) (df : DT f) (dg : DT g) :
    DT (fun e => Graph.binaryValue Graph.powZ (z e) (f e) (g e)) :=
  binaryValue exponentiation dz df dg

theorem eqMatrix (dx : DT x) (df : DT f) (dg : DT g) :
    DT (fun e => Translate.atom (x e) (f e) (g e) Source.equal) :=
  ex dx (ex (successor dx) (conj df (conj dg (equal dx (successor dx)))))

theorem ltMatrix (dx : DT x) (df : DT f) (dg : DT g) :
    DT (fun e => Translate.atom (x e) (f e) (g e) Source.member) :=
  ex dx (ex (successor dx) (conj df (conj dg (member dx (successor dx)))))

theorem restrict (dx : DT x) :
    DT (fun e => Graph.restrict (x e)) :=
  conj (natural dx (successor (successor dx))) (member dx (successor dx))

theorem univ (dx : DT x) (df : DT f) (dg : DT g) :
    DT (fun e => Graph.univ (x e) (f e) (g e)) :=
  ex (successor dx) (conj df (all dx (imp (restrict dx) dg)))

theorem exist (dx : DT x) (df : DT f) (dg : DT g) :
    DT (fun e => Graph.exist (x e) (f e) (g e)) :=
  ex (successor dx) (conj df (ex dx (conj (restrict dx) dg)))

theorem binder (dx : DT x) (dg : DT g) :
    DT (fun e => Graph.binder (x e) (g e)) :=
  ex dx (conj (natural dx (successor dx)) dg)

#print axioms exponentiation
#print axioms binder
end Polynomial
end LTF.EXPORT.Translation
