import LTF.TOP2.Table
import LTF.H6.AllWidths
import LTF.H6.Bounded
import LTF.H6.TransferTest

/-!
# Replacing one coordinate in an internal assignment

An assignment is a set of Kuratowski pairs. The quantified clause of
the actual test inspects every graph agreeing away from the binder.
We construct the graph at each new value, identify all graphs passing
the test and verify the same operation on a transported assignment.
-/
namespace LTF.TOP2.Update
open LTF.B.ArithGraph (Entry Pair)
open LTF.H6.FiniteGraph (Maps FunctionOn)
open LTF.H6.Atomic (Transport single)
variable {α : Type} {r : α → α → Prop}

section Graph
variable {n V W s t u i j x y p q e a S : α}

def IsUpdate (r : α → α → Prop) (n V s i y t : α) :=
  Maps r t n V ∧ AgreesOff r i s t ∧ Entry r t i y

def SetExt (r : α → α → Prop) :=
  ∀ {x y}, (∀ z, r z x ↔ r z y) → x = y

theorem pair_unique (ext : SetExt r) (hp : Pair r p i x) (hq : Pair r q i x) :
    p = q := by
  obtain ⟨l,d,hl,hd,hp⟩ := hp
  obtain ⟨l',d',hl',hd',hq⟩ := hq
  have el : l = l' := ext (fun z => (hl z).trans (hl' z).symm)
  have ed : d = d' := ext (fun z => (hd z).trans (hd' z).symm)
  subst l'
  subst d'
  exact ext (fun z => (hp z).trans (hq z).symm)

theorem in_domain (f : FunctionOn r s n) (h : Entry r s i x) : r i n := by
  obtain ⟨w,hw,p⟩ := h
  obtain ⟨j,y,hj,q⟩ := f.1 _ hw
  exact (G.op_unique (r := r) (p := w) (x := i) (y := x) (a := j) (b := y)
    p q).1.symm ▸ hj

theorem read (src : Maps r s n V) (hu : IsUpdate r n V s i y t) :
    Entry r t j x ↔ (j = i ∧ x = y) ∨ (j ≠ i ∧ Entry r s j x) := by
  constructor
  · intro h
    by_cases d : j = i
    · subst j
      exact .inl ⟨rfl,single hu.1.1 i x y h hu.2.2⟩
    · obtain ⟨w,hw,_⟩ := src.1.2 j (in_domain hu.1.1 h)
      have eq := single hu.1.1 j w x (hu.2.1 j w ⟨d,hw⟩) h
      exact .inr ⟨d,eq ▸ hw⟩
  · rintro (⟨rfl,rfl⟩|h)
    · exact hu.2.2
    · exact hu.2.1 _ _ h

private theorem includeGraph (ext : SetExt r) (src : Maps r s n V)
    (ht : IsUpdate r n V s i y t) (hu : IsUpdate r n V s i y u) :
    ∀ z, r z t → r z u := by
  intro z hz
  obtain ⟨j,x,_,p⟩ := ht.1.1.1 z hz
  have h : Entry r u j x := (read src hu).mpr ((read src ht).mp ⟨z,hz,p⟩)
  obtain ⟨w,hw,q⟩ := h
  exact (pair_unique ext q p) ▸ hw

theorem unique (ext : SetExt r) (src : Maps r s n V)
    (ht : IsUpdate r n V s i y t) (hu : IsUpdate r n V s i y u) : t = u :=
  ext (fun z => ⟨includeGraph ext src ht hu z,includeGraph ext src hu ht z⟩)

theorem transport {s' t' : α} (m : Transport r e n s t) (edge : Entry r e x y)
    (hs : IsUpdate r n V s i x s') (ht : IsUpdate r n W t i y t') :
    Transport r e n s' t' := by
  intro j hj
  by_cases d : j = i
  · subst j
    exact ⟨x,y,hs.2.2,ht.2.2,edge⟩
  · obtain ⟨v,w,hv,hw,p⟩ := m j hj
    exact ⟨v,w,hs.2.1 _ _ ⟨d,hv⟩,ht.2.1 _ _ ⟨d,hw⟩,p⟩

theorem allValue_iff (ext : SetExt r) (src : Maps r s n V) (hi : r i n)
    (build : ∀ y, r y V → ∃ t, IsUpdate r n V s i y t) :
    AllValue r n V S s i a ↔ ∀ y, r y V →
      ∃ t, IsUpdate r n V s i y t ∧ Entry r S a t := by
  constructor
  · intro h y hy
    obtain ⟨t,ht⟩ := build y hy
    exact ⟨t,ht,h t ⟨ht.1,ht.2.1⟩⟩
  · rintro h t ⟨m,off⟩
    obtain ⟨y,hyt,_⟩ := m.1.2 _ hi
    obtain ⟨u,hu,q⟩ := h y (m.2 _ _ hyt)
    have eq : u = t := unique ext src hu ⟨m,off,hyt⟩
    exact eq ▸ q

theorem quantified {F : α} (ext : SetExt r) (src : Maps r s n V)
    (table : FullTable r n V F S) (hi : r i n) (ha : r a F)
    (hp : H6.Atomic.Node r 4 p i a)
    (build : ∀ y, r y V → ∃ t, IsUpdate r n V s i y t) :
    Entry r S p s ↔ ∀ y, r y V → ∃ t, IsUpdate r n V s i y t ∧ Entry r S a t :=
  ((table.2 s src).2.2.2.2 i a p ⟨hi,ha,hp⟩).trans (allValue_iff ext src hi build)

/-- Exchange a member of the assignment graph for a new ordered pair.
The removed member can coincide with the inserted one. -/
def Exchange (r : α → α → Prop) (s : α) :=
  ∀ old new, G.Row r (fun w => (r w s ∧ w ≠ old) ∨ w = new)

theorem exchange_of_rows (d : G.Rows r)
    (cut : ∀ z, G.Row r (fun w => r w s ∧ w ≠ z)) : Exchange r s := by
  intro old new
  obtain ⟨b,hb⟩ := cut old
  obtain ⟨c,hc⟩ := d.two new new
  obtain ⟨t,ht⟩ := d.join b c
  exact ⟨t,fun w => (ht w).trans (or_congr (hb w)
    ((hc w).trans ⟨fun e => e.elim id id,Or.inl⟩))⟩

theorem construct (ext : SetExt r) (src : Maps r s n V) (hi : r i n) (hy : r y V)
    (newPair : ∃ q, Pair r q i y) (put : Exchange r s) :
    ∃ t, IsUpdate r n V s i y t := by
  obtain ⟨x,⟨p,_,px⟩,fx⟩ := src.1.2 i hi
  obtain ⟨q,qy⟩ := newPair
  obtain ⟨t,ht⟩ := put p q
  have fresh : Entry r t i y := ⟨q,(ht q).mpr (.inr rfl),qy⟩
  have old : AgreesOff r i s t := by
    rintro j v ⟨d,⟨w,hw,pair⟩⟩
    refine ⟨w,(ht w).mpr (.inl ⟨hw,?_⟩),pair⟩
    intro hwp
    rw [hwp] at pair
    exact d (G.op_unique (r := r) (p := p) (x := j) (y := v) (a := i) (b := x)
      pair px).1
  have decode {j v} (g : Entry r t j v) :
      (j ≠ i ∧ Entry r s j v) ∨ (j = i ∧ v = y) := by
    obtain ⟨w,hw,pair⟩ := g
    rcases (ht w).mp hw with ⟨hw,ne⟩|h
    · have b : Entry r s j v := ⟨w,hw,pair⟩
      refine .inl ⟨?_,b⟩
      intro h
      subst j
      have ev := fx v b
      subst v
      exact ne (pair_unique ext pair px)
    · rw [h] at pair
      exact .inr (G.op_unique (r := r) (p := q) (x := j) (y := v) (a := i) (b := y)
        pair qy)
  refine ⟨t,⟨⟨?_,?_⟩,?_⟩,old,fresh⟩
  · intro w hw
    rcases (ht w).mp hw with ⟨d,_⟩|h
    · exact src.1.1 w d
    · exact ⟨i,y,hi,h.symm ▸ qy⟩
  · intro j hj
    by_cases d : j = i
    · subst j
      exact ⟨y,fresh,fun v hv => ((decode hv).resolve_left (fun k => k.1 rfl)).2.symm⟩
    · obtain ⟨v,ev,fv⟩ := src.1.2 j hj
      exact ⟨v,old j v ⟨d,ev⟩,fun b hb =>
        fv b ((decode hb).resolve_right (fun k => d k.1)).2⟩
  · intro j v g
    rcases decode g with h|⟨_,eq⟩
    · exact src.2 _ _ h.2
    · exact eq.symm ▸ hy

/-- The usual pairing, union and one separation inside the old graph
suffice, at every width where the assignment is given. -/
theorem of_rows (ext : SetExt r) (d : G.Rows r)
    (cut : ∀ z, G.Row r (fun w => r w s ∧ w ≠ z))
    (src : Maps r s n V) (hi : r i n) (hy : r y V) :
    ∃ t, IsUpdate r n V s i y t :=
  construct ext src hi hy (d.op i y) (exchange_of_rows d cut)

end Graph

section Formula
open LTF.B.ArithGraph LTF.B.EmbeddingFormula
open LTF.B.Fm (Holds)
open LTF.H6.FiniteGraph (holds_maps)
variable {θ : Nat → α} {m : Nat}

def updateAt (n V s i y t : Fin m) : Scoped m :=
  conj (mapsTo t n V) (conj (agreesOff i s t) (entry t i y))

theorem holds_updateAt (n V s i y t : Fin m) :
    Holds r θ (updateAt n V s i y t).body ↔
      IsUpdate r (θ n) (θ V) (θ s) (θ i) (θ y) (θ t) := by
  simp only [updateAt,holds_conj,holds_maps,holds_agreesOff,holds_entry,IsUpdate]

def totalAt (n V s i : Fin m) : Scoped m :=
  univ (arr (mem (fresh m) (u V))
    (existsF (updateAt (u₂ n) (u₂ V) (u₂ s) (u₂ i) (u (fresh m)) (fresh (m+1)))))

theorem holds_totalAt (n V s i : Fin m) :
    Holds r θ (totalAt n V s i).body ↔
      ∀ y, r y (θ V) → ∃ t, IsUpdate r (θ n) (θ V) (θ s) (θ i) y t := by
  simp only [totalAt,holds_univ,holds_arr,holds_mem,holds_ex,holds_updateAt,
    u₂,read_new,read_old]

def valueAt (n V S s i a : Fin m) : Scoped m :=
  univ (arr (mem (fresh m) (u V))
    (existsF (conj (updateAt (u₂ n) (u₂ V) (u₂ s) (u₂ i) (u (fresh m)) (fresh (m+1)))
      (entry (u₂ S) (u₂ a) (fresh (m+1))))))

theorem holds_valueAt (n V S s i a : Fin m) :
    Holds r θ (valueAt n V S s i a).body ↔ ∀ y, r y (θ V) →
      ∃ t, IsUpdate r (θ n) (θ V) (θ s) (θ i) y t ∧ Entry r (θ S) (θ a) t := by
  simp only [valueAt,holds_univ,holds_arr,holds_mem,holds_ex,holds_conj,
    holds_updateAt,holds_entry,u₂,read_new,read_old]

/-- The truth relation and subformula are arbitrary parameters. -/
def compareAt (n V s i : Fin m) : Scoped m :=
  let S := u (fresh m)
  let a := fresh (m+1)
  univ (univ (equivF (allValue (u₂ n) (u₂ V) S (u₂ s) (u₂ i) a)
    (valueAt (u₂ n) (u₂ V) S (u₂ s) (u₂ i) a)))

theorem holds_compareAt (n V s i : Fin m) :
    Holds r θ (compareAt n V s i).body ↔
      ∀ S a, AllValue r (θ n) (θ V) S (θ s) (θ i) a ↔
        ∀ y, r y (θ V) →
          ∃ t, IsUpdate r (θ n) (θ V) (θ s) (θ i) y t ∧ Entry r S a t := by
  simp only [compareAt,holds_univ,holds_equiv,holds_allValue,holds_valueAt,
    u₂,read_new,read_old]

def test (n V : Fin m) : Scoped m :=
  let s := u (fresh m)
  let i := fresh (m+1)
  univ (arr (mapsTo (fresh m) (u n) (u V))
    (univ (arr (mem i (u₂ n))
      (conj (totalAt (u₂ n) (u₂ V) s i) (compareAt (u₂ n) (u₂ V) s i)))))

theorem holds_test (n V : Fin m) :
    Holds r θ (test n V).body ↔
      ∀ s, Maps r s (θ n) (θ V) → ∀ i, r i (θ n) →
        (∀ y, r y (θ V) → ∃ t, IsUpdate r (θ n) (θ V) s i y t) ∧
        (∀ S a, AllValue r (θ n) (θ V) S s i a ↔
          ∀ y, r y (θ V) → ∃ t, IsUpdate r (θ n) (θ V) s i y t ∧ Entry r S a t) := by
  simp only [test,holds_univ,holds_arr,holds_maps,holds_mem,holds_conj,
    holds_totalAt,holds_compareAt,u₂,read_new,read_old]

theorem test_of_updates (n V : Fin m) (ext : SetExt r)
    (build : ∀ s, Maps r s (θ n) (θ V) → ∀ i, r i (θ n) →
      ∀ y, r y (θ V) → ∃ t, IsUpdate r (θ n) (θ V) s i y t) :
    Holds r θ (test n V).body := by
  apply (holds_test ..).mpr
  intro s src i hi
  exact ⟨build s src i hi,fun _ _ => allValue_iff ext src hi (build s src i hi)⟩

end Formula

section Internal
open Laver.Arith LTF.A.Model
open LTF.H6 (Obj rel stage)
open LTF.B.ArithGraph (InOmega holds_natural)
variable {M : Type} [Ops M] [IsPA M] {h : M}

/-- The set used to store an assignment at an internal width is finite
in the PA model. This permits an actual member exchange even though the
full set of satisfying pairs need not have a name there. -/
theorem finiteExchange {s : Obj h} (hs : H6.FiniteGraph.FiniteName s.val) :
    Exchange rel s := by
  intro old new
  let Q := fun w => (H6.Names.mem w s.val ∧ ¬ w = old.val) ∨ w = new.val
  have dq : Definable Q := by
    have dm := H6.FiniteGraph.memDef (M := M)
    unfold Q
    definable
  have bound (w) (hw : Q w) : lt w (pair s.val new.val) := by
    rcases hw with ⟨hw,_⟩|e
    · exact lt_trans (H6.FiniteGraph.lessOfFinite s.property hs hw) (fst_lt_pair _ _)
    · rw [e]
      exact snd_lt_pair _ _
  have inside (w) (hw : Q w) : H6.Names.domain w h := by
    rcases hw with ⟨hw,_⟩|e
    · exact H6.Names.initial s.property hw
    · exact e.symm ▸ new.property
  obtain ⟨t,dt,_,row⟩ := H6.FiniteGraph.boundedSet dq bound inside
  have eq (v w : Obj h) : v.val = w.val ↔ v = w :=
    ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩
  exact ⟨⟨t,dt⟩,fun w => (row w.val).trans
    (or_congr (and_congr Iff.rfl (not_congr (eq w old))) (eq w new))⟩

theorem internal {n V s i y : Obj h} (hn : InOmega rel n)
    (src : Maps rel s n V) (hi : rel i n) (hy : rel y V) :
    ∃ t, IsUpdate rel n V s i y t := by
  obtain ⟨k,hk⟩ := (H6.Omega.inOmega n).mp hn
  have eq : n = H6.Omega.numeral h k := Subtype.ext hk
  subst n
  exact construct (fun {_ _} hxy => H6.Semantics.extensional hxy) src hi hy
    (H6.Atomic.makePair _ _) (finiteExchange (H6.Atomic.finiteFunction src.1))

theorem testInternal {m : Nat} {θ : Nat → Obj h} (n V : Fin m)
    (hn : InOmega rel (θ n)) : B.Fm.Holds rel θ (test n V).body :=
  test_of_updates n V (fun {_ _} hxy => H6.Semantics.extensional hxy)
    (fun _ src _ hi _ hy => internal hn src hi hy)

def both : Form 14 := .all (.imp (L1.Top.width H6.a) (.and
  (L1.Top.part H6.a 7 (test 6 3)) (L1.Top.part H6.a 7 (test 6 4))))

/-- On the original six labels and width binder prove the update law
for V and W together. No table, rank or trial premise is used. -/
theorem bothPA : Proof [] (.imp (L1.Top.domain H6.a) both) := by
  apply I.consequence
  intro N _ _ σ _ d z hz
  rw [L1.Top.width,sat_and] at hz
  have typed := hz.1
  rw [L1.Rows.atUn 7,H6.a,H6.Adjacent.high] at typed
  have ok := H6.Atomic.extend (H6.Atomic.labels σ d) (x := z) typed
  let θ := H6.Atomic.objects (by decide : 0 < 7) ok
  have decode (p : B.ArithGraph.Scoped 7) :
      sat (ext z σ) (L1.Top.part H6.a 7 p) ↔ B.Fm.Holds rel θ p.body :=
    H6.Semantics.part stage p _ θ rfl (fun _ => rfl)
  have nat : InOmega rel (θ 6) := (holds_natural (m := 7) (s := θ) 6).mp
    ((decode (B.ArithGraph.natural 6)).mp hz.2)
  rw [sat_and]
  exact ⟨(decode (test 6 3)).mpr (testInternal (θ := θ) (m := 7) 6 3 nat),
    (decode (test 6 4)).mpr (testInternal (θ := θ) (m := 7) 6 4 nat)⟩

end Internal

#print axioms construct
#print axioms transport
#print axioms quantified
#print axioms bothPA

end LTF.TOP2.Update
