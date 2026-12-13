import LTF.B.Classify
import LTF.A.ArithmeticNum
import LTF.H.Rows

/-! Invert each of the seven logical tests in an arbitrary PA model.
Only the arity of the constructor is external. In particular, the result
of substitution and all its inputs remain in the model. -/
namespace LTF.LA2.Checker
open LTF.A.Model
open LTF.B.HeadCheck

variable {M : Type} [Ops M]

abbrev arrow (a b : M) := H.pack 3 [a,b]
abbrev quant (x a : M) := H.pack 4 [x,a]
abbrev equal (x y : M) := H.pack 0 [x,y]
abbrev opposite (a : M) := H.pack 2 [a]

def WF (a : M) := Runs B.Raw.wf a (num 1)
def Safe (x y a : M) := Runs B.Raw.safe (pair x (pair y a)) (num 1)
def Subst (x y a u : M) := Runs B.Raw.subst (pair x (pair y a)) u
def Absent (x a : M) := Runs B.Raw.free (pair x a) (num 0)

inductive Cases : M → M → Prop where
  | k (a b : M) : WF a → WF b →
      Cases (H.pack 0 [a,b]) (arrow a (arrow b a))
  | s (a b c : M) : WF a → WF b → WF c →
      Cases (H.pack 1 [a,b,c]) (arrow (arrow a (arrow b c)) (arrow (arrow a b) (arrow a c)))
  | contra (a b : M) : WF a → WF b →
      Cases (H.pack 2 [a,b]) (arrow (arrow (opposite b) (opposite a)) (arrow a b))
  | inst (x y a u : M) : WF a → Safe x y a → Subst x y a u →
      Cases (H.pack 3 [x,y,a]) (arrow (quant x a) u)
  | dist (x a b : M) : WF a → WF b → Absent x a →
      Cases (H.pack 4 [x,a,b]) (arrow (quant x (arrow a b)) (arrow a (quant x b)))
  | refl (x : M) : Cases (H.pack 5 [x]) (equal x x)
  | repl (x y a u : M) : WF a → Safe x y a → Subst x y a u →
      Cases (H.pack 6 [x,y,a]) (arrow (equal x y) (arrow a u))

private def Reads (f : B.Raw.A) (z u : M) := ∀ t, Runs f z t → t = u

variable {f g j : B.Raw.A} {z a b c u : M} {k : Nat}

private theorem litR (k : Nat) (z : M) : Reads (.lit k) z (num k) := fun _ h => runLit h

private theorem Reads.pairR (p : Reads f z a) (q : Reads g z b) :
    Reads (.pair f g) z (pair a b) := by
  intro t h
  obtain ⟨x,y,hx,hy,e⟩ := runPair h
  rw [e,p _ hx,q _ hy]

private theorem Reads.single (p : Reads f z a) (k : Nat) :
    Reads (.tag k [f]) z (H.pack k [a]) :=
  (litR k z).pairR (p.pairR (litR 0 z))

private theorem Reads.two (p : Reads f z a) (k : Nat) (q : Reads g z b) :
    Reads (.tag k [f,g]) z (H.pack k [a,b]) :=
  (litR k z).pairR (p.pairR (q.pairR (litR 0 z)))

private theorem Reads.triple (p : Reads f z a) (k : Nat) (q : Reads g z b) (r : Reads j z c) :
    Reads (.tag k [f,g,j]) z (H.pack k [a,b,c]) :=
  (litR k z).pairR (p.pairR (q.pairR (r.pairR (litR 0 z))))

private theorem Reads.compR (p : Reads f z a) (h : Runs (.comp g f) z u) : Runs g a u := by
  obtain ⟨x,hx,hy⟩ := runComp h
  rwa [p _ hx] at hy

private theorem secondArg (p : Reads f z a) (h : Runs (.tag k [f,g]) z u) :
    ∃ y, Runs g z y ∧ u = H.pack k [a,y] := by
  obtain ⟨i,t,hi,ht,e⟩ := runPair h
  obtain ⟨x,r,hx,hr,et⟩ := runPair ht
  obtain ⟨y,s,hy,hs,er⟩ := runPair hr
  exact ⟨y,hy,by rw [e,et,er,p _ hx,runLit hi,runLit hs] <;> rfl⟩

variable [IsPA M]

/-- No totality of a subprogram is assumed. In the absence of any
pair decomposition only the zero branch can return a result. -/
private theorem children (p : Reads f z a) :
    (∃ x, Reads f.hd z x) ∧ (∃ y, Reads f.tl z y) := by
  by_cases h : ∃ x y, a = pair x y
  · obtain ⟨x,y,rfl⟩ := h
    exact ⟨⟨x,fun _ v => hdOf p v⟩,⟨y,fun _ v => tlOf p v⟩⟩
  constructor
  · refine ⟨num 0,?_⟩
    intro t v
    obtain ⟨w,hw,⟨_,e⟩|⟨y,e⟩⟩ := runHd v
    · exact e
    · exact (h ⟨t,y,(p w hw).symm.trans e⟩).elim
  · refine ⟨num 0,?_⟩
    intro t v
    obtain ⟨w,hw,⟨_,e⟩|⟨x,e⟩⟩ := runTl v
    · exact e
    · exact (h ⟨x,t,(p w hw).symm.trans e⟩).elim

open LTF.B.Raw.LogicCheck (meet test build isFm implies forallF)

omit [IsPA M] in
private theorem splitJoin (h : Runs (B.Raw.LogicCheck.join f g) z (num 1)) :
    Runs f z (num 1) ∨ Runs g z (num 1) := runEither (a := f) (b := g) h

private theorem splitMeet (h : Runs (meet f g) z (num 1)) :
    Runs f z (num 1) ∧ Runs g z (num 1) := runBoth (a := f) (b := g) h

private theorem testLeft (p : Reads f z a) (h : Runs (test f g) z (num 1)) : Runs g z a := by
  obtain ⟨t,ht,hg⟩ := runEq (a := f) (b := g) h
  rwa [p _ ht] at hg

private theorem equality (p : Reads f z a) (q : Reads g z b)
    (h : Runs (test f g) z (num 1)) : a = b := q _ (testLeft p h)

omit [IsPA M] in
private theorem wfAt (p : Reads f z a) (h : Runs (isFm f) z (num 1)) : WF a :=
  p.compR (g := B.Raw.wf) h

private theorem noFree (p : Reads f z a) (q : Reads g z b)
    (h : Runs (test (.comp B.Raw.free (.pair f g)) (.lit 0)) z (num 1)) :
    Absent a b := by
  obtain ⟨t,ht,hl⟩ := runEq (a := B.Raw.free.comp (.pair f g)) (b := .lit 0) h
  rw [runLit hl] at ht
  exact (p.pairR q).compR ht

private theorem instantiate {o q : M} {O Q : B.Raw.A}
    (po : Reads O z o) (pq : Reads Q z q)
    (p : Reads f z a) (r : Reads g z b) (t : Reads j z c)
    (h : Runs (meet (test O (.tag 3 [f,g,j]))
      (meet (isFm j) (meet (B.Raw.safe.comp (.pair f (.pair g j)))
        (test Q (implies (forallF f j) (B.Raw.subst.comp (.pair f (.pair g j)))))))) z (num 1)) :
    Cases o q := by
  obtain ⟨ho,h⟩ := splitMeet h
  obtain ⟨hc,h⟩ := splitMeet h
  obtain ⟨hs,hq⟩ := splitMeet h
  obtain ⟨v,hv,eq⟩ := secondArg (k := 3) (p.two 4 t) (testLeft pq hq)
  have args := p.pairR (r.pairR t)
  rw [equality po (p.triple 3 r t) ho,eq]
  exact Cases.inst a b c v (wfAt t hc) (args.compR hs) (args.compR hv)

private theorem replaceEq {o q : M} {O Q : B.Raw.A}
    (po : Reads O z o) (pq : Reads Q z q)
    (p : Reads f z a) (r : Reads g z b) (t : Reads j z c)
    (h : Runs (meet (test O (.tag 6 [f,g,j]))
      (meet (isFm j) (meet (B.Raw.safe.comp (.pair f (.pair g j)))
        (test Q (implies (.tag 0 [f,g]) (implies j (B.Raw.subst.comp (.pair f (.pair g j)))))))))
        z (num 1)) :
    Cases o q := by
  obtain ⟨ho,h⟩ := splitMeet h
  obtain ⟨hc,h⟩ := splitMeet h
  obtain ⟨hs,hq⟩ := splitMeet h
  obtain ⟨w,hw,eq⟩ := secondArg (k := 3) (p.two 0 r) (testLeft pq hq)
  obtain ⟨v,hv,ew⟩ := secondArg (k := 3) t hw
  have args := p.pairR (r.pairR t)
  rw [equality po (p.triple 6 r t) ho,eq,ew]
  exact Cases.repl a b c v (wfAt t hc) (args.compR hs) (args.compR hv)

private theorem invert {o q : M} {O Q : B.Raw.A}
    (po : Reads O z o) (pq : Reads Q z q)
    (p : Reads f z a) (r : Reads g z b) (t : Reads j z c)
    (h : Runs (build O Q f g j) z (num 1)) : Cases o q := by
  unfold build at h
  rcases splitJoin h with hk|h
  · obtain ⟨ho,hk⟩ := splitMeet hk
    obtain ⟨hab,hq⟩ := splitMeet hk
    obtain ⟨ha,hb⟩ := splitMeet hab
    rw [equality po (p.two 0 r) ho,equality pq (p.two 3 (r.two 3 p)) hq]
    exact Cases.k a b (wfAt p ha) (wfAt r hb)
  rcases splitJoin h with hs|h
  · obtain ⟨ho,hs⟩ := splitMeet hs
    obtain ⟨hab,hs⟩ := splitMeet hs
    obtain ⟨ha,hb⟩ := splitMeet hab
    obtain ⟨hc,hq⟩ := splitMeet hs
    have left := p.two 3 (r.two 3 t)
    have right := (p.two 3 r).two 3 (p.two 3 t)
    rw [equality po (p.triple 1 r t) ho,equality pq (left.two 3 right) hq]
    exact Cases.s a b c (wfAt p ha) (wfAt r hb) (wfAt t hc)
  rcases splitJoin h with hc|h
  · obtain ⟨ho,hc⟩ := splitMeet hc
    obtain ⟨hab,hq⟩ := splitMeet hc
    obtain ⟨ha,hb⟩ := splitMeet hab
    have left := (r.single 2).two 3 (p.single 2)
    rw [equality po (p.two 2 r) ho,equality pq (left.two 3 (p.two 3 r)) hq]
    exact Cases.contra a b (wfAt p ha) (wfAt r hb)
  rcases splitJoin h with hi|h
  · exact instantiate po pq p r t hi
  rcases splitJoin h with hd|h
  · obtain ⟨ho,hd⟩ := splitMeet hd
    obtain ⟨hb,hd⟩ := splitMeet hd
    obtain ⟨hc,hd⟩ := splitMeet hd
    obtain ⟨hf,hq⟩ := splitMeet hd
    have left := p.two 4 (r.two 3 t)
    have right := r.two 3 (p.two 4 t)
    rw [equality po (p.triple 4 r t) ho,equality pq (left.two 3 right) hq]
    exact Cases.dist a b c (wfAt r hb) (wfAt t hc) (noFree p r hf)
  rcases splitJoin h with hr|hu
  · obtain ⟨ho,hq⟩ := splitMeet hr
    rw [equality po (p.single 5) ho,equality pq (p.two 0 p) hq]
    exact Cases.refl a
  · exact replaceEq po pq p r t hu

/-- The origin, all shared arguments, capture test and substituted body
come from one execution of the actual logical program. -/
theorem splitLogical {o q : M}
    (h : Runs B.Raw.logical (pair o q) (num 1)) : Cases o q := by
  have po : Reads B.Raw.A.id.hd (pair o q) o := fun _ hh => fstOf hh
  have pq : Reads B.Raw.A.id.tl (pair o q) q := fun _ hh => sndOf hh
  obtain ⟨l,hl⟩ := (children po).2
  obtain ⟨⟨a,ha⟩,⟨m,hm⟩⟩ := children hl
  obtain ⟨⟨b,hb⟩,⟨n,hn⟩⟩ := children hm
  obtain ⟨c,hc⟩ := (children hn).1
  exact invert po pq ha hb hc h

end LTF.LA2.Checker
