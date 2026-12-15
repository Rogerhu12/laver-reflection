import LTF.CHOICE.Scope
import LTF.CHOICE.TapeGround
import LTF.CHOICE.Iterate

/-! Close a set under membership using the unique layers on a cut of
an inductive set. The cut records exactly the indices for which one
layer exists uniquely. Replacement on that cut suffices. -/
namespace LTF.CHOICE.Henkin.ZFData
open G Poset
variable {X : Type} {r : X → X → Prop}
variable {x y a b i j z t f g : X}

def UnionOf (r : X → X → Prop) (a b : X) := ∀ z, r z b ↔ ∃ u, r u a ∧ r z u

theorem unionPure : Binary r (UnionOf r) := by
  intro Γ instScope a b ha hb
  unfold UnionOf
  apply TypedPure.all
  apply TypedPure.iff' (.mem .top (.wk hb))
  apply TypedPure.ex
  exact .both (.mem .top (.wk (.wk ha))) (.mem (.wk .top) .top)

def Run (r : X → X → Prop) (x f : X) :=
  ∀ i a, Reads r f i a → (EmptyAt r i ∧ Double r x x a) ∨
    ∃ j b, G.Next r j i ∧ Reads r f j b ∧ UnionOf r b a

def Layer (r : X → X → Prop) (x i a : X) := ∃ f, Run r x f ∧ Reads r f i a
def Good (r : X → X → Prop) (x i : X) :=
  ∃ a, Layer r x i a ∧ ∀ b, Layer r x i b → b = a

theorem runPure (x : X) : Unary r (Run r x) := by
  intro Γ instScope f hf
  unfold Run
  apply TypedPure.all
  apply TypedPure.all
  apply TypedPure.imp (TypedPure.reads (.wk (.wk hf)) (.wk .top) .top)
  apply TypedPure.either (.both (Arithmetic.emptyDef (.wk .top))
    (TypedPure.double (.param x) (.param x) .top))
  apply TypedPure.ex
  apply TypedPure.ex
  exact .both (Arithmetic.nextDef (.wk .top) (.wk (.wk (.wk .top))))
    (.both (TypedPure.reads (.wk (.wk (.wk (.wk hf)))) (.wk .top) .top)
      (unionPure .top (.wk (.wk .top))))

theorem layerPure (x : X) : Binary r (Layer r x) := by
  intro Γ instScope i a hi ha
  unfold Layer
  apply TypedPure.ex
  exact .both (runPure x .top) (TypedPure.reads .top (.wk hi) (.wk ha))

theorem goodPure (x : X) : TypedPure r id (Good r x) := by
  unfold Good
  apply TypedPure.ex
  apply TypedPure.both (layerPure x (.wk .root) .top)
  apply TypedPure.all
  exact .imp (layerPure x (.wk (.wk .root)) .top) (.eq .top (.wk .top))

variable (D : ZFData r)
include D

theorem op (x y : X) : ∃ p, OP r x y p := by
  obtain ⟨a,h⟩ := D.pair x x
  obtain ⟨b,k⟩ := D.pair x y
  obtain ⟨p,u⟩ := D.pair a b
  exact ⟨p,a,b,h,k,u⟩

theorem insert (x y : X) : ∃ p, ∀ z, r z p ↔ r z x ∨ z = y := by
  obtain ⟨a,h⟩ := D.pair y y
  obtain ⟨p,k⟩ := D.join x a
  exact ⟨p,fun z => (k z).trans (or_congr Iff.rfl
    ((h z).trans ⟨fun g => g.elim id id,Or.inl⟩))⟩

theorem append (f i a : X) :
    ∃ g, Reads r g i a ∧ ∀ j b, Reads r g j b ↔ Reads r f j b ∨ (j = i ∧ b = a) := by
  obtain ⟨p,h⟩ := D.op i a
  obtain ⟨g,k⟩ := D.insert f p
  have new : Reads r g i a := ⟨p,(k p).mpr (.inr rfl),h⟩
  refine ⟨g,new,?_⟩
  intro j b
  constructor
  · rintro ⟨u,m,t⟩
    rcases (k u).mp m with old | rfl
    · exact .inl ⟨u,old,t⟩
    exact .inr (op_unique t h)
  rintro (⟨u,m,t⟩|⟨rfl,rfl⟩)
  · exact ⟨u,(k u).mpr (.inl m),t⟩
  exact new

theorem asymm (l : r x y) : ¬ r y x := by
  intro m
  obtain ⟨p,h⟩ := D.pair x y
  obtain ⟨z,g,d⟩ := D.foundation p ⟨x,(h x).mpr (.inl rfl)⟩
  rcases (h z).mp g with rfl | rfl
  · exact d _ m ((h _).mpr (.inr rfl))
  exact d _ l ((h _).mpr (.inl rfl))

theorem cancel (u : G.Next r i j) (v : G.Next r z j) : i = z := by
  rcases (v i).mp ((u i).mpr (.inr rfl)) with l | l
  · rcases (u z).mp ((v z).mpr (.inr rfl)) with g | g
    · exact (D.asymm l g).elim
    exact g.symm
  exact l

theorem start (x : X) (e : EmptyAt r i) (h : Double r x x a) : Layer r x i a := by
  obtain ⟨f,k,w⟩ := D.append i i a
  refine ⟨f,?_,k⟩
  intro j b d
  rcases (w _ _).mp d with ⟨p,m,_⟩ | ⟨rfl,rfl⟩
  · exact (e _ m).elim
  exact .inl ⟨e,h⟩

theorem advance (l : Layer r x i a) (u : G.Next r i j) (v : UnionOf r a b) :
    Layer r x j b := by
  obtain ⟨f,h,t⟩ := l
  obtain ⟨g,k,w⟩ := D.append f j b
  have old : ∀ m n, Reads r f m n → Reads r g m n := fun m n d => (w m n).mpr (.inl d)
  refine ⟨g,?_,k⟩
  intro m n hit
  rcases (w m n).mp hit with d | ⟨rfl,rfl⟩
  · rcases h _ _ d with e | ⟨l,z,next,read,union⟩
    · exact .inl e
    exact .inr ⟨l,z,next,old _ _ read,union⟩
  exact .inr ⟨i,a,u,old _ _ t,v⟩

theorem initialGood (x : X) (e : EmptyAt r i) : Good r x i := by
  obtain ⟨a,h⟩ := D.pair x x
  refine ⟨a,D.start x e h,?_⟩
  rintro b ⟨f,t,m⟩
  rcases t _ _ m with ⟨_,g⟩ | ⟨j,_,u,_⟩
  · exact D.ext b a (fun z => (g z).trans (h z).symm)
  exact (e j ((u j).mpr (.inr rfl))).elim

theorem nextGood (l : Good r x i) (u : G.Next r i j) : Good r x j := by
  obtain ⟨a,h,k⟩ := l
  obtain ⟨b,v⟩ := D.union a
  refine ⟨b,D.advance h u v,?_⟩
  rintro c ⟨f,t,m⟩
  rcases t _ _ m with ⟨e,_⟩ | ⟨n,y,g,rq,cover⟩
  · exact (e i ((u i).mpr (.inr rfl))).elim
  have same := D.cancel u g
  subst n
  have eq := k y ⟨f,t,rq⟩
  subst y
  exact D.ext c b (fun z => (cover z).trans (v z).symm)

theorem cover (x : X) : ∃ t, r x t ∧ G.Closed r t := by
  obtain ⟨t,⟨i,hi,empty⟩,succ⟩ := D.infinity
  obtain ⟨cut,ok⟩ := D.sep _ (goodPure x) t
  obtain ⟨box,h⟩ := D.repl _ (layerPure x) cut (fun n hn => ((ok n).mp hn).2)
  obtain ⟨u,g⟩ := D.union box
  refine ⟨u,?_,?_⟩
  · obtain ⟨a,l⟩ := D.pair x x
    have ci := (ok i).mpr ⟨hi,D.initialGood x empty⟩
    exact (g _).mpr ⟨a,(h a).mpr ⟨i,ci,D.start x empty l⟩,(l x).mpr (.inl rfl)⟩
  intro z hz y hy
  obtain ⟨a,ha,m⟩ := (g z).mp hz
  obtain ⟨n,mn,d⟩ := (h _).mp ha
  obtain ⟨nt,k⟩ := (ok n).mp mn
  obtain ⟨j,mj,w⟩ := succ n nt
  obtain ⟨b,v⟩ := D.union a
  have cj := (ok j).mpr ⟨mj,D.nextGood k w⟩
  exact (g y).mpr ⟨b,(h b).mpr ⟨j,cj,D.advance d w v⟩,(v y).mpr ⟨z,m,hy⟩⟩

theorem sets : Collapse.Sets r :=
  ⟨⟨D.pair,D.join,D.cover,D.box⟩,D.sep,D.ext,D.foundation,D.union,D.power⟩

#print axioms sets
end LTF.CHOICE.Henkin.ZFData
