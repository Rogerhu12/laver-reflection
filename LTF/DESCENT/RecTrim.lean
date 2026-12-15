import LTF.DESCENT.Initial
import LTF.TOP3.Critical

/-! A recursion through a successor has a restriction through its
predecessor. Only the first component of each ordered pair is tested.
The old graph supplies both functionality and the range condition. -/
namespace LTF.DESCENT.Ambient
open LTF.A.Model LTF.B.ArithGraph

private def trimFormula : Scoped 2 :=
  let k := u (fresh 2)
  let y := fresh 3
  existsF (existsF (conj (atMost k (u₂ (1 : Fin 2)))
    (orderedPair (u₂ (0 : Fin 2)) k y)))

private theorem trimFormulaAt {X : Type} {r : X → X → Prop} {θ : Nat → X} :
    B.Fm.Holds r θ trimFormula.body ↔ ∃ k y, AtMost r k (θ 1) ∧ Pair r (θ 0) k y := by
  simp only [trimFormula,holds_ex,holds_conj,holds_atMost,holds_pair,u₂,read_old,read_new]
  <;> rfl

private theorem entryFacts {X : Type} {r : X → X → Prop} {f j k y : X}
    (hf : FiniteFunction r f j) (e : B.ArithGraph.Entry r f k y) : AtMost r k j ∧ InOmega r y := by
  obtain ⟨p,hp,q⟩ := e
  obtain ⟨l,t,hl,ht,s⟩ := hf.1 p hp
  obtain ⟨rfl,rfl⟩ := G.op_unique (r := r) (x := k) (y := y) (p := p) (a := l) (b := t) q s
  exact ⟨hl,ht⟩

variable {M X : Type} [Ops M] [IsPA M] {w : World M X} {x i j u v : X}
  {b : X → X → Prop} {d : X → X → X → Prop}

private theorem trimRepresented (w : World M X) (i : X) :
    w.Represented (fun p => ∃ k y, AtMost w.mem k i ∧ Pair w.mem p k y) := by
  refine ⟨num trimFormula.body.code,w.put (num 0) (num 1) i,num 0,wfNumeral trimFormula.body,?_⟩
  intro p
  rw [World.atSlot,w.standard,w.changeAt,w.changeAt,trimFormulaAt]
  <;> rfl

variable (a : Ambient w)
include a

theorem recTrim (hi : InOmega w.mem i) (s : B.IsSucc w.mem i j)
    (h : RecGraph w.mem b d x j v) : ∃ u, RecGraph w.mem b d x i u ∧ d x u v := by
  obtain ⟨hx,_,f,hf,⟨z,t,hz,et,bt⟩,step,ev⟩ := h
  have ij : w.mem i j := (s i).mpr (Or.inr rfl)
  have zi : AtMost w.mem z i := by
    rcases (entryFacts hf et).1 with l|eq
    · exact (s z).mp l
    have empty : ∀ y, ¬ w.mem y z := hz
    rw [eq] at empty
    exact (empty i ij).elim
  obtain ⟨u,eu,_⟩ := hf.2 i (Or.inl ij)
  obtain ⟨g,hg⟩ := a.cut _ (trimRepresented w i) f
  have back {k y : X} (e : B.ArithGraph.Entry w.mem g k y) : B.ArithGraph.Entry w.mem f k y := by
    obtain ⟨p,hp,q⟩ := e
    exact ⟨p,((hg p).mp hp).1,q⟩
  have keep {k y : X} (l : AtMost w.mem k i) (e : B.ArithGraph.Entry w.mem f k y) :
      B.ArithGraph.Entry w.mem g k y := by
    obtain ⟨p,hp,q⟩ := e
    exact ⟨p,(hg p).mpr ⟨hp,k,y,l,q⟩,q⟩
  have fg : FiniteFunction w.mem g i := by
    constructor
    · intro p hp
      obtain ⟨m,k,y,l,q⟩ := (hg p).mp hp
      have e : B.ArithGraph.Entry w.mem f k y := ⟨p,m,q⟩
      exact ⟨k,y,l,(entryFacts hf e).2,q⟩
    intro k l
    obtain ⟨y,e,uniq⟩ := hf.2 k (Or.inl ((s k).mpr l))
    exact ⟨y,keep l e,fun t r => uniq t (back r)⟩
  refine ⟨u,⟨hx,hi,g,fg,⟨z,t,hz,keep zi et,bt⟩,?_,keep (Or.inr rfl) eu⟩,
    step i ij j s u eu v ev⟩
  intro k l m succ y e t r
  exact step k ((s k).mpr (Or.inl l)) m succ y (back e) t (back r)

#print axioms recTrim
end LTF.DESCENT.Ambient
