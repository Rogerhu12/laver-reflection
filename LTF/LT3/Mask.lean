import LTF.B.HeadGraph
import LTF.Endpoint.Fixed

/-! A finite elimination of the outer constructors of E. The numeral
component d can be nonstandard. No recursion on d and no claim about
positive universal instances beyond the chosen challenge occurs. -/
namespace LTF.LT3.Mask
open Laver.Arith LTF.A.Model
open LTF.B.HeadCheck (numCons runPair runLit Runs)

set_option maxRecDepth 4096

variable {M : Type} [Ops M]

def one (k : Nat) (x : M) := pair (num k) (pair x (num 0))
def two (k : Nat) (x y : M) := pair (num k) (pair x (pair y (num 0)))

def packed (d : M) :=
  one 2 (two 4 (num 0) (two 3 d (one 2 (num B.embedding.body.code))))

theorem atGoal {n : Nat} (ρ : Fin n → M) (d : Term n) :
    val ρ (B.schemeGoal d) = packed (val ρ d) := rfl

private theorem unaryRun {x z : M} {f : B.Raw.A} {k : Nat}
    (h : Runs (B.Raw.A.tag k [f]) x z) : ∃ y, Runs f x y ∧ z = one k y := by
  obtain ⟨a,b,ha,hb,e⟩ := runPair h
  obtain ⟨y,u,hy,hu,eq⟩ := runPair hb
  exact ⟨y,hy,by rw [e,runLit ha,eq,runLit hu] <;> rfl⟩

private theorem binaryRun {x z : M} {f g : B.Raw.A} {k : Nat}
    (h : Runs (B.Raw.A.tag k [f,g]) x z) :
    ∃ y t, Runs f x y ∧ Runs g x t ∧ z = two k y t := by
  obtain ⟨a,b,ha,hb,e⟩ := runPair h
  obtain ⟨y,u,hy,hu,eq⟩ := runPair hb
  obtain ⟨t,v,ht,hv,ev⟩ := runPair hu
  exact ⟨y,t,hy,ht,by rw [e,runLit ha,eq,ev,runLit hv] <;> rfl⟩

theorem fromCode {m c : M} (h : Runs (B.Raw.instanceCode B.embedding) m c) :
    ∃ d, c = packed d := by
  obtain ⟨u,hu,eq⟩ := unaryRun (k := 2) h
  obtain ⟨i,v,hi,hv,ei⟩ := binaryRun (k := 4) hu
  obtain ⟨d,w,_,hw,ed⟩ := binaryRun (k := 3) hv
  obtain ⟨b,hb,eb⟩ := unaryRun (k := 2) hw
  exact ⟨d,by rw [eq,ei,runLit hi,ed,eb,runLit hb] <;> rfl⟩

structure Rules (p s : M) : Prop where
  mem : ∀ i j e, mark p (two 1 i j) e → ¬ mark s (two 1 i j) e
  neg : ∀ x e, mark p (one 2 x) e → mark p x e ∧ (mark s (one 2 x) e ↔ ¬mark s x e)
  imp : ∀ x y e, mark p (two 3 x y) e → mark p x e ∧ mark p y e ∧
    (mark s (two 3 x y) e ↔ (mark s x e → mark s y e))
  allNeg : ∀ i y e, mark p (two 4 i y) e → ¬mark s (two 4 i y) e →
    ∃ v, mark p y v ∧ ¬mark s y v

def Pos (p s c : M) := ∃ e, mark p c e ∧ mark s c e
def NegAt (p s c : M) := ∃ e, mark p c e ∧ ¬mark s c e
def Seen (p s : M) (f : B.Fm) := Pos p s (num f.code)

namespace Rules
variable {p s : M} (r : Rules p s)
include r

theorem negYes {x : M} (h : Pos p s (one 2 x)) : NegAt p s x := by
  obtain ⟨e,hp,hs⟩ := h
  obtain ⟨hx,t⟩ := r.neg _ e hp
  exact ⟨e,hx,t.mp hs⟩

theorem negNo {x : M} (h : NegAt p s (one 2 x)) : Pos p s x := by
  obtain ⟨e,hp,hs⟩ := h
  obtain ⟨hx,t⟩ := r.neg _ e hp
  exact ⟨e,hx,Classical.byContradiction (fun bad => hs (t.mpr bad))⟩

theorem impNo {x y : M} (h : NegAt p s (two 3 x y)) : Pos p s x ∧ NegAt p s y := by
  obtain ⟨e,hp,hs⟩ := h
  obtain ⟨hx,hy,t⟩ := r.imp _ _ e hp
  exact ⟨⟨e,hx,Classical.byContradiction (fun no => hs (t.mpr (fun g => (no g).elim)))⟩,
    ⟨e,hy,fun g => hs (t.mpr (fun _ => g))⟩⟩

theorem universalNo {i y : M} (h : NegAt p s (two 4 i y)) : NegAt p s y := by
  obtain ⟨e,hp,hs⟩ := h
  exact r.allNeg i y e hp hs

variable [IsPA M]

theorem fromAnd (f g : B.Fm) (h : Seen p s (B.ZFHelpers.andF f g)) :
    Seen p s f ∧ Seen p s g := by
  have eq : (num (B.ZFHelpers.andF f g).code : M) =
      one 2 (two 3 (num f.code) (one 2 (num g.code))) := by
    simp only [B.ZFHelpers.andF, B.Fm.code, B.node, B.encList, id_eq, numCons, one, two]
  unfold Seen at h
  rw [eq] at h
  obtain ⟨a,b⟩ := r.impNo (r.negYes h)
  exact ⟨a,r.negNo b⟩

theorem witness (i : Nat) (f : B.Fm) (h : Seen p s (B.ZFHelpers.exF i f)) :
    Seen p s f := by
  have eq : (num (B.ZFHelpers.exF i f).code : M) =
      one 2 (two 4 (num i) (one 2 (num f.code))) := by
    simp only [B.ZFHelpers.exF, B.Fm.code, B.node, B.encList, id_eq, numCons, one, two]
  unfold Seen at h
  rw [eq] at h
  exact r.negNo (r.universalNo (r.negYes h))

theorem noAtom (i j : Nat) (h : Seen p s (.mem i j)) : False := by
  have eq : (num (B.Fm.mem i j).code : M) = two 1 (num i) (num j) := by
    simp only [B.Fm.code, B.node, B.encList, id_eq, numCons, two]
  unfold Seen at h
  rw [eq] at h
  obtain ⟨e,hp,hs⟩ := h
  exact r.mem _ _ e hp hs

theorem noMatrix (h : Seen p s B.embedding.body) : False := by
  have left := (r.fromAnd _ _ h).2
  have right := r.witness 1 _ left
  have limits := r.witness 2 _ right
  have rest := (r.fromAnd _ _ limits).2
  have above := (r.fromAnd _ _ rest).2
  have order := (r.fromAnd _ _ above).2
  exact r.noAtom 1 2 (r.fromAnd _ _ order).1

theorem noPacked (d : M) (h : Pos p s (packed d)) : False := by
  unfold packed at h
  have inner := r.universalNo (r.negYes h)
  exact r.noMatrix (r.negNo (r.impNo inner).2)

end Rules
end LTF.LT3.Mask
