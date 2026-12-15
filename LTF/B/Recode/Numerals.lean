import LTF.B.Recode.Internal

/-! Index-matched numeral rows for the independent checker.
The independent existential of a conjunction has its own syntax tree. -/
namespace LTF.B.Recode
open LTF.A.Model
open Laver.Arith (PA Form)
open Internal (nodeT)
variable {M : Type} [Ops M]

def nmRow (k x p : M) := HeadCheck.three 4 k x p
def notCode (a : M) := HeadCheck.one 2 a
def andCode (a b : M) := notCode (arrow a (notCode b))
def exAnd (x a b : M) := notCode (universal x (notCode (andCode a b)))
def memCode (x y : M) := A.Model.node 1 x (pair y (num 0))
def eqCode (x y : M) := A.Model.node 0 x (pair y (num 0))

def emptyCode (x : M) := universal (num 2) (notCode (memCode (num 2) x))

def succCode (y x : M) :=
  let p := memCode (num 2) x
  let q := arrow (notCode (memCode (num 2) y)) (eqCode (num 2) y)
  universal (num 2) (andCode (arrow p q) (arrow q p))

def nextCode (y x a : M) := exAnd y a (succCode y x)

variable [IsPA M]

private theorem notFormation {k x p a b h : M}
    (e : nmRow k x p = well (arrow a b) h) : False := by
  have bad : (4 : Nat) = 0 := num_inj.mp (pair_inj e).1
  cases bad

theorem readyEmpty {P : M → Prop} {x : M} (hx : lt x (num 2)) :
    Ready P (nmRow (num 0) x (emptyCode x)) := by
  constructor
  · intro ρ B l c i _
    unfold checkRow
    intro _ _ _ _ skip
    apply False.elim
    apply skip
    refine supply (num 0) ?_
    refine supply x ?_
    refine supply (emptyCode x) ?_
    refine combine rfl ?_
    refine combine hx ?_
    intro hn
    exact (hn (combine rfl rfl)).elim
  · intro a b h e
    exact (notFormation e).elim

theorem readyNext {P : M → Prop} {k x y a : M}
    (hx : lt x (num 2)) (xy : add x y = num 1) (prev : P (nmRow k y a)) :
    Ready P (nmRow (S k) x (nextCode y x a)) := by
  constructor
  · intro ρ B l c i move
    obtain ⟨j,hj,dj⟩ := move _ prev
    unfold checkRow
    intro _ _ _ _ skip
    apply False.elim
    apply skip
    refine supply (S k) ?_
    refine supply x ?_
    refine supply (nextCode y x a) ?_
    refine combine rfl ?_
    refine combine hx ?_
    intro _
    refine supply k ?_
    refine supply y ?_
    refine supply a ?_
    refine combine rfl ?_
    refine combine xy ?_
    refine combine ?_ rfl
    refine supply j ?_
    refine combine hj ?_
    writeCertifiedDigit dj
  · intro u v h e
    exact (notFormation e).elim

/-- Both rows of index k are present in a single tape. -/
def NumeralPair (k a b : M) := ∃ B c l, ValidRows Ready B c l ∧
  Seen B c l (nmRow k (num 0) a) ∧ Seen B c l (nmRow k (num 1) b)

theorem pairZero : NumeralPair (num 0 : M) (emptyCode (num 0)) (emptyCode (num 1)) := by
  have nil : ValidRows Ready (num 2 : M) (num 0) (num 0) :=
    fun i hi => False.elim (not_lt_zero i hi)
  obtain ⟨B,c,_,_,da,u,_⟩ := appendRow nil (readyEmpty zero_lt_two)
  obtain ⟨K,t,_,_,db,v,move⟩ := appendRow u (readyEmpty (num_lt.mpr (by decide : 1 < 2)))
  exact ⟨K,t,_,v,move _ ⟨_,lt_succ_self _,da⟩,⟨_,lt_succ_self _,db⟩⟩

theorem pairNext {k a b : M} (src : NumeralPair k a b) :
    NumeralPair (S k) (nextCode (num 1) (num 0) b) (nextCode (num 0) (num 1) a) := by
  obtain ⟨B,c,l,rows,u,v⟩ := src
  obtain ⟨K,t,_,_,da,r,keep⟩ :=
    appendRow rows (readyNext zero_lt_two (zero_add (num 1)) v)
  have one : lt (num 1 : M) (num 2) := num_lt.mpr (by decide)
  obtain ⟨L,s,_,_,db,w,move⟩ :=
    appendRow r (readyNext one (add_zero (num 1)) (keep _ u))
  exact ⟨L,s,_,w,move _ ⟨_,lt_succ_self _,da⟩,⟨_,lt_succ_self _,db⟩⟩

/-- Slots in the body are l,c,B,b,a,k. -/
def numeralPairF : Form 1 :=
  .ex (.ex (.ex (.ex (.ex (.and (rowsF (.var 2) (.var 1) (.var 0))
    (.and (seenF (.var 2) (.var 1) (.var 0) (nodeT 4 [.var 5,.num 0,.var 4]))
      (seenF (.var 2) (.var 1) (.var 0) (nodeT 4 [.var 5,.num 1,.var 3]))))))))

omit [IsPA M] in
theorem satNumerals (k : M) : holds numeralPairF k ↔ ∃ a b, NumeralPair k a b := by
  simp only [holds,numeralPairF,sat_ex,sat_and,satRowsF,satSeenF] <;> rfl

theorem numerals (k : M) : ∃ a b, NumeralPair k a b := by
  apply (satNumerals k).mp
  refine induction_on k (definableHolds numeralPairF) ((satNumerals _).mpr ⟨_,_,pairZero⟩) ?_
  intro j ih
  obtain ⟨a,b,ab⟩ := (satNumerals j).mp ih
  exact (satNumerals _).mpr ⟨_,_,pairNext ab⟩

theorem numeralRowsPA : PA (.all numeralPairF) := by
  apply completeness
  intro D _ _ k
  have e : ext k (M := D) Fin.elim0 = fun _ : Fin 1 => k := by
    funext i
    refine Fin.cases ?_ (fun j => Fin.elim0 j) i
    rfl
  change sat (ext k Fin.elim0) numeralPairF
  rw [e]
  exact (satNumerals k).mpr (numerals k)

#print axioms numeralRowsPA
end LTF.B.Recode
