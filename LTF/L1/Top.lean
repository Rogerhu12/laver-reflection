import LTF.L1.Clock
import LTF.L1.Rows
import LTF.B.Embedding

/-! A fixed finite expansion of the upper matrix in the supplied
quotient. The arithmetic length m occurs only as a free variable.
A local PA formula selects joint witnesses. Each use requires an
existence derivation and all the component proofs at those witnesses. -/
namespace LTF.L1.Top
open Laver.Arith
open LTF.I (Levels Query)
open LTF.I.Lines (Reading)
open LTF.D.Internal.Supply (hide)
open LTF.L1.Rows (rel un)

def raised {n : Nat} (Γ : Context n) : (k : Nat) → Context (n+k)
  | 0 => Γ
  | k+1 => raiseCtx (raised Γ k)

theorem mapHidden {n : Nat} {Γ : Context n} (k : Nat) {p q : Form (n+k)}
    (obtainP : Proof Γ (hide n k p)) (useP : Proof (p :: raised Γ k) q) :
    Proof Γ (hide n k q) := by
  induction k with
  | zero => exact (Proof.intro useP).mp obtainP
  | succ k ih =>
    apply ih (p := .ex p) (q := .ex q) obtainP
    apply Proof.exE (.here _ _)
    apply D.Internal.repack
    apply useP.weak
    intro f hf
    rcases List.mem_cons.mp hf with eq|mem
    · exact List.mem_cons.mpr (.inl eq)
    · exact .tail _ (.tail _ mem)

def member (a : Levels) (j : Nat) (x y : Fin (8+j)) : Form (8+j) :=
  .ex (.and (rel (j+1) a.edge 0 y.succ)
    (.and (un (j+1) a.upper 0) (rel (j+1) a.sim 0 x.succ)))

/-- Only for the fixed set-language templates. The arithmetic scheme
codes in the line checker are not recursed over by this function. -/
def interpret (a : Levels) (j : Nat) (σ : Nat → Fin (8+j)) : B.Fm → Form (8+j)
  | .eq x y => rel j a.sim (σ x) (σ y)
  | .mem x y => member a j (σ x) (σ y)
  | .neg f => .neg (interpret a j σ f)
  | .imp f g => .imp (interpret a j σ f) (interpret a j σ g)
  | .all x f => .all (.imp (un (j+1) a.upper 0)
      (interpret a (j+1) (fun i => if i = x then 0 else (σ i).succ) f))

/-- The first j names were introduced in increasing order. -/
def part (a : Levels) (j : Nat) (p : B.ArithGraph.Scoped j) : Form (8+j) :=
  interpret a j (fun i => ⟨j - 1 - i,by omega⟩) p.body

variable (a : Levels)

/-- h,K are separated by e,W,V,r,l. The terminal digit of h is K.
Zero and every successor are checked in the upper quotient. -/
def first : Form 15 :=
  .ex (.and (I.Trial.read (.var 1) (.num 0) (.var 0))
    (.and (un 8 a.upper 0) (interpret a 8 (fun _ => 0) (B.emptyAt 0))))

def chain : Form 15 :=
  .all (.imp (.lt (.var 0) (.var 8)) (.ex (.ex
    (.and (I.Trial.read (.var 3) (.var 2) (.var 1))
    (.and (I.Trial.read (.var 3) (Laver.Arith.next (.var 2)) (.var 0))
    (.and (un 10 a.upper 1) (.and (un 10 a.upper 0)
      (interpret a 10 (fun i => if i = 0 then 1 else 0) (B.succAt 0 1)))))))))

def name : Form 14 := .ex (.and (I.Trial.read (.var 0) (.var 7) (.var 6))
  (.and (first a) (chain a)))

open LTF.B.EmbeddingFormula

/-- Slots e,W,V,r,l,K,m,t,z,trial,i,d,a,b. Use the represented row W. -/
def domain : Form 14 :=
  .and (un 6 a.upper 5) (.and (un 6 a.upper 4) (.and (un 6 a.upper 3)
    (.and (un 6 a.upper 2) (.and (un 6 a.upper 1) (un 6 a.upper 0)))))

def natK := part a 6 (B.ArithGraph.natural 0)
def leftLimit := part a 6 (limit 1)
def rightLimit := part a 6 (limit 2)
def beyond := part a 6 (aboveOmega 1)
def ordered := member a 6 4 3
def sourceRank := part a 6 (rankStage 1 3)
def targetRank := part a 6 (rankStage 2 4)
def functionGraph := part a 6 (mapsTo 5 3 4)

/-- n is quantified inside PA. The simultaneous language and truth
sets have slots T,S,F,n,e,W,V,r,l,K,... . -/
def width : Form 15 := .and (un 7 a.upper 0) (part a 7 (B.ArithGraph.natural 6))
def typedTables : Form 18 := .and (un 10 a.upper 2)
  (.and (un 10 a.upper 1) (un 10 a.upper 0))
def syntaxSet := part a 10 (language 6 7)
def sourceTable := part a 10 (tarski 6 3 7 8)
def targetTable := part a 10 (tarski 6 4 7 9)
def agrees := part a 10 (agreement 5 6 3 4 7 8 9)

def tables : Form 18 := .and (typedTables a) (.and (syntaxSet a)
  (.and (sourceTable a) (.and (targetTable a) (agrees a))))

def transfer : Form 14 := .all (.imp (width a) (hide 15 3 (tables a)))

def TableProof (Δ : Context 14) : Prop :=
  let Θ := width a :: raiseCtx Δ
  ∃ p : Form 18, Proof Θ (hide 15 3 p) ∧
    let Ξ := p :: raised Θ 3
    Proof Ξ (typedTables a) ∧ Proof Ξ (syntaxSet a) ∧
    Proof Ξ (sourceTable a) ∧ Proof Ξ (targetTable a) ∧ Proof Ξ (agrees a)

theorem elementaryPart {Δ : Context 14} (h : TableProof a Δ) : Proof Δ (transfer a) := by
  obtain ⟨p,choose,types,lang,src,dst,agree⟩ := h
  exact .gen (.intro (mapHidden 3 choose
    (.pair types (.pair lang (.pair src (.pair dst agree))))))

/-- The four extra names in the critical sequence are a0,z,f,D.
The range condition includes the last digit. -/
def typedRun : Form 18 := .and (un 10 a.upper 3) (.and (un 10 a.upper 2)
  (.and (un 10 a.upper 1) (un 10 a.upper 0)))
def successor := part a 10 (B.ArithGraph.successor 0 6)
def sequenceGraph := part a 10 (mapsTo 7 6 1)
def zeroIndex := part a 10 (B.ArithGraph.numeral 0 8)
def initialEntry := part a 10 (B.ArithGraph.entry 7 8 9)
def moved := part a 10 (firstMoved 5 1 9)
def iteration : Form 18 :=
  .all (.imp (un 11 a.upper 0) (.imp (member a 11 0 10) (part a 11 (iterateAt 7 5 10))))

def run : Form 18 :=
  .and (typedRun a) (.and (successor a) (.and (sequenceGraph a) (.and (zeroIndex a)
    (.and (initialEntry a) (.and (moved a) (iteration a))))))

def RunProof (Δ : Context 14) : Prop :=
  ∃ p : Form 18, Proof Δ (hide 14 4 p) ∧
    let Ξ := p :: raised Δ 4
    Proof Ξ (typedRun a) ∧ Proof Ξ (successor a) ∧ Proof Ξ (sequenceGraph a) ∧
    Proof Ξ (zeroIndex a) ∧ Proof Ξ (initialEntry a) ∧ Proof Ξ (moved a) ∧
    Proof Ξ (iteration a)

theorem criticalPart {Δ : Context 14} (h : RunProof a Δ) : Proof Δ (hide 14 4 (run a)) := by
  obtain ⟨p,choose,types,succ,graph,z,entry,move,steps⟩ := h
  exact mapHidden 4 choose (.pair types (.pair succ (.pair graph
    (.pair z (.pair entry (.pair move steps))))))

def body : Form 14 :=
  .and (domain a) (.and (un 6 a.raw 1) (.and (name a) (.and (natK a)
    (.and (leftLimit a) (.and (rightLimit a) (.and (beyond a) (.and (ordered a)
      (.and (sourceRank a) (.and (targetRank a) (.and (functionGraph a)
        (.and (transfer a) (hide 14 4 (run a)))))))))))))

structure Fields (Δ : Context 14) : Prop where
  labels : Proof Δ (domain a)
  boundary : Proof Δ (un 6 a.raw 1)
  history : Proof Δ (name a)
  natural : Proof Δ (natK a)
  left : Proof Δ (leftLimit a)
  right : Proof Δ (rightLimit a)
  omegaBelow : Proof Δ (beyond a)
  order : Proof Δ (ordered a)
  source : Proof Δ (sourceRank a)
  target : Proof Δ (targetRank a)
  maps : Proof Δ (functionGraph a)
  truth : TableProof a Δ
  critical : RunProof a Δ

theorem bodyProof {Δ : Context 14} (f : Fields a Δ) : Proof Δ (body a) :=
  .pair f.labels (.pair f.boundary (.pair f.history (.pair f.natural
    (.pair f.left (.pair f.right (.pair f.omegaBelow (.pair f.order
      (.pair f.source (.pair f.target (.pair f.maps
        (.pair (elementaryPart a f.truth) (criticalPart a f.critical))))))))))))

def Construction (Γ : Context 8) : Prop :=
  ∃ p : Form 14, Proof Γ (hide 8 6 p) ∧ Fields a (p :: raised Γ 6)

theorem realize {Γ : Context 8} (h : Construction a Γ) : Proof Γ (hide 8 6 (body a)) := by
  obtain ⟨p,choose,f⟩ := h
  exact mapHidden 6 choose (bodyProof a f)

theorem top (r : Reading) (q : Query 8)
    (build : Construction a (a.represented :: r.qualified q))
    (window : Proof r.selected Clock.visit)
    (decode : Proof r.selected (.imp (.and Clock.visit (hide 8 6 (body a)))
      (r.level.inst Reading.height))) : r.Top q a :=
  ((decode.more q.law).more a.represented).mp
    (.pair ((window.more q.law).more a.represented) (realize a build))

end LTF.L1.Top
