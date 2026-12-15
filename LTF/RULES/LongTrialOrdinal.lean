import LTF.TOP3.FullSelected

/-! Ordinal labels cannot be identified with their own members by
the actual largest matching relation. This uses two internal minima
on the original coordinates, not an external well-foundedness axiom. -/
namespace LTF.RULES.LongTrial.Guard
open LTF.A.Model LTF.TOP3 LTF.TOP3.Command
open LTF.TOP3.Command.Heredity LTF.TOP3.Command.Heredity.Expiry
open LTF.E.Coded.PAQuery (Table)
open LTF.H6.Names (ord bag mem mem_ord mem_bag comparable)
open LTF.TOP3.Command.Names (Ok Depth Fits)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k u v x y z n m r l : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {g : Graded P raw rank m} {p : Env.Finite P b}

def Collapse (p : Env.Finite P b) (raw : Tri M) (v i k : M) :=
  Ok s v (ord i k) ∧ presentIn p raw v (ord i k) (ord i k)

theorem collapseDef (g : Graded P raw rank m) (p : Env.Finite P b) (v : M) :
    Definable₂ (Collapse p raw v) := by
  unfold Definable₂ Collapse Ok ord
  repeat' first
    | apply (presentDef g p).dp
    | apply app₂ (Names.depthDef v)
    | apply dp_and
    | apply dp_lt
    | apply dt_pair
    | apply dt_mul
    | apply dt_const
    | apply dt_var

variable (G : Graded P raw rank m) (base : le h s)
include G base

theorem noCollapse (i k : M) : ¬ Collapse p raw v i k := by
  intro bad
  let Q := fun a => ∃ b, Collapse p raw v a b
  have dp : Definable Q := by
    unfold Definable Q
    exact dp_ex (app₂ (collapseDef G p v) (dt_var 1) (dt_var 0))
  obtain ⟨a,⟨b,hb⟩,leastA⟩ := H6.Names.least dp i ⟨k,bad⟩
  have dq : Definable (Collapse p raw v a) :=
    app₂ (collapseDef G p v) (dt_const a) (dt_var 0)
  obtain ⟨c,⟨ok,y,edge,eq⟩,leastC⟩ := H6.Names.least dq b hb
  obtain ⟨z,member,same⟩ := (eq.now base).1 y edge
  obtain ⟨old,ltY⟩ := (G.base.entry ok y).mp edge
  obtain ⟨f,t,rfl,less⟩ := mem_ord.mp ltY
  have another : Collapse p raw v f t := ⟨old,z,member,same⟩
  rcases less with small|⟨rfl,small⟩
  · exact leastA f small ⟨t,another⟩
  exact leastC t small another

theorem ordinalRigid (a : Ok s v (ord i k)) (b₁ : Ok s v (ord j l))
    (e : Full p raw v (ord i k) (ord j l)) : ord i k = ord j l := by
  rcases H6.Names.lex i k j l with eq|less|less
  · exact eq
  · exact (noCollapse G base (v := v) (p := p) j l
      ⟨b₁,_,(G.base.entry b₁ _).mpr ⟨a,less⟩,Full.rev G e⟩).elim
  exact (noCollapse G base (v := v) (p := p) i k
    ⟨a,_,(G.base.entry a _).mpr ⟨b₁,less⟩,e⟩).elim

#print axioms noCollapse
#print axioms ordinalRigid
end LTF.RULES.LongTrial.Guard
