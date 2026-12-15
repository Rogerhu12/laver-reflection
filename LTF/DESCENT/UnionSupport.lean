import LTF.DESCENT.UnionRows

/-! A return row fixes every raw grandchild, even when the intermediate
member only became available at a later coordinate. In the new layers
this uses finite support. At grade zero, a newly visible ordinal can
have a large second index, but its first index and those of its
predecessors remain below the original support. -/
namespace LTF.DESCENT.Flat
open LTF.A.Model LTF.LA2.Checker
open LTF.TOP3.Command
open LTF.TOP3.Command.Heredity hiding Assign finite
open LTF.TOP3.Command.Heredity.Expiry
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k v q d H X e a x y z n m r l : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}
  {c : Chain T h H l X} {hi : lt d H}
  {w u o : Assign c g p d}

open LTF.H6.Names (mem mem_ord)

theorem baseFixed (ok : Names.Ok s i a) (outer : mem x a) (inner : mem z x)
    (row : Row T i q) : Names.push s t q z = z := by
  rcases Names.supported ok outer with old | ⟨r,k,rfl,low⟩
  · exact Names.memberFixed old inner row
  obtain ⟨j,n,rfl,lt⟩ := mem_ord.mp inner
  have l : le j r := Or.elim lt Or.inl (fun e => Or.inr e.1)
  have small := lt_of_le_of_lt l low
  have bnd := lt_trans small ok.1
  exact Names.push_eq (Names.ordMove ((T.graph row.small _ _).mpr
    ⟨bnd,bnd,row.fix j small⟩) n)

theorem fixedTwo (g : Graded P raw rank s)
    (old : P.ok i a) (now : P.ok v a) (hit : two raw v z a)
    (row : Row T i q) (active : Row T h q) (lim : lt (T.action q v) s) :
    P.push q z = z := by
  obtain ⟨x,first,second⟩ := hit
  rcases zero_le (rank a) with pos|zero
  · obtain ⟨r,l,supp⟩ := g.finiteSupport old pos
    have fix : Row T r q := ⟨row.small,fun j t => row.fix j (lt_trans t l)⟩
    exact g.context.prior (supp v x now first) (g.context.rows.member now first) second fix
  have ground := g.base.first.mp ⟨old,zero.symm⟩
  have one := (g.base.entry (g.base.first.mp ⟨now,zero.symm⟩) x).mp first
  have next := (g.base.entry one.1 z).mp second
  exact (g.base.step next.1 active lim).trans (baseFixed ground one.2 next.2 row)

theorem matchTwo (g : Graded P raw rank s) (base : le h s)
    (first : presentIn p raw i x a) (second : presentIn p raw i z x) :
    ∃ n, two raw i n a ∧ Full p raw i z n := by
  obtain ⟨y,hx,eq⟩ := first
  obtain ⟨m,hy,r⟩ := second
  obtain ⟨n,hz,f⟩ := (eq.now base).1 m hy
  exact ⟨n,⟨y,hx,hz⟩,Full.chain g r f⟩

#print axioms fixedTwo
#print axioms matchTwo
end LTF.DESCENT.Flat
