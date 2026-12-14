import LTF.TOP3.ExpiryLift
import LTF.TOP3.OrbitTwin

/-! A return row applied to the matrix yields two simultaneous
solutions on one prefix. It fixes the original input, even if that
member first became visible in the later domain. -/
namespace LTF.TOP3.Command.Heredity.Expiry
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Relative (Relation Look miss differs same through Seen Scale spanSize)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k u v q x y z n m r l : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M} {C : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}
variable {H L N d a E X f e U R : M} {F G : M → M}
  {A : Prefix (Env.slots (finite g p) d) r}
  {rows : Rows (slots g p) raw} {K : Look (slots g p) raw}
  {c : Chain T h H L X} {J : Scale c.series rows K N}

variable {w : Env.Finite P b} {B : Prefix (Env.slots w d) r}

theorem twoOutputs (b : Rows P raw) (prior : Inherited P raw)
    (l : Relative.Return T h H R j q k F G)
    (hr : le r R) (high : le R H) (o : P.ok (F (num 0)) a)
    (old : (Env.slots w d).ok (F (num 0)) e)
    (hit : Evaluated w raw B G (P.push j a) ((Env.slots w d).push j e) x y)
    (f : Front s h r C) (eq : ∀ i, le i r → C i = T.action q (G i)) :
    Evaluated w raw B C (P.push j a) ((Env.slots w d).push j e) x y ∧
      Evaluated w raw B C (P.push j a) ((Env.slots w d).push j e) x (P.push q y) := by
  have zero := l.edge.src.bound (zero_le _)
  have size := l.edge.dst.bound (zero_le _)
  have extend := le_of_lt (l.edge.before (zero_le _) (zero_le _))
  have input := P.valid o l.prior zero
  have og := P.extend input extend size
  have eu := (Env.slots w d).valid old l.prior zero
  have eg := (Env.slots w d).extend eu extend size
  have source := l.edge.dst.cut high
  have fixed := prior input og hit.1 l.witness.row
  have direct := Evaluated.move b source hr og hit l.row l.low
  have moved := direct.congr ((source.map l.low).cut hr) f
    (fun i u => (eq i u).symm)
  rw [P.fixed input l.witness.row,(Env.slots w d).fixed eu l.witness.row,fixed] at moved
  refine ⟨?_,moved⟩
  obtain ⟨next,g⟩ := l.witness.twin l.edge.src
  have row : Row T h (T.star q q) :=
    ⟨next.small,fun i z => next.fix i (lt_of_lt_of_le z l.edge.dst.start)⟩
  have low : lt (T.action (T.star q q) (G R)) s := by
    rw [g _ (le_refl _)]
    exact l.low
  have other := Evaluated.move b source hr og hit row low
  have read := other.congr ((source.map low).cut hr) f
    (fun i u => (g i (le_trans u hr)).trans (eq i u).symm)
  obtain ⟨_,_,_,_,_,v,z,t,_⟩ := hit
  rw [P.fixed og next,(Env.slots w d).fixed eg next,P.fixed (v.ok z) next,
    P.fixed (v.ok t) next] at read
  exact read

#print axioms twoOutputs
end LTF.TOP3.Command.Heredity.Expiry
