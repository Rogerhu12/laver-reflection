import LTF.TOP2.LanguageRawLeast

/-!
# Foundation for Full at a single comparison coordinate

All representatives admitted at this coordinate participate in
the minimum. A member of another grade can be transported to
a raw child before applying minimality.
-/
namespace LTF.TOP3.Command.Heredity.Expiry.Minimum
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Names (Depth)
open LTF.H6.Names (ord bag mem mem_ord mem_bag least)
variable {M : Type} [Ops M] [IsPA M] {s t h b m u v d i j k r x y z a w n : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {p : Env.Finite P b} {D : M → Prop}

variable (G : Graded P raw rank m)
include G

theorem fullLeast {p : Env.Finite P b}
    (dp : Definable D) (ok : ∀ y, D y → P.ok u y)
    (closed : ∀ y z, D y → Full p raw u y z → D z) (hit : D x) :
    ∃ y, D y ∧ ∀ z, presentIn p raw u z y → ¬ D z := by
  obtain ⟨y,h,l⟩ := rawLeast G dp ok hit
  refine ⟨y,h,?_⟩
  rintro z ⟨q,edge,eq⟩ k
  exact l q edge (closed z q k eq)

theorem leastMember (hit : presentIn p raw u x a) :
    ∃ y, presentIn p raw u y a ∧
      ∀ z, presentIn p raw u z y → ¬ presentIn p raw u z a := by
  let D := fun x => presentIn p raw u x a
  have d : Definable D :=
    (presentDef G p).dp (dt_const u) (dt_var 0) (dt_const a)
  refine fullLeast G d ?_ ?_ hit
  · rintro z ⟨_,_,q⟩
    exact q.unpack.2.1
  rintro y z ⟨w,e,f⟩ q
  exact ⟨w,e,Full.chain G (Full.rev G q) f⟩

theorem wellFoundedAt (p : Env.Finite P b) (u x : M) :
    LTF.G.W (presentIn p raw u) x := by
  rintro ⟨a,hit,h⟩
  obtain ⟨y,e,q⟩ := leastMember G hit
  obtain ⟨z,t,f⟩ := h y e
  exact q z f t

theorem actual (base : le h s)
    (hit : presentIn p raw u x a) :
    ∃ w, raw u w a ∧
      ∀ z, presentIn p raw u z w → ¬ presentIn p raw u z a := by
  obtain ⟨y,⟨w,e,q⟩,l⟩ := leastMember G hit
  refine ⟨w,e,?_⟩
  intro z member
  obtain ⟨v,edge,eq⟩ := member
  obtain ⟨j,rawAt,related⟩ := (q.now base).2 v edge
  exact l z ⟨j,rawAt,Full.chain G eq (Full.rev G related)⟩

#print axioms fullLeast
#print axioms leastMember
#print axioms wellFoundedAt
#print axioms actual
end LTF.TOP3.Command.Heredity.Expiry.Minimum
