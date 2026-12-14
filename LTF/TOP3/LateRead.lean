import LTF.TOP3.LateTurn
import LTF.TOP3.OrbitCoordinate

/-! The vertices are actual row images of the same initial column.
The edge predicate is read at the specified prefix, without any
uniform choice of a witness row over the prefix. -/
namespace LTF.TOP3.Command.Late
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h H l X K i j r q : M}
    {T : Table s t} {L : Series T h H l}

noncomputable def vertex (L : Series T h H l) (j : M) :=
  image T j (L.col (num 0))

def Link (L : Series T h H l) (K i j : M) :=
  Row T h i ∧ Row T h j ∧ Edge T h K (vertex L i) (vertex L j)

private def stepData (L : Series T h H l) (i j r q : M) :=
  (∃ x, Coord L (num 0) i (num 0) x ∧ lt q (pow (num 2) s) ∧
    ∀ z, lt z x → ActionAt T q z z) ∧
  (∀ k, le k r → ∃ x y, Coord L (num 0) i k x ∧
    Coord L (num 0) j k y ∧ ActionAt T q x y) ∧
  ∃ x y z, Coord L (num 0) j r x ∧ Coord L (num 0) j (S r) y ∧
    ActionAt T q x z ∧ le z y

private theorem stepRead (a : Row T h i) (b : Row T h j) :
    stepData L i j r q ↔ Witness T r (vertex L i) (vertex L j) q := by
  constructor
  · rintro ⟨⟨_,⟨_,rfl⟩,small,fix⟩,moves,_,_,_,⟨_,rfl⟩,⟨_,rfl⟩,⟨_,rfl⟩,last⟩
    refine ⟨⟨small,fun k e => (fix k e).2⟩,?_,last⟩
    intro k e
    obtain ⟨_,_,⟨_,rfl⟩,⟨_,rfl⟩,ans⟩ := moves k e
    exact ans.2
  · intro w
    refine ⟨⟨_,⟨a.small,rfl⟩,w.row.small,?_⟩,?_,_,_,_,⟨b.small,rfl⟩,⟨b.small,rfl⟩,
      ⟨w.row.small,rfl⟩,w.guard⟩
    · exact fun z e => ⟨w.row.small,w.row.fix z e⟩
    exact fun k e => ⟨_,_,⟨a.small,rfl⟩,⟨b.small,rfl⟩,w.row.small,w.agree k e⟩

private def data (L : Series T h H l) (K i j : M) :=
  Row T h i ∧ Row T h j ∧
    (∃ x y z, Coord L (num 0) i K x ∧ Coord L (num 0) j (num 0) y ∧
      Coord L (num 0) j K z ∧ lt x y ∧ lt z s) ∧
    ∀ r, lt r K → ∃ q, stepData L i j r q

private theorem decode (k : le K H) : Link L K i j ↔ data L K i j := by
  constructor
  · rintro ⟨a,b,e⟩
    refine ⟨a,b,⟨_,_,_,⟨a.small,rfl⟩,⟨b.small,rfl⟩,⟨b.small,rfl⟩,e.sep,e.dst.top⟩,?_⟩
    intro r hr
    obtain ⟨q,w⟩ := e.atPos r hr
    exact ⟨q,(stepRead a b).mpr w⟩
  rintro ⟨a,b,⟨_,_,_,⟨_,rfl⟩,⟨_,rfl⟩,⟨_,rfl⟩,sep,top⟩,raw⟩
  have f := (L.front _ (zero_le l)).cut k
  have dst := f.map (j := j) top
  have src := f.map (j := i) (lt_trans sep (dst.bound (zero_le _)))
  refine ⟨a,b,src,dst,sep,?_⟩
  intro r hr
  obtain ⟨q,w⟩ := raw r hr
  exact ⟨q,(stepRead a b).mp w⟩

theorem linkDef (c : Chain T h H l X) :
    Definable₄ (fun k i j (_ : M) => le k H ∧ Link c.series k i j) := by
  have eq (k i j : M) : (le k H ∧ Link c.series k i j) ↔
      (le k H ∧ data c.series k i j) :=
    ⟨fun p => ⟨p.1,(decode p.1).mp p.2⟩,fun p => ⟨p.1,(decode p.1).mpr p.2⟩⟩
  unfold Definable₄
  simp only [eq]
  unfold data stepData le
  repeat' first
    | apply app₄ (coordDef c)
    | apply dpActionAt
    | apply dpRow
    | apply dp_imp
    | apply dp_all
    | apply dp_ex
    | apply dp_and
    | apply dp_lt
    | apply dp_or
    | apply dp_eq
    | apply dt_pair
    | apply dt_mul
    | apply dt_add
    | apply dt_pow
    | apply dt_var
    | apply dt_const

theorem dpLink (c : Chain T h H l X) {n : Nat} {f g p : (Fin n → M) → M}
    (df : DT f) (dg : DT g) (dp : DT p) :
    DP (fun e => le (f e) H ∧ Link c.series (f e) (g e) (p e)) :=
  app₄ (f := f) (g := g) (h := p) (l := p)
    (R := fun k i j (_ : M) => le k H ∧ Link c.series k i j) (linkDef c) df dg dp dp

#print axioms linkDef
end LTF.TOP3.Command.Late
