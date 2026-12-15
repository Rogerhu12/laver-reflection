import LTF.TOP3.Bounds
import LTF.G.Graph

/-!
# The shift on a bounded graph

The outstanding graph test is on labels, with both arguments in the
specified upper cut. It is only required on ordered pairs whose first
argument lies in the old representative. The output works for all
widths, all languages, both tables and all assignments.
The cut index n is external. No PA height is identified with it.
-/
namespace LTF.TOP3.Bounds
open LTF.G (Arena Level W Slice Scan)
open LTF.B.ArithGraph (Entry InOmega)
open LTF.H6.FiniteGraph (Maps)
open LTF.H6.Atomic (Agree)
open LTF.TOP2.TableArena (push)
variable {α σ : Type} (A : Arena α σ) (D : A.Language)

theorem cut (D : A.Language) (n : Nat) : G.Comprehension (A.rel n) :=
  fun P d => A.slice (D.same n P d)

theorem extend (n : Nat) :
    ∃ h : world A D (n+1) → world A D (n+1),
      ∀ x, h (inc A D n x) = jump A D n x := by
  classical
  let h (z : world A D (n+1)) :=
    if d : ∃ x, inc A D n x = z then jump A D n (Classical.choose d) else z
  refine ⟨h,fun x => ?_⟩
  have d : ∃ y, inc A D n y = inc A D n x := ⟨x,rfl⟩
  simp only [h,dif_pos d]
  exact congrArg (jump A D n) ((A.adjacent D n).toLift.inj (Classical.choose_spec d))

def Acts (n : Nat) (Y : world A D n) (e : world A D (n+1)) :=
  ∀ X, rel A D n X Y → Entry (rel A D (n+1)) e (inc A D n X) (jump A D n X)

def Selected (n : Nat) (x y : A.Tag n) := y.val = A.h x.val

def PairCut (n : Nat) (a : A.Tag n) :=
  Slice (A.rel n) (Scan (A.rel n) (Level.RecordPart (A.rel n) a (Selected A n)))

/-- A single available test for ordered pairs of the shift suffices.
Intersect its slice with the domain row using ordinary comprehension. -/
theorem pairCutOfName (D : A.Language) (n : Nat) (a : A.Tag n)
    (name : A.Named n (Scan (A.rel n) (Selected A n))) :
    PairCut A n a := by
  let r := A.rel n
  let P := fun p => ∃ x y, r x a ∧ G.OP r x y p
  have pure : G.Pure r id P := by
    unfold P
    apply G.Pure.ex
    apply G.Pure.ex
    exact .both (.mem (.wk .top) (.param a)) (G.Pure.op (.wk .top) .top (.wk (.wk .root)))
  intro b
  obtain ⟨q,hq⟩ := A.slice name b
  obtain ⟨u,hu⟩ := cut A D n P pure q
  refine ⟨u,fun p => (hu p).trans ?_⟩
  constructor
  · rintro ⟨d,x,y,xa,xy⟩
    obtain ⟨m,v,w,h,vw⟩ := (hq p).mp d
    obtain ⟨e,_⟩ := G.op_unique (r := r) (x := x) (y := y) (a := v) (b := w)
      (p := p) xy vw
    exact ⟨m,v,w,⟨e ▸ xa,h⟩,vw⟩
  · rintro ⟨m,x,y,⟨xa,h⟩,xy⟩
    exact ⟨(hq p).mpr ⟨m,x,y,h,xy⟩,x,y,xa,xy⟩

theorem selected {n : Nat} (t : A.Tag n) (ht : W (A.rel n) t)
    (test : PairCut A (n+1) (A.up n t)) :
    let Y := (A.level D n).cls t ht
    ∃ e, Maps (rel A D (n+1)) e (inc A D n Y) (jump A D n Y) ∧ Acts A D n Y e := by
  let L := A.level D n
  let M := A.level D (n+1)
  let Y := L.cls t ht
  let a := A.up n t
  let b := push A n t
  let R := Selected A (n+1)
  have ha := ((A.adjacent D n).good t).mp ht
  have hb := ((lift A D n).good t).mp ht
  have total (x : A.Tag (n+1)) (e : A.rel (n+1) x a) : ∃ y, R x y := by
    obtain ⟨u,rfl⟩ := (A.adjacent D n).down t x e
    exact ⟨push A n u,rfl⟩
  have img (x y : A.Tag (n+1)) (e : A.rel (n+1) x a) (p : R x y) :
      A.rel (n+1) y b := by
    obtain ⟨u,rfl⟩ := (A.adjacent D n).down t x e
    have eq : y = push A n u := Subtype.ext p
    subst y
    obtain ⟨q,_⟩ := A.truth
    have same := A.shift (.mem 0 1 : G.TwoLevels.Aux 2) n q
      (fun j => if j = 0 then u.val else t.val)
    exact same.mp e
  obtain ⟨h,hs⟩ := extend A D n
  have action : ∀ x y (e : A.rel (n+1) x a) (p : R x y),
      M.cls y (hb.down (img x y e p) M.toRows) =
        h (M.cls x (ha.down e M.toRows)) := by
    intro x y e p
    obtain ⟨u,rfl⟩ := (A.adjacent D n).down t x e
    have hu := ((A.adjacent D n).good u).mpr (ha.down e M.toRows)
    have eq : y = push A n u := Subtype.ext p
    subst y
    exact (hs (L.cls u hu)).symm
  obtain ⟨e,map,read⟩ := M.restriction ha hb R h total img action test
  refine ⟨e,⟨⟨map.1,?_⟩,map.2.2⟩,?_⟩
  · intro X m
    obtain ⟨z,zx,one⟩ := map.2.1 X m
    exact ⟨z,zx,fun y d => (one y d).symm⟩
  · intro X m
    exact (read _ _).mpr ⟨((A.adjacent D n).mem_iff X Y).mpr m,(hs X).symm⟩


/-- Once the old range is named and the shifted graph is read on it,
all tests used for the PA transfer are supplied by the arena. -/
theorem data (n : Nat) (Y : world A D n) (e : world A D (n+1))
    (high : (A.adjacent D n).RangeSet (jump A D n Y))
    (act : Acts A D n Y e) :
    Staged.Data (rel A D (n+1)) (inc A D n Y) (jump A D n Y) e := by
  let M := A.level D (n+1)
  have C := cut A D (n+1)
  obtain ⟨h,raw,_⟩ := TOP2.TableArena.existsTests A n (A.adjacent D n) high
  refine ⟨fun {_ _} same => M.extensional same,TOP2.Quotient.separationValid M C,
    TOP2.Quotient.foundation M C,(TOP2.Quotient.rows M C).op,
    h,tests A D high raw,?_,onOld A D raw Y⟩
  intro x hx
  obtain ⟨X,hX,rfl⟩ := ((A.adjacent D n).trace Y x).mp hx
  exact (onOld A D raw X).symm ▸ act X hX

/-- The graph is constructed on a fixed pair of adjacent boundaries.
This statement does not presume a hierarchy at either boundary. -/
theorem named (n : Nat)
    (name : A.Named (n+2) (Scan (A.rel (n+2)) (Selected A (n+2)))) :
    ∃ (Y : world A D (n+1)) (e : world A D (n+2)),
      (A.adjacent D n).RangeSet Y ∧
      (A.adjacent D (n+1)).RangeSet (jump A D (n+1) Y) ∧
      Maps (rel A D (n+2)) e (inc A D (n+1) Y) (jump A D (n+1) Y) ∧
      Acts A D (n+1) Y e ∧
      Staged.Data (rel A D (n+2)) (inc A D (n+1) Y) (jump A D (n+1) Y) e := by
  obtain ⟨Y,old,high⟩ := ranges A D n
  obtain ⟨t,ht,rfl⟩ := (A.level D (n+1)).rep Y
  obtain ⟨e,map,entry⟩ := selected A D t ht (pairCutOfName A D _ _ name)
  exact ⟨_,e,old,high,map,entry,data A D _ _ _ high entry⟩

#print axioms pairCutOfName
#print axioms selected
#print axioms data
#print axioms named
end LTF.TOP3.Bounds
