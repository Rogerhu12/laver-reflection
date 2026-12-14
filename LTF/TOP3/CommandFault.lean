import LTF.TOP3.NameZF
import LTF.TOP3.ColumnProof
import LTF.TOP3.CommandTrial

/-! Propagate a negative conclusion through the original proof.
Every surviving case has a concrete negative address, the precise
single-line checker, and the original unmodified host tape. -/
namespace LTF.TOP3.Command
open LTF.A.Model LTF.I.References LTF.B.HeadCheck
open LTF.E.Coded.PAQuery (Table)
open Names (written frame signs edits domain)
variable {M : Type} [Ops M] [IsPA M] {s t h H l X d v q z : M}
  {T : Table s t} {p : lt (num 0) h} {c : Chain T h H l X}

theorem instanceRun (ok : Checked (singleton q (one 8 z)) q) :
    Runs (B.Raw.instanceCode B.embedding) z q := by
  let ρ : Fin 8 → M := ext z (ext (singleton q (one 8 z)) (fun _ => num 0))
  have tag : sat ρ (I.Instruction.schemeAt (.var 1) (.var 0)) := by
    simp only [I.Instruction.schemeAt,I.Instruction.starts,sat_ex,sat]
    exact ⟨q,num 0,rfl⟩
  exact High.codeAt ρ tag (c := q) ok

def Fault (L : Series T h H l) (P : Slots T h M) (d v : M) :=
  ∃ q o, Wire.Occurs d q o ∧ Checked (singleton q o) q ∧
    ((∃ z, o = one 7 z ∧ ZF.Variable q z) ∨
     (∃ m, o = one 8 m ∧ Runs (B.Raw.instanceCode B.embedding) m q)) ∧
    ∃ i j x, Inside L P (Wire.price q o) i j x ∧ Neg v q (addr i j x)

theorem traceBack (g : written c.series p v d) (hd : lt d H)
    (f : Logic d (Test.top (frame c.series p d)) (signs c.series p v hd) (edits T p d).under)
    (p₁ : lt (num 1) h) (no : ¬ (High.Contains d .union ∨ High.Contains d .power))
    (proof : Checked d q) (len : le d l) {x : M}
    (a : (domain T p d).ok (c.series.col (num 0) (num 0)) x)
    (neg : ∀ w z : Names.World c.series p d, w.time = num 0 → w.arg = x →
      (frame c.series p d).Step q w z → (signs c.series p v hd q).neg z) :
    Fault c.series (domain T p d) d v := by
  apply Classical.byContradiction
  intro none
  have useOrigin (u o : M) (hit : Wire.Occurs d u o) (ok : Checked (singleton u o) u)
      (src : (∃ z, o = one 7 z ∧ ZF.Variable u z) ∨
        (∃ m, o = one 8 m ∧ Runs (B.Raw.instanceCode B.embedding) m u)) :
      Valid (Test.top (frame c.series p d)) (signs c.series p v hd) (Wire.price u o) u := by
    apply ((g.listed hd).iff_valid _ _).mpr
    intro i j y inside sign
    exact none ⟨u,o,hit,ok,src,i,j,y,inside,sign.2⟩
  obtain ⟨w,y,path,time,arg,_⟩ := Point.start c.series (domain T p d) a len
  have tr := Env.transport (p := Names.finite T p) (c := c) (m := Names.member) g hd
  refine terminal f tr ?_ ?_ proof path trivial (fun z e => neg w z time arg e)
  · intro u z hit ok
    rcases Names.literals g hd f p₁ no hit ok with pass|src
    · intro w v step bad
      exact pass step bad
    intro w v step bad
    exact useOrigin _ _ hit ok (.inl ⟨z,rfl,src⟩) step bad
  · intro u m hit ok w v step bad
    exact useOrigin _ _ hit ok (.inr ⟨m,rfl,instanceRun ok⟩) step bad

#print axioms instanceRun
#print axioms traceBack
end LTF.TOP3.Command
