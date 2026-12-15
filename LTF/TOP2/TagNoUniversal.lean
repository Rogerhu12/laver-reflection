import LTF.TOP2.InterfaceTen

/-!
# A bound on all well-founded labels is impossible

One translated cut gives a well-founded row even when no good label
is supplied. The overlap instance then cuts the well-founded part of
any proposed bound. That part is itself well founded and must escape
the bound.
-/
namespace LTF.TOP2.Interface
open LTF.B.ArithGraph

variable {α : Type} {r : α → α → Prop}

private theorem seedFrom (p q : B.Fm) (shape : q = (Quotient.matrix p).body)
    (valid : B.Valid r (B.ZAx.sep q).form) (z : α) : ∃ x, G.W r x := by
  obtain ⟨d,row⟩ := separate (p := q) valid (fun _ => z) z
  refine ⟨d,G.W.up ?_⟩
  intro y hy
  have member := ((row y).mp hy).2
  rw [shape,Quotient.matrix,holds_conj,Quotient.Code.holds_good] at member
  exact member.1

private theorem seedOfTen (sep : RawTenSeparation r) (z : α) : ∃ x, G.W r x := by
  let p := CutSyntax.compiled.overlap.code.body
  have hp : p ∈ sixMatrices := .tail _ (.tail _ (.head _))
  obtain ⟨q,hq⟩ := (show ∃ q : B.Fm, q = (Quotient.matrix p).body from ⟨_,rfl⟩)
  have h : q ∈ rawTenMatrices := by
    unfold rawTenMatrices Quotient.rawMatrices
    apply List.mem_append_right
    exact List.mem_map.mpr ⟨p,hp,hq.symm⟩
  exact seedFrom p q hq (sep q h) z

theorem escape (rows : G.Rows r) (sep : RawTenSeparation r) (z : α) :
    ∃ d, G.W r d ∧ ¬ r d z := by
  let L := Quotient.levelOfTests (tests := sixMatrices) rows sep
  obtain ⟨x,hx⟩ := seedOfTen sep z
  obtain ⟨d,row⟩ := goodOfTen L sep (L.cls x hx) z
  have wd : G.W r d := G.W.up (fun y hy => ((row y).mp hy).2)
  refine ⟨d,wd,?_⟩
  intro dz
  have dd := (row d).mpr ⟨dz,wd⟩
  obtain ⟨t,single⟩ := rows.two d d
  have dt := (single d).mpr (.inl rfl)
  apply wd
  refine ⟨t,dt,?_⟩
  intro y hy
  have eq : y = d := ((single y).mp hy).elim id id
  subst y
  exact ⟨d,dt,dd⟩

theorem noBound (rows : G.Rows r) (sep : RawTenSeparation r)
    (z : α) (all : ∀ x, G.W r x → r x z) : False := by
  obtain ⟨d,wd,miss⟩ := escape rows sep z
  exact miss (all d wd)

theorem noUniversal (rows : G.Rows r) (sep : RawTenSeparation r)
    (z : α) (all : ∀ x, r x z) : False :=
  noBound rows sep z (fun x _ => all x)

#print axioms escape
#print axioms noBound
#print axioms noUniversal
end LTF.TOP2.Interface
