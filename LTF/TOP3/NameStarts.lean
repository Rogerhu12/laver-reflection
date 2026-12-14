import LTF.TOP3.NameKernelBase

/-! The start clause of a finite recursion has an exact signed
test. A missing pair of numeral labels cannot appear in an image. -/
namespace LTF.TOP3.Command.Names.Recursion
open LTF.A.Model LTF.LA2.Checker
open LTF.H6.Names (mem ord)
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M]
variable {s t h H l d v i k x y j n r u z a b c q o : M}
  {T : Table s t} {L : Series T h H l} {p : lt (num 0) h}
  {F : M → M}
variable {w y' : World L p d} {m : Nat} {D : Test (frame L p d)}
open LTF.B.ArithGraph (Binary Ternary Scoped u₂ u₃ u₄ fresh)

theorem fixPreimage (l₀ : lt (num 0) h) (a : Ok s u x) (row : Row T h j)
    (m : lt (T.action j u) s) (eq : push s t j x = beta k) : x = beta k := by
  have f := faithful l₀ (lt_of_le_of_lt (zero_le _) a.1) row
  exact (moveEq f (action l₀ a row m).1 (ordMove f.base k)).mpr eq

noncomputable def missing (L : Series T h H l) (p : lt (num 0) h)
    (d i k n : M) : Test (frame L p d) where
  holds w := ∃ c, Load w i c ∧ ¬ G.Reads mem c (beta k) (beta n)
  stable := by
    rintro _ _ _ e ⟨c,x,g⟩
    exact ⟨_,x.stable e,g⟩
  cov := by
    rintro w y ⟨m,row,col,arg⟩ ⟨c,x,g⟩
    have small := y.front.bound (zero_le _)
    rw [col] at small
    refine ⟨_,x.move row small arg,?_⟩
    intro e
    obtain ⟨b,c,ob,oc,read,eb,ec⟩ := entryPull p x.ok row small e
    rw [fixPreimage p ob row small eb,fixPreimage p oc row small ec] at read
    exact g read

theorem startLabel (B₀ : Binary) (i j : Fin m) :
    (label (B.ArithGraph.starts B₀ i j) : M) = existsC (num m) (existsC (num (m+1))
      (conj (num (B.nm 0 m).code)
        (conj (label (B.ArithGraph.entry (u₂ j) (B.ArithGraph.u (B.ArithGraph.fresh m)) (B.ArithGraph.fresh (m+1))))
          (label (B₀ (u₂ i) (B.ArithGraph.fresh (m+1))))))) := by
  simp only [B.ArithGraph.starts,existsLabel,conjLabel]
  <;> rfl

variable {B₀ : Binary} {N : Ternary}
variable (g : written L p v d) (hd : lt d H)
  (f : Logic d (Test.top (frame L p d)) (signs L p v hd) (edits T p d).under)
include g f

theorem startsAnswer (rule : Recipe L p v hd B₀ N x F) (i j : Fin m)
    (a : Load w (num i.val) (beta x)) (b : Load w (num j.val) c)
    (hc : lt (label (B.ArithGraph.starts B₀ i j)) d) :
    Out (signs L p v hd) (label (B.ArithGraph.starts B₀ i j)) w
      (G.Reads mem c (beta (num 0)) (beta (F (num 0)))) := by
  rw [startLabel] at hc ⊢
  have h := (exLow hc).2
  have l := (exLow h).2
  have r := (conjLow l).2
  have ne : (num m : M) ≠ num (m+1) := neq (by omega)
  constructor
  · intro read
    have o := entryDepth read b.ok.2
    obtain ⟨u,e,z⟩ := install w (exLow hc).1 (y := beta (num 0)) ⟨b.ok.1,o.1⟩
    have b' := b.alt e (apart j)
    have b₀ : Ok s (u.col (num 0)) (beta (F (num 0))) :=
      ⟨b'.ok.1,(entryDepth read b'.ok.2).2⟩
    obtain ⟨v,t,y⟩ := install u (exLow h).1 b₀
    have g₀ := z.alt t ne
    have a₀ := (a.alt e (apart i)).alt t (apart (B.ArithGraph.u i))
    have b₁ := b'.alt t (apart (B.ArithGraph.u j))
    apply f.someYes hc e
    apply f.someYes h t
    apply f.joinYes l (fun {_} h => (emptyAt g hd f m g₀ (conjLow l).1).1 rfl h)
    apply f.joinYes r
    · exact fun {_} step => (entryAnswer g hd f (u₂ j) (B.ArithGraph.u (B.ArithGraph.fresh m)) (B.ArithGraph.fresh (m+1))
        b₁ g₀ y (conjLow r).1).1 read step
    exact fun {_} step => (rule.seed (u₂ i) (B.ArithGraph.fresh (m+1)) a₀ y (conjLow r).2).1 rfl step
  intro bad
  let D := (naturalTest L p d (num i.val) x).both
    (missing L p d (num j.val) (num 0) (F (num 0)))
  apply f.someNo (D := D) hc ⟨a,c,b,bad⟩
  intro w u o e
  have av : Load w (num i.val) (beta x) := o.1
  obtain ⟨c,b,vac⟩ := o.2
  apply f.someNo (D := D) h ⟨av.alt e (apart i),c,b.alt e (apart j),vac⟩
  intro w u o e
  have av : Load w (num i.val) (beta x) := o.1
  obtain ⟨c,b,vac⟩ := o.2
  obtain ⟨z,hz⟩ := get u (exLow hc).1
  obtain ⟨y,hy⟩ := get u (exLow h).1
  have emp := emptyAt g hd f m hz (conjLow l).1
  have seed := rule.seed (u₂ i) (B.ArithGraph.fresh (m+1)) (av.alt e (apart (B.ArithGraph.u i))) hy (conjLow r).2
  have rd := entryAnswer g hd f (u₂ j) (B.ArithGraph.u (B.ArithGraph.fresh m)) (B.ArithGraph.fresh (m+1))
    (b.alt e (apart (B.ArithGraph.u j))) hz hy (conjLow r).1
  apply f.joinNo l
  by_cases zero : z = beta (num 0)
  · right
    apply f.joinNo r
    by_cases init : y = beta (F (num 0))
    · exact .inl (fun {_} step => rd.2 (by rw [zero,init]; exact vac) step)
    exact .inr (fun {_} step => seed.2 init step)
  exact .inl (fun {_} step => emp.2 zero step)

#print axioms startsAnswer
end LTF.TOP3.Command.Names.Recursion
