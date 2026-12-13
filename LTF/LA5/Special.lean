import LTF.LA5.Diagram
import LTF.B.HeadModel

/-! The distinguished period translation is not an ordinary Horn
translation. Its outer packing admits an arbitrary numeral component.
Only the positive occurrence of the first comparison of certF is used. -/
namespace LTF.LA5
open Laver.Arith (Form Term)
open LTF.A.Model
open LTF.B.Internal (expr slots upN)
open LTF.B.HeadCheck (numCons)

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {M : Type} [Ops M] {n : Nat}

def wrapped (i a p : M) := negCode (binCode 4 i (binCode 3 a (negCode p)))

private theorem openBlock (ρ : Fin n → M) (k : Nat) (p : Form (n+k))
    (h : sat ρ (B.Internal.bind true n k p)) :
    ∃ η : Fin (n+k) → M, (∀ t : Term n, val η (upN k t) = val ρ t) ∧ sat η p := by
  induction k with
  | zero => exact ⟨ρ,fun _ => rfl,h⟩
  | succ k ih =>
    obtain ⟨η,he,hx⟩ := ih (.ex p) h
    obtain ⟨x,hp⟩ := (sat_ex ..).mp hx
    refine ⟨ext x η,?_,hp⟩
    intro t
    rw [upN,val_lift,he]

private def Yes (p s x : M) := ∃ e, mark p x e ∧ mark s x e
private def No (p s x : M) := ∃ e, mark p x e ∧ ¬mark s x e

section
variable {b p s : M} (D : Diagram b p s)
include D

private theorem yesNeg (x : M) (h : Yes p s (negCode x)) : No p s x := by
  obtain ⟨e,hv,hs⟩ := h
  have f := ((D _ e hv).2.1 x).1 rfl
  exact ⟨e,f.1,f.2.mp hs⟩

private theorem noNeg (x : M) (h : No p s (negCode x)) : Yes p s x := by
  obtain ⟨e,hv,hs⟩ := h
  have f := ((D _ e hv).2.1 x).1 rfl
  exact ⟨e,f.1,Classical.byContradiction (fun bad => hs (f.2.mpr bad))⟩

private theorem noArr (x y : M) (h : No p s (binCode 3 x y)) : Yes p s x ∧ No p s y := by
  obtain ⟨e,hv,hs⟩ := h
  have f := ((D _ e hv).2.1 x).2 y rfl
  exact ⟨⟨e,f.1,Classical.byContradiction fun hn => hs (f.2.2.mpr fun hx => (hn hx).elim)⟩,
    ⟨e,f.2.1,fun hy => hs (f.2.2.mpr fun _ => hy)⟩⟩

private theorem noAll (i y : M) (h : No p s (binCode 4 i y)) : No p s y := by
  obtain ⟨e,hv,hs⟩ := h
  obtain ⟨_,v,_,seen,neg⟩ := ((D _ e hv).2.2 i y rfl).2 hs
  exact ⟨v,seen,neg⟩

private theorem unwrap (i a y : M) (h : Yes p s (wrapped i a y)) : Yes p s y :=
  noNeg D y (noArr D a _ (noAll D i _ (yesNeg D _ h))).2

private theorem off (i j : M) (h : Yes p s (binCode 1 i j)) : False := by
  obtain ⟨e,hv,hs⟩ := h
  obtain ⟨x,hx⟩ := hasValue e i
  obtain ⟨y,hy⟩ := hasValue e j
  exact ((D _ e hv).1 i j x y hx hy).2 rfl |>.mp hs
end

variable [IsPA M]

private theorem shapeZero (a p : B.Fm) :
    (num (B.pack 0 a p).code : M) = wrapped (num 0) (num a.code) (num p.code) := by
  change num (B.Fm.neg (.all 0 (.imp a (.neg p)))).code = _
  simp only [B.Fm.code,B.node,B.encList,id_eq,numCons] <;> rfl

theorem specialShape (ρ : Fin n → M) (k q : Term n)
    (h : sat ρ (I.SigmaGraph.graph k q)) :
    ∃ a, val ρ q = wrapped (num 0) a (num B.sigmaHat.body.code) := by
  by_cases z : sat ρ (I.SigmaGraph.zero k q)
  · have eq : val ρ q = num (B.sigmaCode 0) := ((sat_and ..).mp z).2
    exact ⟨num (B.nm 0 0).code,eq.trans (shapeZero (B.nm 0 0) B.sigmaHat.body)⟩
  · obtain ⟨j,hj⟩ := (sat_ex ..).mp (h z)
    obtain ⟨η,up,hstate⟩ := openBlock (ext j ρ) 9 _ ((sat_and ..).mp hj).2
    have eq : val η (upN 9 q.lift) =
        val η ((expr B.Internal.Circuit.regs (B.X.goal B.sigmaHat)).sub (slots (n+1) 9)) :=
      ((sat_and ..).mp hstate).2
    rw [up, val_lift, val_sub] at eq
    let γ := fun i => val η (slots (n+1) 9 i)
    exact ⟨val γ (B.Internal.Circuit.num 0),eq⟩

private def Seen (p s : M) (x : B.Fm) := Yes p s (num x.code)

section
variable {b p s : M} (D : Diagram b p s)
include D

private theorem conjLeftRight (x y : B.Fm) (h : Seen p s (.neg (.imp x (.neg y)))) :
    Seen p s x ∧ Seen p s y := by
  simp only [Seen,B.Fm.code,B.node,B.encList,id_eq,numCons] at h
  have f := noArr D (num x.code) (negCode (num y.code)) (yesNeg D _ h)
  exact ⟨f.1,noNeg D _ f.2⟩

private theorem existsBody (i : Nat) (x : B.Fm) (h : Seen p s (.neg (.all i (.neg x)))) :
    Seen p s x := by
  simp only [Seen,B.Fm.code,B.node,B.encList,id_eq,numCons] at h
  exact noNeg D (num x.code) (noAll D (num i) _ (yesNeg D _ h))

private theorem guardedBody (i : Nat) (a x : B.Fm)
    (h : Seen p s (.neg (.all i (.imp a (.neg x))))) : Seen p s x := by
  simp only [Seen,B.Fm.code,B.node,B.encList,id_eq,numCons] at h
  exact unwrap D (num i) (num a.code) (num x.code) h

private theorem noMem (i j : Nat) (h : Seen p s (.mem i j)) : False := by
  simp only [Seen,B.Fm.code,B.node,B.encList,id_eq,numCons] at h
  exact off D (num i) (num j) h

open B.ArithGraph (formula extend)

private theorem badLt {m : Nat} (ρ : Fin n → Fin m) (t u : Term n)
    (h : Seen p s (formula (.lt t u) ρ).body) : False := by
  have a := existsBody D m _ h
  have c := existsBody D (m+1) _ a
  exact noMem D m (m+1) (conjLeftRight D _ _ (conjLeftRight D _ _ c).2).2

private theorem badMatrix (rest : Form 3)
    (h : Seen p s (B.translate (Form.ex (Form.ex (Form.and (.lt (.num 0) (.var 1)) rest))))) :
    False := by
  have a := guardedBody D 1 _ _ h
  have c := guardedBody D 2 _ _ a
  exact badLt D (extend (extend (id : Fin 1 → Fin 1))) (.num 0) (.var 1)
    (conjLeftRight D _ _ c).1
end

private def tailMatrix : Form 3 :=
  match Laver.Arith.matrix with
  | .and _ t => t.toForm
  | t => t.toForm

theorem exclude (a v : M) (h : Positive (wrapped (num 0) a (num B.sigmaHat.body.code)) v) :
    False := by
  obtain ⟨p,s,visited,yes,D⟩ := h (num 0)
  have hs := unwrap D (num 0) a (num B.sigmaHat.body.code) ⟨v,visited,yes⟩
  exact badMatrix D tailMatrix hs

/-- Return the same proof target and arithmetic instance. -/
theorem ordinary (u p v : M)
    (tr : sat (ext u (ext p Fin.elim0)) I.fixedBackend.translate) (h : Positive p v) :
    sat (ext u (ext p Fin.elim0)) I.Translate.ordinary := by
  let ρ := ext u (ext p Fin.elim0)
  have ne : ¬sat ρ (I.Translation.special (.var 0) (.var 1)) := by
    intro sp
    rw [I.Translation.special,sat_ex] at sp
    obtain ⟨k,hk⟩ := sp
    obtain ⟨a,eq⟩ := specialShape (ext k ρ) (.var 0) (.var 2) ((sat_and ..).mp hk).2
    change p = wrapped (num 0) a (num B.sigmaHat.body.code) at eq
    rw [eq] at h
    exact exclude a v h
  exact (I.Lines.binary ρ I.Translate.ordinary (.var 0) (.var 1)).mp
    ((sat_and ..).mp (tr ne)).2

end LTF.LA5
