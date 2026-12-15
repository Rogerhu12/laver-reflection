import LTF.TOP3.NameInfinity
import LTF.TOP3.Relative

/-! The moved part of a name is supported below its ordinal cutoff.
Members may have a second ordinal index beyond the current arithmetic
width. Their first indices are still in range. -/
namespace LTF.TOP3.Command.Names
open LTF.A.Model
open LTF.E.Coded.PAQuery (Act Table)
open LTF.H6.Names (ord bag mem mem_ord mem_bag)
variable {M : Type} [Ops M] [IsPA M] {s t h u j k i n x y : M} {T : Table s t}

theorem samePush (T : Table s t) (p : lt (num 0) h)
    (o : (slots T p).ok u x) (a : Row T h j) (b : Row T h k)
    (m : lt (T.action j u) s) (e : ∀ i, le i u → T.action j i = T.action k i) :
    (slots T p).push j x = (slots T p).push k x := by
  change Ok s u x at o
  let R := fun i z => lt i u ∧ i = z
  have dr : Definable₂ R := by
    unfold Definable₂ R
    definable
  have id : Move R x x := moveFixed dr (fun _ l => ⟨l,rfl⟩) o.2
  change push s t j x = push s t k x
  symm
  apply push_eq
  apply id.comp (action p o a m).1
  rintro i _ z ⟨l,rfl⟩ w
  obtain ⟨g,f,d⟩ := (T.graph a.small _ _).mp w
  exact (T.graph b.small _ _).mpr ⟨g,f,(e i (le_of_lt l)).symm.trans d⟩

theorem localSlots (T : Table s t) (p : lt (num 0) h) : Relative.Local (slots T p) :=
  Relative.Local.ofPointwise (fun o a b m => samePush T p o a b m)

theorem supported (o : Ok s u y) (w : mem x y) :
    Ok s u x ∨ ∃ i k, x = ord i k ∧ lt i u := by
  rcases o.2.view with ⟨i,n,rfl,l,_⟩|⟨m,c,rfl,b,_,g⟩
  · obtain ⟨j,k,rfl,a⟩ := mem_ord.mp w
    have e : le j i := Or.elim a Or.inl (fun z => Or.inr z.1)
    exact .inr ⟨j,k,rfl,lt_of_le_of_lt e l⟩
  exact .inl ⟨o.1,(g x (mem_bag.mp w)).mono (le_refl _) (le_of_lt b)⟩

theorem memberFixed (o : Ok s u y) (w : mem x y) (a : Row T u j) :
    push s t j x = x := by
  rcases supported o w with g|⟨i,k,rfl,l⟩
  · exact fixed g a
  have d := lt_trans l o.1
  exact push_eq (ordMove ((T.graph a.small _ _).mpr ⟨d,d,a.fix i l⟩) k)

theorem memberAction (p : lt (num 0) h) (o : Ok s u y) (w : mem x y)
    (a : Row T h j) (b : lt (T.action j u) s) :
    Move (Act s t j) x (push s t j x) := by
  rcases supported o w with g|⟨i,k,rfl,l⟩
  · exact (action p g a b).1
  have m : lt (T.action j i) s := lt_of_le_of_lt (T.act_mono (le_of_lt l)) b
  have z := ordMove ((T.graph a.small _ _).mpr ⟨lt_trans l o.1,m,rfl⟩) k
  rw [push_eq z]
  exact z

theorem memberImage (p : lt (num 0) h) (o : Ok s u y) (w : mem x y)
    (a : Row T h j) (b : lt (T.action j u) s) :
    mem (push s t j x) (push s t j y) :=
  (moveMem (faithful p (lt_of_le_of_lt (zero_le _) o.1) a) (actOrder T a.small)
    (memberAction p o w a b) (action p o a b).1).mp w

theorem omegaLate (l : lt (num 1) u) (b : lt u s) (a : Row T u j) :
    ∃ x, mem x (omega M) ∧ ¬ Ok s u x ∧ Depth (S u) (S u) x ∧ push s t j x = x := by
  have g := memOmega.mpr (show ∃ k, beta (width u) = beta k from ⟨_,rfl⟩)
  exact ⟨_,g,fun o => fresh u o.2,newOrdinal u,memberFixed ⟨b,omegaDepth l⟩ g a⟩

#print axioms localSlots
#print axioms memberImage
#print axioms omegaLate
end LTF.TOP3.Command.Names
