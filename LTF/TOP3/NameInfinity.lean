import LTF.TOP3.NamePair
import LTF.H6.History

/-! T3-R. The first limit block is an actual inductive set.
Numerals have fixed images. The next depth bound always contains
the successor of an available numeral. -/
namespace LTF.TOP3.Command.Names
open LTF.A.Model
open LTF.H6.Names (ord bag normal domain mem before predOf bit_lt code_of
  ord_inj bag_inj bag_ne_ord mem_ord mem_bag)
variable {M : Type} [Ops M] {a b c d e h i j k l m n r s t u v w x y z : M}

open LTF.E.Coded.PAQuery (Table)

def omega (M : Type) [Ops M] := ord (num 1) (num 0 : M)
def beta (k : M) := ord (num 0) k

variable [IsPA M] {T : Table s t}

theorem omegaDepth (p : lt (num 1) u) : Depth u u (omega M) :=
  ordDepth _ p (lt_trans zero_lt_one p)

theorem betaDepth (p : lt k u) : Depth u u (beta k) :=
  ordDepth _ (lt_of_le_of_lt (zero_le _) p) p

theorem memOmega : mem x (omega M) ↔ ∃ k, x = beta k := by
  rw [omega,mem_ord]
  constructor
  · rintro ⟨i,k,rfl,e⟩
    have p : lt i (num 1) := Or.resolve_right e (fun h => not_lt_zero _ h.2)
    rw [numeral 0] at p
    obtain rfl := (lt_succ.mp p).resolve_left (not_lt_zero _)
    exact ⟨k,rfl⟩
  · rintro ⟨k,rfl⟩
    exact ⟨num 0,k,rfl,.inl zero_lt_one⟩

theorem omegaPush (l : lt (num 1) h) (m : lt h s) (r : Row T h j) :
    push s t j (omega M) = omega M := by
  have b := lt_trans l m
  exact push_eq (ordMove ((T.graph r.small _ _).mpr ⟨b,b,r.fix _ l⟩) _)

theorem betaPush (l : lt (num 0) h) (m : lt h s) (r : Row T h j) (k : M) :
    push s t j (beta k) = beta k := by
  have b := lt_trans l m
  exact push_eq (ordMove ((T.graph r.small _ _).mpr ⟨b,b,r.fix _ l⟩) _)

theorem betaNext (p : Depth u u (beta k)) :
    Depth (S u) (S u) (beta (S k)) ∧ mem (beta (S k)) (omega M) ∧
      ∀ w, mem w (beta (S k)) ↔ mem w (beta k) ∨ w = beta k :=
  ⟨ordFits _ (zero_lt_succ _) p.ordBound.2.next,memOmega.mpr ⟨_,rfl⟩,
    H6.History.successor k⟩

#print axioms omegaPush
#print axioms betaNext
end LTF.TOP3.Command.Names
