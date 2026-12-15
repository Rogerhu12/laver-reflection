import LTF.CHOICE.QuotientData
import LTF.CHOICE.ZEmbedding
import LTF.CHOICE.Conservation

/-! The ordinal in an instance is the object denoted by an internal PA
numeral. Restriction to the final rank uses the same arithmetic trace
as the full extension. -/
namespace LTF.CHOICE
open A.Model DESCENT G
variable {M X Y : Type} [Ops M] [IsPA M] {w : World M X}
  {r : Y → Y → Prop} {s : M}

theorem numerals (B : Base w.mem) (I : ∃ x, InductiveSet w.mem x) : w.NumberOps := by
  obtain ⟨_,⟨a,_,e⟩,_⟩ := I
  exact ⟨B.ext,⟨a,e⟩,Arithmetic.nextExists B⟩

theorem sourceEmbeds (hs : Henkin.Consistent s) (k : (Henkin.table hs).raw.NumberOps)
    (m : M) : Scheme.Embeds (Henkin.table hs).raw.mem (k.number m) :=
  (Scheme.decode _ (num 0) _).mp (Henkin.instances hs k m m (le_refl m) _)

theorem instanceIff (k : w.NumberOps) (d : M) :
    Tape.Instances w k d ↔ ∀ m, le m d → Scheme.Embeds w.mem (k.number m) :=
  ⟨fun h m l => (Scheme.decode w (num 0) _).mp (h m l _),
    fun h m l e => (Scheme.decode w e _).mpr (h m l)⟩

namespace TapeModel.Data
variable (D : Data M Y r) (A : Y) (a : {x // r x A})

theorem restricted (h : Closed r A) :
    Initial (D.world A a).mem r Subtype.val where
  inject _ _ := Subtype.ext
  edge _ _ := Iff.rfl
  down y z e := ⟨⟨z,h _ y.property _ e⟩,rfl⟩

theorem related {f : X → Y}
    (u : Definable₂ (fun i j => f (w.read i) = D.read j)) :
    Definable₂ (fun i j => f (w.read i) = ((D.world A a).read j).val) := by
  have eq (i j : M) : f (w.read i) = ((D.world A a).read j).val ↔
      ∃ k, f (w.read i) = D.read k ∧ ((D.world A a).read j).val = D.read k := by
    constructor
    · intro h
      exact ⟨D.quote (f (w.read i)),(D.read_quote _).symm,
        h.symm.trans (D.read_quote _).symm⟩
    exact fun ⟨_,l,g⟩ => l.trans g.symm
  simp only [Definable₂,eq]
  apply dp_ex
  exact dp_and (app₂ u (dt_var 1) (dt_var 0))
    (app₂ (D.inclusionDef A a) (dt_var 2) (dt_var 0))

def compare {f : X → Y} (l : Initial w.mem r f)
    (u : Definable₂ (fun i j => f (w.read i) = D.read j)) (h : Closed r A)
    (B : Base w.mem) (I : ∃ x, InductiveSet w.mem x)
    (T : Base (D.world A a).mem) (J : ∃ x, InductiveSet (D.world A a).mem x) :
    Comparison w (D.world A a) r where
  left := f
  right := Subtype.val
  first := l
  second := D.restricted A a h
  ground := B
  target := T
  common := D.base
  inf := I
  inf' := J
  equalDef := D.related A a u

theorem result {f : X → Y} (l : Initial w.mem r f)
    (u : Definable₂ (fun i j => f (w.read i) = D.read j)) (h : Closed r A)
    (B : Base w.mem) (I : ∃ x, InductiveSet w.mem x)
    (T : Base (D.world A a).mem) (J : ∃ x, InductiveSet (D.world A a).mem x)
    (ax : Tape.Axioms (D.world A a) Tape.AddedChoice)
    (d : M) (e : ∀ m, le m d →
      Scheme.Embeds (D.world A a).mem ((numerals T J).number m)) : Realized w d :=
  ⟨_,_,D.world A a,r,numerals T J,⟨D.compare A a l u h B I T J⟩,
    ax,(instanceIff (numerals T J) d).mpr e⟩

#print axioms result
end TapeModel.Data
end LTF.CHOICE
