import LTF.TOPBACK.Trial
import LTF.TOPQUOT.Front

/-! One trial predicate, its common moving names and its projected
arithmetic reading. Both the embedding scheme and the bounded
arithmetic matrix are interpreted in the projection of that very
predicate. The rejected index, matrix and proof remain unchanged. -/
namespace LTF.TOPBACK
open Laver.Arith
open LTF.A.Model LTF.DESCENT LTF.TOP3 LTF.F.Internal
open LTF.TOPQUOT (ofTrial Kit commonFront)
open LTF.RULES.LongTrial (Counter)
open LTF.I.Translate.PrefixPA (Accept)
open LTF.I.References (Checked)
variable {M : Type} [Ops M] [IsPA M] {b a D q k c : M}

structure Receipt (D k c : M) where
  V : M → Prop
  d : Definable V
  t : Trial.Truth V
  a : Trial.Atomic V
  kit : Kit (ofTrial d t a).raw
  common : TOPJOIN.Common D V
  matrix : kit.world.MatrixAt k c

namespace Receipt
variable (r : Receipt D k c)

theorem compatible : Compatible r.kit.world D := by
  obtain ⟨h,K,U,W,e,A,p,s⟩ := commonFront r.d r.t r.a r.kit r.common
  exact ⟨h,K,U,W,e,A,p,s.base,s.witnesses⟩

theorem reads (proof : Checked D q) :
    r.kit.world.reads q (num 0) :=
  r.compatible.reads proof

include r in
theorem accept (proof : Checked D q)
    (ordinary : sat (ext (pair k c) (ext q Fin.elim0)) I.Translate.ordinary) :
    Accept k c (num 0) :=
  r.kit.world.accept r.matrix ordinary (r.reads proof)

include r in
theorem contradiction (bad : Counter b a D q)
    (ordinary : sat (ext (pair k c) (ext q Fin.elim0)) I.Translate.ordinary)
    (miss : ¬ Accept k c (num 0)) : False :=
  miss (r.accept bad.2.1 ordinary)

end Receipt

abbrev Supply : Prop :=
  ∀ {M : Type} [Ops M] [IsPA M] (b a D q : M),
    sat (Fin.elim0 : Fin 0 → M) ltSentence →
    sat (High.args b a D) I.datum.fails → Counter b a D q →
    ∀ k c, sat (ext (pair k c) (ext q Fin.elim0)) I.Translate.ordinary →
      ¬ Accept k c (num 0) → Nonempty (Receipt D k c)

theorem lower (supply : Supply) : PA (.imp ltSentence I.reflection) := by
  apply Front.lower
  intro N _ _ b a D q ltH fail bad k c ordinary miss
  obtain ⟨r⟩ := supply b a D q ltH fail bad k c ordinary miss
  exact ⟨_,r.kit.world,r.compatible,r.matrix⟩

#print axioms Receipt.compatible
#print axioms Receipt.accept
#print axioms lower
end LTF.TOPBACK
