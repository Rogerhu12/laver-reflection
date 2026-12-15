import LTF.TOP2.LanguagePowerWatch

/-!
# Two polarities of one comparison

The universal binding of slot one is used twice. The second
binding retains the earlier positive test by projecting its
assignment. Both assignments therefore use the same coordinate
and time when the opposing signs are compared.
-/
namespace LTF.TOP3.Command.Heredity.Expiry.Power
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Names (holds)
open LTF.TOP3.Command.Heredity.Unique (Alt)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k v d H X x y n r l z U E R V D a : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}
  {c : Chain T h H l X} {hi : lt d H} {w u o : Assign c g p d}


def bridge (r : M) := arrow r (quant (num 1) (arrow (equal (num 1) (num 2)) r))

def probes (r : M) :=
  quant (num 0) (quant (num 1) (arrow (holds (num 0) (num 4))
    (arrow (equal (num 1) (num 3)) (conj (bridge r) (bridge (opposite r))))))

def portion (r : M) := conj (holds (num 3) (num 5)) (probes r)

def proposal (r : M) := existsC (num 3) (portion r)

def command (r : M) := quant (num 4)
  (existsC (num 5) (quant (num 2) (proposal r)))

noncomputable def ready (g : Graded P raw rank s) (p : Env.Finite P b)
    (c : Chain T h H l X) (v : M) (hi : lt d H) (room : lt R H) :=
  ((watch g p c d R room).both (verdict c g p v hi (holds (num 0) (num 4))).pos).both
    (verdict c g p v hi (equal (num 1) (num 3))).pos

def Against (g : Graded P raw rank s) (p : Env.Finite P b)
    (c : Chain T h H l X) (v : M) (hi : lt d H) (room : lt R H) (r : M) :=
  ∀ {w u o : Assign c g p d}, ready g p c v hi room w → Alt (num 1) w u →
    (verdict c g p v hi (equal (num 1) (num 2))).pos u →
    (verdict c g p v hi r).pos w → (verdict c g p v hi r).neg u →
    Point.Step (num 1) u o → False

section
variable (logic : Legal c g p v hi) {room : lt R H}
include logic

theorem atBridge (low : lt (bridge r) d) (bad : Against g p c v hi room r)
    (known : ready g p c v hi room w) (path : Point.Step (num 4) w o) :
    (verdict c g p v hi (bridge r)).pos o := by
  let D := ready g p c v hi room
  let A := verdict c g p v hi r
  let B := verdict c g p v hi (quant (num 1) (arrow (equal (num 1) (num 2)) r))
  rw [numeral 3] at path
  apply (logic.imp low).abstracted (P := D) _ path known
  rintro u z step ⟨t,yes,no⟩
  apply B.reject.clash _ (B.neg.stable step no)
  apply logic.allYes (k := 2) (D := D.both A.pos) (argR low) step ⟨t,yes⟩
  rintro m n o' time h alt
  rw [numeral 1] at time
  apply (logic.imp (subLow (argR low))).abstracted
    (P := Unique.project (num 1) (D.both A.pos)) _ time ⟨m,Unique.reverse alt,h⟩
  rintro x y later ⟨⟨u',edit,t',yes'⟩,same,no'⟩
  exact bad t' (Unique.reverse edit) same yes' no' later

theorem atProbes (low : lt (probes r) d)
    (left : Against g p c v hi room r) (right : Against g p c v hi room (opposite r))
    (known : watch g p c d R room w) (path : Point.Step (num 10) w o) :
    (verdict c g p v hi (probes r)).pos o := by
  let D := watch g p c d R room
  let A := verdict c g p v hi (holds (num 0) (num 4))
  let B := verdict c g p v hi (arrow (equal (num 1) (num 3))
    (conj (bridge r) (bridge (opposite r))))
  let C := verdict c g p v hi (conj (bridge r) (bridge (opposite r)))
  apply logic.allYes (k := 9) (D := D) low path known
  rintro t u z step h alt
  have h' := edit h alt (ne (by decide)) (ne (by decide)) (ne (by decide))
  apply logic.allYes (k := 8) (D := D) (subLow low) step h'
  rintro t' u' z' time k alt'
  have h'' := edit k alt' (ne (by decide)) (ne (by decide)) (ne (by decide))
  have l := subLow (subLow low)
  rw [numeral 7] at time
  apply (logic.imp l).abstracted (P := D) _ time h''
  rintro a b later ⟨tr,edge,no⟩
  apply B.reject.clash _ (B.neg.stable later no)
  rw [numeral 6] at later
  apply (logic.imp (argR l)).abstracted (P := D.both A.pos) _ later ⟨tr,edge⟩
  rintro m n whole ⟨hit,same,miss⟩
  apply C.reject.clash _ (C.neg.stable whole miss)
  obtain ⟨o',first,last⟩ := Frame.parts (F := Point.frame c.series (Env.slots (finite g p) d))
    (i := 4) (j := 2) whole
  have bound := argR (argR l)
  exact logic.andYes bound last
    (atBridge logic (conjLow bound).1 left ⟨hit,same⟩ first)
    (atBridge logic (conjLow bound).2 right ⟨hit,same⟩ first)

end
#print axioms atBridge
#print axioms atProbes
end LTF.TOP3.Command.Heredity.Expiry.Power
